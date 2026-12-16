-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.exists_grid_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:40:26.011488+00:00
-- url     : https://prove2.me/submissions/26319b61-163c-4ff0-b4d7-f61d0ac75f3d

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
import Theorems.hex_87.hex_4d.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Frame_output_times_q846
import Theorems.hex_ac.hex_0c.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_rates_q846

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

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Grid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock grid

We use a fan in the coordinate system (`ell`, `s`), cutting the half-plane
`ell > 0` into bins by time `s / ell`. The *end bins* cover the output sector;
a closed bin can only meet the sector interior if it's an end bin.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

private lemma ramp_mono : Monotone ramp := Set.monotone_projIcc zero_le_one

private lemma ramp_bound {x y : ℝ} (h : y ≤ x) :
    ramp x - ramp y ≤ x - y :=
  (le_abs_self _).trans ((Set.abs_projIcc_sub_projIcc zero_le_one).trans_eq
    (abs_of_nonneg (sub_nonneg.mpr h)))

private lemma interpolate {l a b h : ℝ} (hla : l ≤ a) (hab : a ≤ b) (hbh : b ≤ h) :
    ∃ f : ℝ → ℝ, Monotone f ∧ f 0 = l ∧ f 1 = a ∧ f 2 = b ∧ f 3 = h ∧
      ∀ x y : ℝ, x ≤ y → f y - f x ≤ (h - l) * (y - x) := by
  refine ⟨fun x ↦ l + (a - l) * ramp x + (b - a) * ramp (x - 1) + (h - b) * ramp (x - 2),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp
    gcongr <;> apply ramp_mono <;> linarith
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · intro x y hxy
    linarith only [
      mul_le_mul_of_nonneg_left (ramp_bound hxy) (sub_nonneg.mpr hla),
      mul_le_mul_of_nonneg_left (ramp_bound (sub_le_sub_right hxy 1)) (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_left (ramp_bound (sub_le_sub_right hxy 2)) (sub_nonneg.mpr hbh)]

private theorem ec20330_2932_1_12 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds p).1.2

private theorem ec20330_2932_1_46 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec20330_2932_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec20330_2932_1_36) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec20330_2932_1_36 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec20330_2932_1_36

private theorem ec20330_2932_1_70 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  ec20330_2932_1_46 (nat_lit 2)

private theorem ec20330_2932_1_84 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_2932_1_37 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_2932_1_37 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_2932_1_37 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_2932_1_37 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_2932_1_37 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_37 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_2932_1_37 p) → @LE.le Real Real.instLE (ec20330_2932_1_37 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_2932_1_37 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec20330_2932_1_37 p)

private theorem ec20330_2932_1_103 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec20330_2932_1_127 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) ec20330_2932_1_47)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) ec20330_2932_1_47) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) ec20330_2932_1_47

private theorem ec20330_2932_1_139 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (ec20330_2932_1_12 p).1

private theorem ec20330_2932_1_141 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec20330_2932_1_101) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec20330_2932_1_101 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec20330_2932_1_101 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec20330_2932_1_101 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec20330_2932_1_101 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec20330_2932_1_101

private theorem ec20330_2932_1_143 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec20330_2932_1_101) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec20330_2932_1_101 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_101 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec20330_2932_1_101

private theorem ec20330_2932_1_152 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec20330_2932_1_101) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec20330_2932_1_101 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_101 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec20330_2932_1_101

private theorem ec20330_2932_1_163 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec20330_2932_1_101) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec20330_2932_1_101

private theorem ec20330_2932_1_167 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec20330_2932_1_101), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 s ec20330_2932_1_101 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec20330_2932_1_101

private theorem ec20330_2932_1_218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec20330_2932_1_36) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec20330_2932_1_36 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds p).1.1

private theorem ec20330_2932_1_248 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec20330_2932_1_250 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec20330_2932_1_309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_2932_1_40 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_2932_1_40 p) ec20330_2932_1_47)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_2932_1_40 p) ec20330_2932_1_47)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec20330_2932_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_40 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_2932_1_40 p) → @LE.le Real Real.instLE (ec20330_2932_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_2932_1_40 p) ec20330_2932_1_47) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec20330_2932_1_40 p) ec20330_2932_1_47 ((by decide +kernel))).2

private theorem ec20330_2932_1_310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_2932_1_37 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_2932_1_37 p) ec20330_2932_1_59)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_2932_1_37 p) ec20330_2932_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec20330_2932_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_37 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_2932_1_37 p) → @LE.le Real Real.instLE (ec20330_2932_1_37 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_2932_1_37 p) ec20330_2932_1_59) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec20330_2932_1_84 p ec20330_2932_1_59 ((by decide +kernel))).2

private theorem ec20330_2932_1_312 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_2932_1_37 p) ec20330_2932_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec20330_2932_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_37 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec20330_2932_1_310 p).2.1

private theorem ec20330_2932_1_335 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec20330_2932_1_109) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec20330_2932_1_109 Bool.false (nat_lit 1000000) (nat_lit 1) ec20330_2932_1_65

private theorem ec20330_2932_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec20330_2932_1_354 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec20330_2932_1_354 p))) (ec20330_2932_1_354 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec20330_2932_1_354 p)

private theorem ec20330_2932_1_378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec20330_2932_1_354 p))) (ec20330_2932_1_354 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec20330_2932_1_368 p).2

private theorem ec20330_2932_1_379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec20330_2932_1_354 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec20330_2932_1_368 p).1

private theorem ec20330_2932_1_390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec20330_2932_1_58 (ec20330_2932_1_332 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec20330_2932_1_58) (@Nat.cast Real Real.instNatCast (ec20330_2932_1_332 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec20330_2932_1_58 (ec20330_2932_1_332 p)

private theorem ec20330_2932_1_465 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec20330_2932_1_329) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) ec20330_2932_1_72)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec20330_2932_1_329 ec20330_2932_1_72 Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3))

private theorem ec20330_2932_1_470 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec20330_2932_1_34 ec20330_2932_1_381 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec20330_2932_1_34 ec20330_2932_1_381) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec20330_2932_1_34 ec20330_2932_1_381

private theorem ec20330_2932_1_471 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec20330_2932_1_34 ec20330_2932_1_381 ec20330_2932_1_34 ec20330_2932_1_381 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec20330_2932_1_34 ec20330_2932_1_381

private theorem ec20330_2932_1_478 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec20330_2932_1_34 ec20330_2932_1_381 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec20330_2932_1_34 ec20330_2932_1_381) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec20330_2932_1_34 ec20330_2932_1_381

private theorem ec20330_2932_1_530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_352 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec20330_2932_1_352 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec20330_2932_1_40 p) ec20330_2932_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1

private theorem ec20330_2932_1_546 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462

private theorem ec20330_2932_1_547 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462

private theorem ec20330_2932_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec20330_2932_1_112 (ec20330_2932_1_355 p)) (ec20330_2932_1_355 p) Bool.false (nat_lit 3) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec20330_2932_1_112 (ec20330_2932_1_355 p) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec20330_2932_1_58)

private theorem ec20330_2932_1_550 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462 ec20330_2932_1_94 ec20330_2932_1_462 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462

private theorem ec20330_2932_1_551 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462

private theorem ec20330_2932_1_556 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_549 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_549 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec20330_2932_1_549

private theorem ec20330_2932_1_557 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec20330_2932_1_549

private theorem ec20330_2932_1_567 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_549 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec20330_2932_1_549

private theorem ec20330_2932_1_574 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec20330_2932_1_57 ec20330_2932_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec20330_2932_1_57 ec20330_2932_1_511) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec20330_2932_1_57 ec20330_2932_1_511

private theorem ec20330_2932_1_577 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec20330_2932_1_57 ec20330_2932_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec20330_2932_1_57 ec20330_2932_1_511) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec20330_2932_1_57 ec20330_2932_1_511

private theorem ec20330_2932_1_578 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec20330_2932_1_57 ec20330_2932_1_511 ec20330_2932_1_57 ec20330_2932_1_511 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec20330_2932_1_57 ec20330_2932_1_511

private theorem ec20330_2932_1_579 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec20330_2932_1_576

private theorem ec20330_2932_1_584 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_576 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec20330_2932_1_576

private theorem ec20330_2932_1_588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_512 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_512 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_101 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_143 (ec20330_2932_1_512 p)

private theorem ec20330_2932_1_590 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 ec20330_2932_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 ec20330_2932_1_519 d t :=
  ec20330_2932_1_163 ec20330_2932_1_519

private theorem ec20330_2932_1_591 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_512 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_512 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_101 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_152 (ec20330_2932_1_512 p)

private theorem ec20330_2932_1_593 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_512 p) ec20330_2932_1_101 (ec20330_2932_1_512 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_167 (ec20330_2932_1_512 p)

private theorem ec20330_2932_1_594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_512 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_512 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_163 (ec20330_2932_1_512 p)

private theorem ec20330_2932_1_595 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 ec20330_2932_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec20330_2932_1_101 ec20330_2932_1_519) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_101 d) :=
  ec20330_2932_1_152 ec20330_2932_1_519

private theorem ec20330_2932_1_596 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 ec20330_2932_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec20330_2932_1_101 ec20330_2932_1_519) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_101 d) :=
  ec20330_2932_1_143 ec20330_2932_1_519

private theorem ec20330_2932_1_597 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 ec20330_2932_1_519 ec20330_2932_1_101 ec20330_2932_1_519 :=
  ec20330_2932_1_167 ec20330_2932_1_519

private theorem ec20330_2932_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_592 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_592 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_2932_1_592 p)

private theorem ec20330_2932_1_600 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_589 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec20330_2932_1_589

private theorem ec20330_2932_1_601 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec20330_2932_1_589

private theorem ec20330_2932_1_602 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_592 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_592 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_592 p)

private theorem ec20330_2932_1_609 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_2932_1_365 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_2932_1_365 p) (ec20330_2932_1_379 p)

private theorem ec20330_2932_1_610 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_552 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_552 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_101 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_143 (ec20330_2932_1_552 p)

private theorem ec20330_2932_1_611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_552 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_552 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_101 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_152 (ec20330_2932_1_552 p)

private theorem ec20330_2932_1_612 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_552 p) ec20330_2932_1_101 (ec20330_2932_1_552 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_167 (ec20330_2932_1_552 p)

private theorem ec20330_2932_1_616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_552 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_552 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_163 (ec20330_2932_1_552 p)

private theorem ec20330_2932_1_619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_618 p)

private theorem ec20330_2932_1_621 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_618 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_2932_1_618 p)

private theorem ec20330_2932_1_639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec20330_2932_1_492 p) ec20330_2932_1_329) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_492 p) ec20330_2932_1_329) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec20330_2932_1_492 p) ec20330_2932_1_329

private theorem ec20330_2932_1_641 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575

private theorem ec20330_2932_1_642 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_170 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575

private theorem ec20330_2932_1_643 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575 ec20330_2932_1_170 ec20330_2932_1_575 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575

private theorem ec20330_2932_1_645 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_170 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575

private theorem ec20330_2932_1_650 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_646 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_646 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec20330_2932_1_646

private theorem ec20330_2932_1_651 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_646 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_646 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_646 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec20330_2932_1_646

private theorem ec20330_2932_1_652 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_646 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_646 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec20330_2932_1_646

private theorem ec20330_2932_1_653 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_646 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_646 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_646 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec20330_2932_1_646

private theorem ec20330_2932_1_655 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_646 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_646 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec20330_2932_1_646

private theorem ec20330_2932_1_658 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606

private theorem ec20330_2932_1_659 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607 ec20330_2932_1_82 ec20330_2932_1_607 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607

private theorem ec20330_2932_1_660 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607

private theorem ec20330_2932_1_661 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607

private theorem ec20330_2932_1_664 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606 ec20330_2932_1_78 ec20330_2932_1_606 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606

private theorem ec20330_2932_1_665 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607

private theorem ec20330_2932_1_666 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606

private theorem ec20330_2932_1_668 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606

private theorem ec20330_2932_1_669 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec20330_2932_1_663

private theorem ec20330_2932_1_670 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_667 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_667 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec20330_2932_1_667

private theorem ec20330_2932_1_671 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_667 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_667 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec20330_2932_1_667

private theorem ec20330_2932_1_672 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_667 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_667 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec20330_2932_1_667

private theorem ec20330_2932_1_673 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_663 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec20330_2932_1_663

private theorem ec20330_2932_1_676 :
    @LE.le Real Real.instLE ec20330_2932_1_329 ec20330_2932_1_116 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec20330_2932_1_329 ec20330_2932_1_116 ec20330_2932_1_465

private theorem ec20330_2932_1_687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_99 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p)

private theorem ec20330_2932_1_689 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_99 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p)

private theorem ec20330_2932_1_691 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61424) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p)

private theorem ec20330_2932_1_695 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p) ec20330_2932_1_99 (ec20330_2932_1_636 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p)

private theorem ec20330_2932_1_696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_688 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_688 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_688 p)

private theorem ec20330_2932_1_697 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_688 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_688 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_2932_1_688 p)

private theorem ec20330_2932_1_699 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_688 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_688 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_2932_1_688 p)

private theorem ec20330_2932_1_731 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_646 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_2932_1_72) ec20330_2932_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec20330_2932_1_646 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec20330_2932_1_72)) (Nat.mul n ec20330_2932_1_232) :=
  ec20330_2932_1_655 ec20330_2932_1_72 ec20330_2932_1_232

private theorem ec20330_2932_1_738 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p) ec20330_2932_1_102 (ec20330_2932_1_711 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p)

private theorem ec20330_2932_1_740 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 939262208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 939262208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 939262208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_102 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p)

private theorem ec20330_2932_1_741 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 939262208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 939262208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 939262208) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p)

private theorem ec20330_2932_1_742 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 939262208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 939262208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 939262208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_102 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p)

private theorem ec20330_2932_1_745 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_739 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_739 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_739 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_2932_1_739 p)

private theorem ec20330_2932_1_747 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_739 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_739 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_739 p)

private theorem ec20330_2932_1_748 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_739 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_739 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_2932_1_739 p)

private theorem ec20330_2932_1_749 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_739 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_739 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_2932_1_739 p)

private theorem ec20330_2932_1_750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669746724868) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669746724868) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669746724868) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_80 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p)

private theorem ec20330_2932_1_752 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669746724868) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669746724868) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669746724868) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p)

private theorem ec20330_2932_1_754 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669746724868) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669746724868) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669746724868) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_80 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p)

private theorem ec20330_2932_1_755 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p) ec20330_2932_1_80 (ec20330_2932_1_725 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p)

private theorem ec20330_2932_1_757 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_751 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_751 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_751 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_2932_1_751 p)

private theorem ec20330_2932_1_758 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_751 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_751 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_751 p)

private theorem ec20330_2932_1_762 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec20330_2932_1_34 ec20330_2932_1_381 ec20330_2932_1_7 ec20330_2932_1_221 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec20330_2932_1_34 ec20330_2932_1_381 ec20330_2932_1_7 ec20330_2932_1_109 ec20330_2932_1_221 ec20330_2932_1_471

private theorem ec20330_2932_1_765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268412) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268412) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268412) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_83 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p)

private theorem ec20330_2932_1_767 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p) ec20330_2932_1_83 (ec20330_2932_1_734 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p)

private theorem ec20330_2932_1_768 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268412) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268412) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268412) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_83 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p)

private theorem ec20330_2932_1_770 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268412) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268412) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268412) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p)

private theorem ec20330_2932_1_771 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_769 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_769 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_769 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_2932_1_769 p)

private theorem ec20330_2932_1_773 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_769 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_769 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_769 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_769 p)

private theorem ec20330_2932_1_783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_739 p) ec20330_2932_1_72 ec20330_2932_1_176 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_739 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec20330_2932_1_72) (Nat.mul n ec20330_2932_1_176) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_748 p ec20330_2932_1_72 ec20330_2932_1_176

private theorem ec20330_2932_1_785 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_140 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p)

private theorem ec20330_2932_1_786 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_140 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p)

private theorem ec20330_2932_1_788 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p) ec20330_2932_1_140 (ec20330_2932_1_766 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p)

private theorem ec20330_2932_1_789 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_751 p) ec20330_2932_1_72 ec20330_2932_1_169 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_751 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec20330_2932_1_72) (Nat.mul n ec20330_2932_1_169) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_2932_1_751 p) ec20330_2932_1_72 ec20330_2932_1_169

private theorem ec20330_2932_1_790 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p)

private theorem ec20330_2932_1_791 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_787 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_787 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_787 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_2932_1_787 p)

private theorem ec20330_2932_1_792 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_787 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_787 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_2932_1_787 p)

private theorem ec20330_2932_1_795 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_787 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_787 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_787 p)

private theorem ec20330_2932_1_797 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_787 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_787 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_2932_1_787 p)

private theorem ec20330_2932_1_798 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_787 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_787 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_787 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_787 p)

private theorem ec20330_2932_1_807 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec20330_2932_1_518 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) (ec20330_2932_1_355 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec20330_2932_1_518 p) (ec20330_2932_1_355 p) Bool.false (nat_lit 3) (nat_lit 0) (ec20330_2932_1_548 p)

private theorem ec20330_2932_1_814 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462 ec20330_2932_1_43 ec20330_2932_1_339 :=
  ec20330_2932_1_551 ec20330_2932_1_43 ec20330_2932_1_30 ec20330_2932_1_339 ec20330_2932_1_550

private theorem ec20330_2932_1_830 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec20330_2932_1_57 ec20330_2932_1_511 ec20330_2932_1_26 ec20330_2932_1_214 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec20330_2932_1_57 ec20330_2932_1_511 ec20330_2932_1_26 ec20330_2932_1_345 ec20330_2932_1_214 ec20330_2932_1_578

private theorem ec20330_2932_1_834 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_512 p) ec20330_2932_1_49 (ec20330_2932_1_373 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_594 p ec20330_2932_1_49 (ec20330_2932_1_93 p) (ec20330_2932_1_373 p) (ec20330_2932_1_593 p)

private theorem ec20330_2932_1_836 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 ec20330_2932_1_519 ec20330_2932_1_49 ec20330_2932_1_343 :=
  ec20330_2932_1_590 ec20330_2932_1_49 ec20330_2932_1_186 ec20330_2932_1_343 ec20330_2932_1_597

private theorem ec20330_2932_1_844 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_552 p) ec20330_2932_1_49 ec20330_2932_1_415 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_616 p ec20330_2932_1_49 (ec20330_2932_1_93 p) ec20330_2932_1_415 (ec20330_2932_1_612 p)

private theorem ec20330_2932_1_846 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p)

private theorem ec20330_2932_1_847 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_100 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p)

private theorem ec20330_2932_1_848 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p) ec20330_2932_1_100 (ec20330_2932_1_838 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p)

private theorem ec20330_2932_1_849 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_100 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p)

private theorem ec20330_2932_1_860 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575 ec20330_2932_1_90 ec20330_2932_1_460 :=
  ec20330_2932_1_641 ec20330_2932_1_90 ec20330_2932_1_31 ec20330_2932_1_460 ec20330_2932_1_643

private theorem ec20330_2932_1_861 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p)

private theorem ec20330_2932_1_863 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p) ec20330_2932_1_166 (ec20330_2932_1_855 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p)

private theorem ec20330_2932_1_864 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_166 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p)

private theorem ec20330_2932_1_865 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_166 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p)

private theorem ec20330_2932_1_866 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_862 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_862 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_862 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_862 p)

private theorem ec20330_2932_1_867 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607 ec20330_2932_1_44 ec20330_2932_1_525 :=
  ec20330_2932_1_660 ec20330_2932_1_44 ec20330_2932_1_33 ec20330_2932_1_525 ec20330_2932_1_659

private theorem ec20330_2932_1_868 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606 ec20330_2932_1_61 ec20330_2932_1_516 :=
  ec20330_2932_1_666 ec20330_2932_1_61 ec20330_2932_1_30 ec20330_2932_1_516 ec20330_2932_1_664

private theorem ec20330_2932_1_871 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462 ec20330_2932_1_0 ec20330_2932_1_207 :=
  ec20330_2932_1_551 ec20330_2932_1_0 ec20330_2932_1_31 ec20330_2932_1_207 ec20330_2932_1_814

private theorem ec20330_2932_1_875 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_862 p) ec20330_2932_1_72 ec20330_2932_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_862 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec20330_2932_1_72) (Nat.mul n ec20330_2932_1_224) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_2932_1_862 p) ec20330_2932_1_72 ec20330_2932_1_224

private theorem ec20330_2932_1_878 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p) ec20330_2932_1_48 (ec20330_2932_1_363 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_691 p ec20330_2932_1_48 (ec20330_2932_1_384 p) (ec20330_2932_1_363 p) (ec20330_2932_1_695 p)

private theorem ec20330_2932_1_884 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 ec20330_2932_1_519 ec20330_2932_1_3 ec20330_2932_1_233 :=
  ec20330_2932_1_590 ec20330_2932_1_3 ec20330_2932_1_32 ec20330_2932_1_233 ec20330_2932_1_836

private theorem ec20330_2932_1_887 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_512 p) ec20330_2932_1_3 ec20330_2932_1_233 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_594 p ec20330_2932_1_3 (ec20330_2932_1_97 p) ec20330_2932_1_233 (ec20330_2932_1_834 p)

private theorem ec20330_2932_1_891 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec20330_2932_1_101 (ec20330_2932_1_552 p) ec20330_2932_1_3 ec20330_2932_1_233 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_616 p ec20330_2932_1_3 ec20330_2932_1_186 ec20330_2932_1_233 (ec20330_2932_1_844 p)

private theorem ec20330_2932_1_895 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p) ec20330_2932_1_51 (ec20330_2932_1_529 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_741 p ec20330_2932_1_51 (ec20330_2932_1_384 p) (ec20330_2932_1_529 p) (ec20330_2932_1_738 p)

private theorem ec20330_2932_1_898 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p) ec20330_2932_1_45 (ec20330_2932_1_564 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_752 p ec20330_2932_1_45 (ec20330_2932_1_365 p) (ec20330_2932_1_564 p) (ec20330_2932_1_755 p)

private theorem ec20330_2932_1_903 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_344 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p)

private theorem ec20330_2932_1_904 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575 ec20330_2932_1_52 ec20330_2932_1_340 :=
  ec20330_2932_1_641 ec20330_2932_1_52 ec20330_2932_1_33 ec20330_2932_1_340 ec20330_2932_1_860

private theorem ec20330_2932_1_905 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_344 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p)

private theorem ec20330_2932_1_906 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p)

private theorem ec20330_2932_1_907 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) ec20330_2932_1_344 (ec20330_2932_1_893 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p)

private theorem ec20330_2932_1_908 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_2932_1_902 p)

private theorem ec20330_2932_1_909 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_902 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_902 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_2932_1_902 p)

private theorem ec20330_2932_1_910 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_902 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_902 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_902 p)

private theorem ec20330_2932_1_911 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_902 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_902 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_2932_1_902 p)

private theorem ec20330_2932_1_912 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_902 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_902 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec20330_2932_1_902 p)

private theorem ec20330_2932_1_913 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_902 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_902 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_2932_1_902 p)

private theorem ec20330_2932_1_914 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_902 p)

private theorem ec20330_2932_1_916 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p) ec20330_2932_1_35 (ec20330_2932_1_623 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_770 p ec20330_2932_1_35 ec20330_2932_1_329 (ec20330_2932_1_623 p) (ec20330_2932_1_767 p)

private theorem ec20330_2932_1_920 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606 ec20330_2932_1_22 ec20330_2932_1_222 :=
  ec20330_2932_1_666 ec20330_2932_1_22 ec20330_2932_1_345 ec20330_2932_1_222 ec20330_2932_1_868

private theorem ec20330_2932_1_921 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607 ec20330_2932_1_14 ec20330_2932_1_190 :=
  ec20330_2932_1_660 ec20330_2932_1_14 ec20330_2932_1_345 ec20330_2932_1_190 ec20330_2932_1_867

private theorem ec20330_2932_1_924 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p) ec20330_2932_1_25 ec20330_2932_1_213 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_691 p ec20330_2932_1_25 (ec20330_2932_1_97 p) ec20330_2932_1_213 (ec20330_2932_1_878 p)

private theorem ec20330_2932_1_927 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p) ec20330_2932_1_87 ec20330_2932_1_627 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_790 p ec20330_2932_1_87 (ec20330_2932_1_384 p) ec20330_2932_1_627 (ec20330_2932_1_788 p)

private theorem ec20330_2932_1_930 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_902 p) ec20330_2932_1_345 ec20330_2932_1_406 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_902 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec20330_2932_1_345) (Nat.mul n ec20330_2932_1_406) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_913 p ec20330_2932_1_345 ec20330_2932_1_406

private theorem ec20330_2932_1_934 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) ec20330_2932_1_336 (ec20330_2932_1_929 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p)

private theorem ec20330_2932_1_935 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955164000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955164000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_336 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p)

private theorem ec20330_2932_1_937 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955164000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955164000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p)

private theorem ec20330_2932_1_938 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955164000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955164000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_336 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p)

private theorem ec20330_2932_1_939 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_936 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_2932_1_936 p)

private theorem ec20330_2932_1_940 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_2932_1_936 p)

private theorem ec20330_2932_1_941 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_936 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_2932_1_936 p)

private theorem ec20330_2932_1_942 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_936 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec20330_2932_1_936 p)

private theorem ec20330_2932_1_943 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_936 p)

private theorem ec20330_2932_1_944 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_936 p)

private theorem ec20330_2932_1_945 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_936 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_2932_1_936 p)

private theorem ec20330_2932_1_947 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575 ec20330_2932_1_24 ec20330_2932_1_201 :=
  ec20330_2932_1_641 ec20330_2932_1_24 ec20330_2932_1_32 ec20330_2932_1_201 ec20330_2932_1_904

private theorem ec20330_2932_1_949 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p) ec20330_2932_1_6 ec20330_2932_1_217 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_741 p ec20330_2932_1_6 (ec20330_2932_1_354 p) ec20330_2932_1_217 (ec20330_2932_1_895 p)

private theorem ec20330_2932_1_950 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p) ec20330_2932_1_8 ec20330_2932_1_227 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_752 p ec20330_2932_1_8 (ec20330_2932_1_393 p) ec20330_2932_1_227 (ec20330_2932_1_898 p)

private theorem ec20330_2932_1_955 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_2932_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_170 (nat_lit 1)) :=
  ec20330_2932_1_645 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec20330_2932_1_947

private theorem ec20330_2932_1_957 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p) ec20330_2932_1_19 ec20330_2932_1_223 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_770 p ec20330_2932_1_19 (ec20330_2932_1_492 p) ec20330_2932_1_223 (ec20330_2932_1_916 p)

private theorem ec20330_2932_1_959 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p) ec20330_2932_1_39 (ec20330_2932_1_694 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_846 p ec20330_2932_1_39 (ec20330_2932_1_680 p) (ec20330_2932_1_694 p) (ec20330_2932_1_848 p)

private theorem ec20330_2932_1_960 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p) ec20330_2932_1_41 ec20330_2932_1_387 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_790 p ec20330_2932_1_41 ec20330_2932_1_345 ec20330_2932_1_387 (ec20330_2932_1_927 p)

private theorem ec20330_2932_1_962 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p)) ec20330_2932_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_102 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_740 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 939262208)) (ec20330_2932_1_949 p)

private theorem ec20330_2932_1_963 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p)) ec20330_2932_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_80 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_754 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 669746724868)) (ec20330_2932_1_950 p)

private theorem ec20330_2932_1_965 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p) ec20330_2932_1_92 (ec20330_2932_1_735 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_861 p ec20330_2932_1_92 (ec20330_2932_1_680 p) (ec20330_2932_1_735 p) (ec20330_2932_1_863 p)

private theorem ec20330_2932_1_966 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) ec20330_2932_1_377 (ec20330_2932_1_964 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p)

private theorem ec20330_2932_1_967 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p)

private theorem ec20330_2932_1_969 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_377 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p)

private theorem ec20330_2932_1_970 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_377 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p)

private theorem ec20330_2932_1_971 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_2932_1_968 p)

private theorem ec20330_2932_1_972 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_968 p)

private theorem ec20330_2932_1_973 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec20330_2932_1_968 p)

private theorem ec20330_2932_1_974 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_2932_1_968 p)

private theorem ec20330_2932_1_975 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_968 p)

private theorem ec20330_2932_1_976 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec20330_2932_1_968 p)

private theorem ec20330_2932_1_977 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_2932_1_968 p)

private theorem ec20330_2932_1_979 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p)) ec20330_2932_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_83 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_765 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 669742268412)) (ec20330_2932_1_957 p)

private theorem ec20330_2932_1_982 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) ec20330_2932_1_72 ec20330_2932_1_421 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec20330_2932_1_72) (Nat.mul n ec20330_2932_1_421) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_974 p ec20330_2932_1_72 ec20330_2932_1_421

private theorem ec20330_2932_1_986 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p) ec20330_2932_1_9 ec20330_2932_1_243 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_790 p ec20330_2932_1_9 ec20330_2932_1_114 ec20330_2932_1_243 (ec20330_2932_1_960 p)

private theorem ec20330_2932_1_988 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p) ec20330_2932_1_13 (ec20330_2932_1_535 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_846 p ec20330_2932_1_13 ec20330_2932_1_329 (ec20330_2932_1_535 p) (ec20330_2932_1_959 p)

private theorem ec20330_2932_1_990 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p)) ec20330_2932_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_140 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_786 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 309720)) (ec20330_2932_1_986 p)

private theorem ec20330_2932_1_992 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) ec20330_2932_1_328 (ec20330_2932_1_882 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_906 p ec20330_2932_1_328 (ec20330_2932_1_93 p) (ec20330_2932_1_882 p) (ec20330_2932_1_907 p)

private theorem ec20330_2932_1_993 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p) ec20330_2932_1_38 (ec20330_2932_1_622 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_861 p ec20330_2932_1_38 ec20330_2932_1_329 (ec20330_2932_1_622 p) (ec20330_2932_1_965 p)

private theorem ec20330_2932_1_996 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p)) (ec20330_2932_1_492 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_100 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_849 p (nat_lit 1) (ec20330_2932_1_492 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec20330_2932_1_988 p)

private theorem ec20330_2932_1_999 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_499 (ec20330_2932_1_997 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)

private theorem ec20330_2932_1_1000 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_499 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)

private theorem ec20330_2932_1_1001 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)

private theorem ec20330_2932_1_1002 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)

private theorem ec20330_2932_1_1003 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_998 p)

private theorem ec20330_2932_1_1004 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_2932_1_998 p)

private theorem ec20330_2932_1_1005 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_2932_1_998 p)

private theorem ec20330_2932_1_1006 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_2932_1_998 p)

private theorem ec20330_2932_1_1007 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_2932_1_998 p)

private theorem ec20330_2932_1_1008 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec20330_2932_1_998 p)

private theorem ec20330_2932_1_1009 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec20330_2932_1_998 p)

private theorem ec20330_2932_1_1010 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_998 p)

private theorem ec20330_2932_1_1011 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_2932_1_109 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec20330_2932_1_34 ec20330_2932_1_381 (Nat.add ec20330_2932_1_244 ec20330_2932_1_331) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_2932_1_109 (nat_lit 0) (ec20330_2932_1_69 ec20330_2932_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec20330_2932_1_468) (ec20330_2932_1_470 ec20330_2932_1_7 ec20330_2932_1_109 ec20330_2932_1_221 ec20330_2932_1_471) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec20330_2932_1_468 ec20330_2932_1_244 ec20330_2932_1_331 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec20330_2932_1_468 ec20330_2932_1_162 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec20330_2932_1_468 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_2932_1_72 (nat_lit 0) ec20330_2932_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec20330_2932_1_468) (ec20330_2932_1_478 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec20330_2932_1_762) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec20330_2932_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec20330_2932_1_72) ec20330_2932_1_109 ec20330_2932_1_155 ec20330_2932_1_179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec20330_2932_1_468 ec20330_2932_1_72 ec20330_2932_1_95 (nat_lit 1000000) (ec20330_2932_1_470 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec20330_2932_1_762)) (ec20330_2932_1_478 ec20330_2932_1_7 ec20330_2932_1_109 ec20330_2932_1_221 ec20330_2932_1_471) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec20330_2932_1_109 ec20330_2932_1_72 Bool.false (nat_lit 1000000) (nat_lit 0) ec20330_2932_1_65)))

private theorem ec20330_2932_1_1013 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) ec20330_2932_1_320 (ec20330_2932_1_922 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_937 p ec20330_2932_1_320 (ec20330_2932_1_126 p) (ec20330_2932_1_922 p) (ec20330_2932_1_934 p)

private theorem ec20330_2932_1_1014 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec20330_2932_1_109) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_55 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec20330_2932_1_109 (ec20330_2932_1_55 p) (ec20330_2932_1_218 p) ec20330_2932_1_1011

private theorem ec20330_2932_1_1015 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_2932_1_55 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_2932_1_109 (ec20330_2932_1_55 p) ec20330_2932_1_1011 (ec20330_2932_1_218 p)

private theorem ec20330_2932_1_1016 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) ec20330_2932_1_72 ec20330_2932_1_510 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec20330_2932_1_72) (Nat.mul n ec20330_2932_1_510) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1006 p ec20330_2932_1_72 ec20330_2932_1_510

private theorem ec20330_2932_1_1017 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p) ec20330_2932_1_18 ec20330_2932_1_194 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_861 p ec20330_2932_1_18 (ec20330_2932_1_492 p) ec20330_2932_1_194 (ec20330_2932_1_993 p)

private theorem ec20330_2932_1_1018 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_55 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_37 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec20330_2932_1_55 p) (ec20330_2932_1_37 p) (ec20330_2932_1_139 p) (ec20330_2932_1_1015 p)

private theorem ec20330_2932_1_1019 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_2932_1_37 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_2932_1_55 p) (ec20330_2932_1_37 p) (ec20330_2932_1_1015 p) (ec20330_2932_1_139 p)

private theorem ec20330_2932_1_1020 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) ec20330_2932_1_345 ec20330_2932_1_573 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec20330_2932_1_345) (Nat.mul n ec20330_2932_1_573) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1006 p ec20330_2932_1_345 ec20330_2932_1_573

private theorem ec20330_2932_1_1021 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_2932_1_37 p) ec20330_2932_1_59) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec20330_2932_1_310 p).1 (ec20330_2932_1_1019 p)

private theorem ec20330_2932_1_1022 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p)) ec20330_2932_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_166 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_864 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 669742268428)) (ec20330_2932_1_1017 p)

private theorem ec20330_2932_1_1023 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_2932_1_40 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_2932_1_353 p) (ec20330_2932_1_40 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_2932_1_358 p) (ec20330_2932_1_353 p) ((ec20330_2932_1_84 p ec20330_2932_1_42 ((by decide +kernel))).2.1 (ec20330_2932_1_1019 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec20330_2932_1_353 p) (ec20330_2932_1_358 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec20330_2932_1_42))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec20330_2932_1_333 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec20330_2932_1_12 p).2.1)

private theorem ec20330_2932_1_1024 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) ec20330_2932_1_324 (ec20330_2932_1_869 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_906 p ec20330_2932_1_324 ec20330_2932_1_30 (ec20330_2932_1_869 p) (ec20330_2932_1_992 p)

private theorem ec20330_2932_1_1026 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) ec20330_2932_1_348 (ec20330_2932_1_952 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_967 p ec20330_2932_1_348 (ec20330_2932_1_680 p) (ec20330_2932_1_952 p) (ec20330_2932_1_966 p)

private theorem ec20330_2932_1_1027 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) ec20330_2932_1_301 (ec20330_2932_1_899 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_937 p ec20330_2932_1_301 (ec20330_2932_1_79 p) (ec20330_2932_1_899 p) (ec20330_2932_1_1013 p)

private theorem ec20330_2932_1_1028 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) ec20330_2932_1_305 (ec20330_2932_1_843 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_906 p ec20330_2932_1_305 ec20330_2932_1_186 (ec20330_2932_1_843 p) (ec20330_2932_1_1024 p)

private theorem ec20330_2932_1_1029 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) ec20330_2932_1_274 (ec20330_2932_1_822 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_906 p ec20330_2932_1_274 ec20330_2932_1_31 (ec20330_2932_1_822 p) (ec20330_2932_1_1028 p)

private theorem ec20330_2932_1_1030 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) ec20330_2932_1_267 (ec20330_2932_1_885 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_937 p ec20330_2932_1_267 (ec20330_2932_1_380 p) (ec20330_2932_1_885 p) (ec20330_2932_1_1027 p)

private theorem ec20330_2932_1_1031 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) ec20330_2932_1_338 (ec20330_2932_1_948 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_967 p ec20330_2932_1_338 (ec20330_2932_1_380 p) (ec20330_2932_1_948 p) (ec20330_2932_1_1026 p)

private theorem ec20330_2932_1_1032 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) ec20330_2932_1_202 (ec20330_2932_1_800 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_906 p ec20330_2932_1_202 ec20330_2932_1_33 (ec20330_2932_1_800 p) (ec20330_2932_1_1029 p)

private theorem ec20330_2932_1_1033 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) ec20330_2932_1_210 (ec20330_2932_1_873 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_937 p ec20330_2932_1_210 (ec20330_2932_1_37 p) (ec20330_2932_1_873 p) (ec20330_2932_1_1030 p)

private theorem ec20330_2932_1_1034 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_484 (ec20330_2932_1_995 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_484 (ec20330_2932_1_380 p) (ec20330_2932_1_995 p) (ec20330_2932_1_999 p)

private theorem ec20330_2932_1_1035 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) ec20330_2932_1_150 (ec20330_2932_1_700 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_906 p ec20330_2932_1_150 (ec20330_2932_1_384 p) (ec20330_2932_1_700 p) (ec20330_2932_1_1032 p)

private theorem ec20330_2932_1_1036 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) ec20330_2932_1_89 (ec20330_2932_1_624 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_906 p ec20330_2932_1_89 ec20330_2932_1_32 (ec20330_2932_1_624 p) (ec20330_2932_1_1035 p)

private theorem ec20330_2932_1_1037 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) ec20330_2932_1_168 (ec20330_2932_1_851 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_937 p ec20330_2932_1_168 ec20330_2932_1_345 (ec20330_2932_1_851 p) (ec20330_2932_1_1033 p)

private theorem ec20330_2932_1_1038 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) ec20330_2932_1_326 (ec20330_2932_1_925 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_967 p ec20330_2932_1_326 (ec20330_2932_1_352 p) (ec20330_2932_1_925 p) (ec20330_2932_1_1031 p)

private theorem ec20330_2932_1_1039 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p)) (ec20330_2932_1_352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_377 ec20330_2932_1_326) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_970 p ec20330_2932_1_326 (ec20330_2932_1_352 p) (ec20330_2932_1_925 p) (ec20330_2932_1_1031 p)

private theorem ec20330_2932_1_1040 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p)) (ec20330_2932_1_97 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_344 ec20330_2932_1_50) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_903 p ec20330_2932_1_50 (ec20330_2932_1_97 p) ec20330_2932_1_524 (ec20330_2932_1_1036 p)

private theorem ec20330_2932_1_1041 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) ec20330_2932_1_50 ec20330_2932_1_524 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_906 p ec20330_2932_1_50 (ec20330_2932_1_97 p) ec20330_2932_1_524 (ec20330_2932_1_1036 p)

private theorem ec20330_2932_1_1042 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) ec20330_2932_1_86 (ec20330_2932_1_816 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_937 p ec20330_2932_1_86 (ec20330_2932_1_354 p) (ec20330_2932_1_816 p) (ec20330_2932_1_1037 p)

private theorem ec20330_2932_1_1043 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p)) (ec20330_2932_1_354 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_336 ec20330_2932_1_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_938 p ec20330_2932_1_86 (ec20330_2932_1_354 p) (ec20330_2932_1_816 p) (ec20330_2932_1_1037 p)

private theorem ec20330_2932_1_1044 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p)) ec20330_2932_1_345 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_344 ec20330_2932_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_903 p ec20330_2932_1_15 ec20330_2932_1_345 ec20330_2932_1_238 (ec20330_2932_1_1041 p)

private theorem ec20330_2932_1_1045 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) ec20330_2932_1_15 ec20330_2932_1_238 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_906 p ec20330_2932_1_15 ec20330_2932_1_345 ec20330_2932_1_238 (ec20330_2932_1_1041 p)

private theorem ec20330_2932_1_1046 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_2932_1_345) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_344 ec20330_2932_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_905 p ec20330_2932_1_15 ec20330_2932_1_345 ec20330_2932_1_238 (ec20330_2932_1_1041 p)

private theorem ec20330_2932_1_1047 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) ec20330_2932_1_292 (ec20330_2932_1_897 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_967 p ec20330_2932_1_292 (ec20330_2932_1_355 p) (ec20330_2932_1_897 p) (ec20330_2932_1_1038 p)

private theorem ec20330_2932_1_1048 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) ec20330_2932_1_54 (ec20330_2932_1_559 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_937 p ec20330_2932_1_54 (ec20330_2932_1_686 p) (ec20330_2932_1_559 p) (ec20330_2932_1_1042 p)

private theorem ec20330_2932_1_1049 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (ec20330_2932_1_352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 ec20330_2932_1_467) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1001 p ec20330_2932_1_467 (ec20330_2932_1_352 p) (ec20330_2932_1_994 p) (ec20330_2932_1_1034 p)

private theorem ec20330_2932_1_1050 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_467 (ec20330_2932_1_994 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_467 (ec20330_2932_1_352 p) (ec20330_2932_1_994 p) (ec20330_2932_1_1034 p)

private theorem ec20330_2932_1_1051 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) ec20330_2932_1_16 (ec20330_2932_1_457 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_937 p ec20330_2932_1_16 ec20330_2932_1_72 (ec20330_2932_1_457 p) (ec20330_2932_1_1048 p)

private theorem ec20330_2932_1_1052 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p)) ec20330_2932_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_336 ec20330_2932_1_16) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_938 p ec20330_2932_1_16 ec20330_2932_1_72 (ec20330_2932_1_457 p) (ec20330_2932_1_1048 p)

private theorem ec20330_2932_1_1053 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) ec20330_2932_1_278 (ec20330_2932_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_967 p ec20330_2932_1_278 (ec20330_2932_1_518 p) (ec20330_2932_1_877 p) (ec20330_2932_1_1047 p)

private theorem ec20330_2932_1_1054 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) ec20330_2932_1_205 (ec20330_2932_1_853 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_967 p ec20330_2932_1_205 ec20330_2932_1_345 (ec20330_2932_1_853 p) (ec20330_2932_1_1053 p)

private theorem ec20330_2932_1_1055 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) ec20330_2932_1_151 (ec20330_2932_1_818 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_967 p ec20330_2932_1_151 ec20330_2932_1_329 (ec20330_2932_1_818 p) (ec20330_2932_1_1054 p)

private theorem ec20330_2932_1_1056 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_446 (ec20330_2932_1_989 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_446 (ec20330_2932_1_355 p) (ec20330_2932_1_989 p) (ec20330_2932_1_1050 p)

private theorem ec20330_2932_1_1057 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) ec20330_2932_1_85 (ec20330_2932_1_720 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_967 p ec20330_2932_1_85 (ec20330_2932_1_492 p) (ec20330_2932_1_720 p) (ec20330_2932_1_1055 p)

private theorem ec20330_2932_1_1058 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) ec20330_2932_1_53 (ec20330_2932_1_566 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_967 p ec20330_2932_1_53 (ec20330_2932_1_354 p) (ec20330_2932_1_566 p) (ec20330_2932_1_1057 p)

private theorem ec20330_2932_1_1059 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_416 (ec20330_2932_1_987 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_416 (ec20330_2932_1_518 p) (ec20330_2932_1_987 p) (ec20330_2932_1_1056 p)

private theorem ec20330_2932_1_1060 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) ec20330_2932_1_10 (ec20330_2932_1_455 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_967 p ec20330_2932_1_10 ec20330_2932_1_72 (ec20330_2932_1_455 p) (ec20330_2932_1_1058 p)

private theorem ec20330_2932_1_1061 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p)) ec20330_2932_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_377 ec20330_2932_1_10) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_970 p ec20330_2932_1_10 ec20330_2932_1_72 (ec20330_2932_1_455 p) (ec20330_2932_1_1058 p)

private theorem ec20330_2932_1_1062 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_408 (ec20330_2932_1_984 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_408 ec20330_2932_1_329 (ec20330_2932_1_984 p) (ec20330_2932_1_1059 p)

private theorem ec20330_2932_1_1063 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_371 (ec20330_2932_1_978 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_371 (ec20330_2932_1_492 p) (ec20330_2932_1_978 p) (ec20330_2932_1_1062 p)

private theorem ec20330_2932_1_1064 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec20330_2932_1_384 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_97 p) ec20330_2932_1_372) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add ec20330_2932_1_472 ec20330_2932_1_644) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_911 p (ec20330_2932_1_384 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_97 p) ec20330_2932_1_372) ec20330_2932_1_472 ec20330_2932_1_644 (ec20330_2932_1_905 p ec20330_2932_1_150 (ec20330_2932_1_384 p) (ec20330_2932_1_700 p) (ec20330_2932_1_1032 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec20330_2932_1_902 p) (ec20330_2932_1_97 p) ec20330_2932_1_372 ec20330_2932_1_430 ec20330_2932_1_417 (ec20330_2932_1_1040 p) (ec20330_2932_1_930 p (nat_lit 2) (ec20330_2932_1_1044 p)))

private theorem ec20330_2932_1_1065 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_646 (Nat.add ec20330_2932_1_493 ec20330_2932_1_778) (Bool.or Bool.true Bool.true) :=
  ec20330_2932_1_653 ec20330_2932_1_493 ec20330_2932_1_778 Bool.true Bool.true (ec20330_2932_1_652 ec20330_2932_1_479 Bool.true (nat_lit 38399) (ec20330_2932_1_651 ec20330_2932_1_123 ec20330_2932_1_64 ec20330_2932_1_283 ec20330_2932_1_322 (ec20330_2932_1_731 (nat_lit 69) ec20330_2932_1_955) (ec20330_2932_1_650 ec20330_2932_1_33 ec20330_2932_1_296 (nat_lit 100) (ec20330_2932_1_642 ec20330_2932_1_52 ec20330_2932_1_33 ec20330_2932_1_340 ec20330_2932_1_860)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607 (Nat.add ec20330_2932_1_398 ec20330_2932_1_434) ec20330_2932_1_123 ec20330_2932_1_64 (Nat.mul (nat_lit 69) ec20330_2932_1_154) (Nat.mul (nat_lit 100) ec20330_2932_1_270) (ec20330_2932_1_673 ec20330_2932_1_72 ec20330_2932_1_154 (nat_lit 69) (ec20330_2932_1_661 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec20330_2932_1_921)) (ec20330_2932_1_669 ec20330_2932_1_33 ec20330_2932_1_270 (nat_lit 100) (ec20330_2932_1_665 ec20330_2932_1_44 ec20330_2932_1_33 ec20330_2932_1_525 ec20330_2932_1_659)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec20330_2932_1_663 ec20330_2932_1_398 ec20330_2932_1_434 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec20330_2932_1_663 ec20330_2932_1_123 ec20330_2932_1_376 ec20330_2932_1_229 ec20330_2932_1_281 (ec20330_2932_1_669 ec20330_2932_1_72 ec20330_2932_1_142 (nat_lit 69) (ec20330_2932_1_665 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec20330_2932_1_921)) (ec20330_2932_1_673 ec20330_2932_1_345 ec20330_2932_1_230 (nat_lit 100) (ec20330_2932_1_661 ec20330_2932_1_14 ec20330_2932_1_345 ec20330_2932_1_190 ec20330_2932_1_867)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec20330_2932_1_663 ec20330_2932_1_401 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec20330_2932_1_663 ec20330_2932_1_345 ec20330_2932_1_33 ec20330_2932_1_197 ec20330_2932_1_252 (ec20330_2932_1_665 ec20330_2932_1_14 ec20330_2932_1_345 ec20330_2932_1_190 ec20330_2932_1_867) (ec20330_2932_1_661 ec20330_2932_1_44 ec20330_2932_1_33 ec20330_2932_1_525 ec20330_2932_1_659) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec20330_2932_1_653 ec20330_2932_1_507 ec20330_2932_1_628 Bool.true Bool.false (ec20330_2932_1_652 ec20330_2932_1_489 Bool.true (nat_lit 99) (ec20330_2932_1_651 ec20330_2932_1_129 ec20330_2932_1_67 ec20330_2932_1_287 ec20330_2932_1_337 (ec20330_2932_1_731 (nat_lit 61479) ec20330_2932_1_955) (ec20330_2932_1_650 ec20330_2932_1_31 ec20330_2932_1_315 (nat_lit 6400) (ec20330_2932_1_642 ec20330_2932_1_90 ec20330_2932_1_31 ec20330_2932_1_460 ec20330_2932_1_643)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462 (Nat.add ec20330_2932_1_458 ec20330_2932_1_454) ec20330_2932_1_129 ec20330_2932_1_67 (Nat.mul (nat_lit 61479) ec20330_2932_1_175) (Nat.mul (nat_lit 6400) ec20330_2932_1_204) (ec20330_2932_1_567 ec20330_2932_1_72 ec20330_2932_1_175 (nat_lit 61479) (ec20330_2932_1_547 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec20330_2932_1_871)) (ec20330_2932_1_557 ec20330_2932_1_31 ec20330_2932_1_204 (nat_lit 6400) (ec20330_2932_1_546 ec20330_2932_1_0 ec20330_2932_1_31 ec20330_2932_1_207 ec20330_2932_1_814)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec20330_2932_1_549 ec20330_2932_1_458 ec20330_2932_1_454 Bool.true Bool.false (ec20330_2932_1_556 ec20330_2932_1_429 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec20330_2932_1_549 ec20330_2932_1_130 ec20330_2932_1_75 ec20330_2932_1_191 ec20330_2932_1_306 (ec20330_2932_1_557 ec20330_2932_1_72 ec20330_2932_1_144 (nat_lit 20493) (ec20330_2932_1_546 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec20330_2932_1_871)) (ec20330_2932_1_567 ec20330_2932_1_30 ec20330_2932_1_259 (nat_lit 12800) (ec20330_2932_1_547 ec20330_2932_1_43 ec20330_2932_1_30 ec20330_2932_1_339 ec20330_2932_1_550)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606 (Nat.add ec20330_2932_1_435 ec20330_2932_1_482) ec20330_2932_1_130 ec20330_2932_1_75 (Nat.mul (nat_lit 20493) ec20330_2932_1_159) (Nat.mul (nat_lit 12800) ec20330_2932_1_285) (ec20330_2932_1_672 ec20330_2932_1_72 ec20330_2932_1_159 (nat_lit 20493) (ec20330_2932_1_658 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec20330_2932_1_920)) (ec20330_2932_1_670 ec20330_2932_1_30 ec20330_2932_1_285 (nat_lit 12800) (ec20330_2932_1_668 ec20330_2932_1_61 ec20330_2932_1_30 ec20330_2932_1_516 ec20330_2932_1_664)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec20330_2932_1_667 ec20330_2932_1_435 ec20330_2932_1_482 Bool.true Bool.false (ec20330_2932_1_671 ec20330_2932_1_391 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec20330_2932_1_667 ec20330_2932_1_123 ec20330_2932_1_376 ec20330_2932_1_219 ec20330_2932_1_273 (ec20330_2932_1_670 ec20330_2932_1_72 ec20330_2932_1_165 (nat_lit 69) (ec20330_2932_1_668 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec20330_2932_1_920)) (ec20330_2932_1_672 ec20330_2932_1_345 ec20330_2932_1_208 (nat_lit 100) (ec20330_2932_1_658 ec20330_2932_1_22 ec20330_2932_1_345 ec20330_2932_1_222 ec20330_2932_1_868)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec20330_2932_1_671 ec20330_2932_1_441 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec20330_2932_1_667 ec20330_2932_1_364 ec20330_2932_1_68 ec20330_2932_1_282 ec20330_2932_1_300 (ec20330_2932_1_670 ec20330_2932_1_345 ec20330_2932_1_211 (nat_lit 594) (ec20330_2932_1_668 ec20330_2932_1_22 ec20330_2932_1_345 ec20330_2932_1_222 ec20330_2932_1_868)) (ec20330_2932_1_672 ec20330_2932_1_30 ec20330_2932_1_276 (nat_lit 256) (ec20330_2932_1_658 ec20330_2932_1_61 ec20330_2932_1_30 ec20330_2932_1_516 ec20330_2932_1_664)) ec20330_2932_1_250)))))) (ec20330_2932_1_556 ec20330_2932_1_428 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec20330_2932_1_549 ec20330_2932_1_73 ec20330_2932_1_31 ec20330_2932_1_308 ec20330_2932_1_189 (ec20330_2932_1_557 ec20330_2932_1_30 ec20330_2932_1_258 (nat_lit 6) (ec20330_2932_1_546 ec20330_2932_1_43 ec20330_2932_1_30 ec20330_2932_1_339 ec20330_2932_1_550)) (ec20330_2932_1_547 ec20330_2932_1_0 ec20330_2932_1_31 ec20330_2932_1_207 ec20330_2932_1_814) ec20330_2932_1_103)))))) (ec20330_2932_1_652 ec20330_2932_1_617 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec20330_2932_1_646 ec20330_2932_1_206 ec20330_2932_1_32 ec20330_2932_1_500 ec20330_2932_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec20330_2932_1_646 ec20330_2932_1_63 ec20330_2932_1_31 ec20330_2932_1_316 ec20330_2932_1_325 (ec20330_2932_1_655 ec20330_2932_1_33 ec20330_2932_1_302 (nat_lit 6) (ec20330_2932_1_645 ec20330_2932_1_52 ec20330_2932_1_33 ec20330_2932_1_340 ec20330_2932_1_860)) (ec20330_2932_1_645 ec20330_2932_1_90 ec20330_2932_1_31 ec20330_2932_1_460 ec20330_2932_1_643)) (ec20330_2932_1_642 ec20330_2932_1_24 ec20330_2932_1_32 ec20330_2932_1_201 ec20330_2932_1_904) ec20330_2932_1_248)))

private theorem ec20330_2932_1_1066 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) ec20330_2932_1_763 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_761 ec20330_2932_1_763) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_972 p ec20330_2932_1_761 ec20330_2932_1_763 Bool.false Bool.false (ec20330_2932_1_971 p ec20330_2932_1_744 Bool.false (nat_lit 24) (ec20330_2932_1_973 p (ec20330_2932_1_518 p) (ec20330_2932_1_388 p) ec20330_2932_1_523 ec20330_2932_1_558 (ec20330_2932_1_969 p ec20330_2932_1_278 (ec20330_2932_1_518 p) (ec20330_2932_1_877 p) (ec20330_2932_1_1047 p)) (ec20330_2932_1_974 p (ec20330_2932_1_355 p) ec20330_2932_1_531 (nat_lit 3) (ec20330_2932_1_970 p ec20330_2932_1_292 (ec20330_2932_1_355 p) (ec20330_2932_1_897 p) (ec20330_2932_1_1038 p))) (ec20330_2932_1_807 p)))

private theorem ec20330_2932_1_1067 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add ec20330_2932_1_727 ec20330_2932_1_433) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_914 p ec20330_2932_1_727 ec20330_2932_1_433 Bool.false Bool.true (ec20330_2932_1_908 p ec20330_2932_1_717 Bool.false (nat_lit 449) (ec20330_2932_1_911 p ec20330_2932_1_364 ec20330_2932_1_68 ec20330_2932_1_422 ec20330_2932_1_560 (ec20330_2932_1_910 p ec20330_2932_1_345 ec20330_2932_1_409 (nat_lit 594) (ec20330_2932_1_1046 p)) (ec20330_2932_1_913 p ec20330_2932_1_30 ec20330_2932_1_537 (nat_lit 256) (ec20330_2932_1_903 p ec20330_2932_1_324 ec20330_2932_1_30 (ec20330_2932_1_869 p) (ec20330_2932_1_992 p))) ec20330_2932_1_250)) (ec20330_2932_1_908 p ec20330_2932_1_392 Bool.true (nat_lit 255092) (ec20330_2932_1_909 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_2932_1_72 (nat_lit 0) ec20330_2932_1_362 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec20330_2932_1_902 p)) (ec20330_2932_1_903 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3907172)) (ec20330_2932_1_1045 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec20330_2932_1_1068 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add ec20330_2932_1_684 ec20330_2932_1_753) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_914 p ec20330_2932_1_684 ec20330_2932_1_753 Bool.false Bool.false (ec20330_2932_1_908 p ec20330_2932_1_677 Bool.false (nat_lit 115199) (ec20330_2932_1_912 p ec20330_2932_1_345 ec20330_2932_1_33 ec20330_2932_1_409 ec20330_2932_1_483 (ec20330_2932_1_1046 p) (ec20330_2932_1_903 p ec20330_2932_1_202 ec20330_2932_1_33 (ec20330_2932_1_800 p) (ec20330_2932_1_1029 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec20330_2932_1_908 p ec20330_2932_1_736 Bool.false (nat_lit 19199) (ec20330_2932_1_912 p ec20330_2932_1_73 ec20330_2932_1_31 ec20330_2932_1_562 ec20330_2932_1_501 (ec20330_2932_1_910 p ec20330_2932_1_30 ec20330_2932_1_542 (nat_lit 6) (ec20330_2932_1_905 p ec20330_2932_1_324 ec20330_2932_1_30 (ec20330_2932_1_869 p) (ec20330_2932_1_992 p))) (ec20330_2932_1_903 p ec20330_2932_1_274 ec20330_2932_1_31 (ec20330_2932_1_822 p) (ec20330_2932_1_1028 p)) ec20330_2932_1_103))

private theorem ec20330_2932_1_1069 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_2932_1_355 p) (ec20330_2932_1_352 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_701 ec20330_2932_1_706) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1009 p (ec20330_2932_1_355 p) (ec20330_2932_1_352 p) ec20330_2932_1_701 ec20330_2932_1_706 (ec20330_2932_1_1000 p ec20330_2932_1_446 (ec20330_2932_1_355 p) (ec20330_2932_1_989 p) (ec20330_2932_1_1050 p)) (ec20330_2932_1_1049 p)

private theorem ec20330_2932_1_1070 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_701 ec20330_2932_1_706) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1069 p (ec20330_2932_1_127 p)

private theorem ec20330_2932_1_1071 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) ec20330_2932_1_329 ec20330_2932_1_683 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_492 p) ec20330_2932_1_329) (Nat.add ec20330_2932_1_675 ec20330_2932_1_683) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1008 p (ec20330_2932_1_492 p) ec20330_2932_1_329 ec20330_2932_1_675 ec20330_2932_1_683 (ec20330_2932_1_1001 p ec20330_2932_1_371 (ec20330_2932_1_492 p) (ec20330_2932_1_978 p) (ec20330_2932_1_1062 p))

private theorem ec20330_2932_1_1072 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (ec20330_2932_1_518 p) ec20330_2932_1_693 → @Eq Real (ec20330_2932_1_492 p) (ec20330_2932_1_518 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_678 ec20330_2932_1_693) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1009 p (ec20330_2932_1_492 p) (ec20330_2932_1_518 p) ec20330_2932_1_678 ec20330_2932_1_693 (ec20330_2932_1_1000 p ec20330_2932_1_371 (ec20330_2932_1_492 p) (ec20330_2932_1_978 p) (ec20330_2932_1_1062 p))

private theorem ec20330_2932_1_1073 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) ec20330_2932_1_886 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add ec20330_2932_1_805 ec20330_2932_1_886) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_914 p ec20330_2932_1_805 ec20330_2932_1_886 Bool.true Bool.true (ec20330_2932_1_1067 p)

private theorem ec20330_2932_1_1074 :
    @LT.lt Real Real.instLT ec20330_2932_1_133 ec20330_2932_1_77 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575 (Nat.add ec20330_2932_1_493 ec20330_2932_1_778) ec20330_2932_1_133 ec20330_2932_1_77 (Nat.mul (nat_lit 3519) ec20330_2932_1_187) (Nat.mul (nat_lit 256) ec20330_2932_1_284) (ec20330_2932_1_650 ec20330_2932_1_72 ec20330_2932_1_187 (nat_lit 3519) (ec20330_2932_1_642 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec20330_2932_1_947)) (ec20330_2932_1_655 ec20330_2932_1_32 ec20330_2932_1_284 (nat_lit 256) (ec20330_2932_1_645 ec20330_2932_1_24 ec20330_2932_1_32 ec20330_2932_1_201 ec20330_2932_1_904)) (nat_lit 2499) ((by decide +kernel)) ec20330_2932_1_1065

private theorem ec20330_2932_1_1075 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_2932_1_492 p) (ec20330_2932_1_518 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_474 ec20330_2932_1_517) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_973 p (ec20330_2932_1_492 p) (ec20330_2932_1_518 p) ec20330_2932_1_474 ec20330_2932_1_517 (ec20330_2932_1_969 p ec20330_2932_1_85 (ec20330_2932_1_492 p) (ec20330_2932_1_720 p) (ec20330_2932_1_1055 p)) (ec20330_2932_1_970 p ec20330_2932_1_278 (ec20330_2932_1_518 p) (ec20330_2932_1_877 p) (ec20330_2932_1_1047 p))

private theorem ec20330_2932_1_1076 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_474 ec20330_2932_1_517) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1075 p (ec20330_2932_1_390 p)

private theorem ec20330_2932_1_1077 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_2932_1_354 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_499 ec20330_2932_1_351) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1000 p ec20330_2932_1_351 (ec20330_2932_1_354 p) (ec20330_2932_1_961 p) (ec20330_2932_1_1063 p)

private theorem ec20330_2932_1_1078 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (ec20330_2932_1_354 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 ec20330_2932_1_351) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1001 p ec20330_2932_1_351 (ec20330_2932_1_354 p) (ec20330_2932_1_961 p) (ec20330_2932_1_1063 p)

private theorem ec20330_2932_1_1079 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_351 (ec20330_2932_1_961 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_351 (ec20330_2932_1_354 p) (ec20330_2932_1_961 p) (ec20330_2932_1_1063 p)

private theorem ec20330_2932_1_1080 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_352 p) ec20330_2932_1_115) (Nat.add ec20330_2932_1_554 ec20330_2932_1_452) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_976 p (ec20330_2932_1_352 p) ec20330_2932_1_115 ec20330_2932_1_554 ec20330_2932_1_452 (ec20330_2932_1_1039 p) (ec20330_2932_1_982 p (nat_lit 1048576) (ec20330_2932_1_1061 p))

private theorem ec20330_2932_1_1081 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 74)) ec20330_2932_1_840) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_840 Bool.false (nat_lit 74) (ec20330_2932_1_1070 p)

private theorem ec20330_2932_1_1082 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.mul (Nat.succ (nat_lit 24)) ec20330_2932_1_713) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_971 p ec20330_2932_1_713 Bool.false (nat_lit 24) (ec20330_2932_1_1076 p)

private theorem ec20330_2932_1_1083 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_589 (Nat.add ec20330_2932_1_209 ec20330_2932_1_271) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec20330_2932_1_589 ec20330_2932_1_133 ec20330_2932_1_77 ec20330_2932_1_209 ec20330_2932_1_271 (ec20330_2932_1_601 ec20330_2932_1_72 ec20330_2932_1_156 (nat_lit 3519) (ec20330_2932_1_596 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec20330_2932_1_884)) (ec20330_2932_1_600 ec20330_2932_1_32 ec20330_2932_1_225 (nat_lit 256) (ec20330_2932_1_595 ec20330_2932_1_3 ec20330_2932_1_32 ec20330_2932_1_233 ec20330_2932_1_836)) ec20330_2932_1_1074

private theorem ec20330_2932_1_1084 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_589 ec20330_2932_1_431 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_589 (Nat.add ec20330_2932_1_403 ec20330_2932_1_431) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec20330_2932_1_589 ec20330_2932_1_403 ec20330_2932_1_431 Bool.true Bool.false ec20330_2932_1_1083

private theorem ec20330_2932_1_1085 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add ec20330_2932_1_698 ec20330_2932_1_718) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_914 p ec20330_2932_1_698 ec20330_2932_1_718 Bool.false Bool.false (ec20330_2932_1_908 p ec20330_2932_1_682 Bool.false (nat_lit 6399) (ec20330_2932_1_912 p (ec20330_2932_1_147 p) (ec20330_2932_1_384 p) ec20330_2932_1_439 ec20330_2932_1_473 (ec20330_2932_1_910 p (ec20330_2932_1_97 p) ec20330_2932_1_420 (nat_lit 4) (ec20330_2932_1_905 p ec20330_2932_1_50 (ec20330_2932_1_97 p) ec20330_2932_1_524 (ec20330_2932_1_1036 p))) (ec20330_2932_1_903 p ec20330_2932_1_150 (ec20330_2932_1_384 p) (ec20330_2932_1_700 p) (ec20330_2932_1_1032 p)) (ec20330_2932_1_312 p))) (ec20330_2932_1_908 p ec20330_2932_1_707 Bool.false (nat_lit 19199) (ec20330_2932_1_912 p ec20330_2932_1_32 ec20330_2932_1_186 ec20330_2932_1_442 ec20330_2932_1_527 (ec20330_2932_1_905 p ec20330_2932_1_89 ec20330_2932_1_32 (ec20330_2932_1_624 p) (ec20330_2932_1_1035 p)) (ec20330_2932_1_903 p ec20330_2932_1_305 ec20330_2932_1_186 (ec20330_2932_1_843 p) (ec20330_2932_1_1024 p)) ec20330_2932_1_335))

private theorem ec20330_2932_1_1086 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (ec20330_2932_1_393 p) ec20330_2932_1_647 → @Eq Real (ec20330_2932_1_393 p) (ec20330_2932_1_354 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_657 ec20330_2932_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec20330_2932_1_998 p) (ec20330_2932_1_354 p) (ec20330_2932_1_393 p) ec20330_2932_1_657 ec20330_2932_1_647 (ec20330_2932_1_1077 p)

private theorem ec20330_2932_1_1087 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_492 p) ec20330_2932_1_329) (Nat.add ec20330_2932_1_466 ec20330_2932_1_486) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_976 p (ec20330_2932_1_492 p) ec20330_2932_1_329 ec20330_2932_1_466 ec20330_2932_1_486 (ec20330_2932_1_970 p ec20330_2932_1_85 (ec20330_2932_1_492 p) (ec20330_2932_1_720 p) (ec20330_2932_1_1055 p)) (ec20330_2932_1_970 p ec20330_2932_1_151 ec20330_2932_1_329 (ec20330_2932_1_818 p) (ec20330_2932_1_1054 p))

private theorem ec20330_2932_1_1088 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec20330_2932_1_589 (Nat.add ec20330_2932_1_403 ec20330_2932_1_431) (Bool.or Bool.true Bool.false) :=
  ec20330_2932_1_1084 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec20330_2932_1_589 ec20330_2932_1_410 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec20330_2932_1_589 ec20330_2932_1_32 ec20330_2932_1_186 ec20330_2932_1_235 ec20330_2932_1_275 (ec20330_2932_1_596 ec20330_2932_1_3 ec20330_2932_1_32 ec20330_2932_1_233 ec20330_2932_1_836) (ec20330_2932_1_595 ec20330_2932_1_49 ec20330_2932_1_186 ec20330_2932_1_343 ec20330_2932_1_597) ec20330_2932_1_335))

private theorem ec20330_2932_1_1089 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_334 (ec20330_2932_1_956 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_334 (ec20330_2932_1_393 p) (ec20330_2932_1_956 p) (ec20330_2932_1_1079 p)

private theorem ec20330_2932_1_1090 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_2932_1_393 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_499 ec20330_2932_1_334) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1000 p ec20330_2932_1_334 (ec20330_2932_1_393 p) (ec20330_2932_1_956 p) (ec20330_2932_1_1079 p)

private theorem ec20330_2932_1_1091 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (ec20330_2932_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 ec20330_2932_1_334) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1001 p ec20330_2932_1_334 (ec20330_2932_1_393 p) (ec20330_2932_1_956 p) (ec20330_2932_1_1079 p)

private theorem ec20330_2932_1_1092 :
    @LT.lt Real Real.instLT ec20330_2932_1_133 ec20330_2932_1_249 :=
  ec20330_2932_1_141 ec20330_2932_1_519 ec20330_2932_1_637 ec20330_2932_1_133 ec20330_2932_1_249 ec20330_2932_1_195 ec20330_2932_1_298 (ec20330_2932_1_600 ec20330_2932_1_72 ec20330_2932_1_171 (nat_lit 3519) (ec20330_2932_1_595 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec20330_2932_1_884)) (ec20330_2932_1_601 ec20330_2932_1_186 ec20330_2932_1_251 (nat_lit 256) (ec20330_2932_1_596 ec20330_2932_1_49 ec20330_2932_1_186 ec20330_2932_1_343 ec20330_2932_1_597)) (nat_lit 0) ((by decide +kernel)) ec20330_2932_1_1088

private theorem ec20330_2932_1_1093 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.add ec20330_2932_1_726 ec20330_2932_1_629) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_944 p ec20330_2932_1_726 ec20330_2932_1_629 Bool.false Bool.false (ec20330_2932_1_940 p ec20330_2932_1_715 Bool.false (nat_lit 99) (ec20330_2932_1_942 p (ec20330_2932_1_126 p) (ec20330_2932_1_37 p) ec20330_2932_1_522 ec20330_2932_1_475 (ec20330_2932_1_935 p ec20330_2932_1_320 (ec20330_2932_1_126 p) (ec20330_2932_1_922 p) (ec20330_2932_1_934 p)) (ec20330_2932_1_938 p ec20330_2932_1_210 (ec20330_2932_1_37 p) (ec20330_2932_1_873 p) (ec20330_2932_1_1030 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec20330_2932_1_37 p)).2)) (ec20330_2932_1_940 p ec20330_2932_1_614 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec20330_2932_1_936 p) (ec20330_2932_1_354 p) (ec20330_2932_1_393 p) ec20330_2932_1_427 ec20330_2932_1_346 (ec20330_2932_1_935 p ec20330_2932_1_86 (ec20330_2932_1_354 p) (ec20330_2932_1_816 p) (ec20330_2932_1_1037 p)) (ec20330_2932_1_938 p (nat_lit 1) (ec20330_2932_1_393 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1844674407370955164000)) (ec20330_2932_1_1051 p)) (ec20330_2932_1_378 p)))

private theorem ec20330_2932_1_1094 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (ec20330_2932_1_686 p) ec20330_2932_1_543 → @LT.lt Real Real.instLT (ec20330_2932_1_393 p) (ec20330_2932_1_686 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_640 ec20330_2932_1_543) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1004 p (ec20330_2932_1_393 p) (ec20330_2932_1_686 p) ec20330_2932_1_640 ec20330_2932_1_543 (ec20330_2932_1_1090 p)

private theorem ec20330_2932_1_1095 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.add ec20330_2932_1_662 ec20330_2932_1_437) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_944 p ec20330_2932_1_662 ec20330_2932_1_437 Bool.true Bool.true (ec20330_2932_1_939 p ec20330_2932_1_376 ec20330_2932_1_107 ec20330_2932_1_461 ec20330_2932_1_405 (ec20330_2932_1_943 p ec20330_2932_1_345 ec20330_2932_1_449 (nat_lit 100) (ec20330_2932_1_935 p ec20330_2932_1_168 ec20330_2932_1_345 (ec20330_2932_1_851 p) (ec20330_2932_1_1033 p))) (ec20330_2932_1_941 p ec20330_2932_1_72 ec20330_2932_1_361 (nat_lit 70) (ec20330_2932_1_1052 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec20330_2932_1_940 p ec20330_2932_1_404 Bool.true (nat_lit 461168601842738790329) (ec20330_2932_1_939 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_2932_1_72 (nat_lit 0) ec20330_2932_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec20330_2932_1_936 p)) (ec20330_2932_1_1052 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec20330_2932_1_1096 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_314 (ec20330_2932_1_933 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_314 (ec20330_2932_1_680 p) (ec20330_2932_1_933 p) (ec20330_2932_1_1089 p)

private theorem ec20330_2932_1_1097 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (ec20330_2932_1_680 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 ec20330_2932_1_314) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1001 p ec20330_2932_1_314 (ec20330_2932_1_680 p) (ec20330_2932_1_933 p) (ec20330_2932_1_1089 p)

private theorem ec20330_2932_1_1098 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_2932_1_680 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_499 ec20330_2932_1_314) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1000 p ec20330_2932_1_314 (ec20330_2932_1_680 p) (ec20330_2932_1_933 p) (ec20330_2932_1_1089 p)

private theorem ec20330_2932_1_1099 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_618 p) (Nat.add ec20330_2932_1_209 ec20330_2932_1_271) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_2932_1_618 p) ec20330_2932_1_133 ec20330_2932_1_249 ec20330_2932_1_209 ec20330_2932_1_271 (ec20330_2932_1_619 p ec20330_2932_1_72 ec20330_2932_1_156 (nat_lit 3519) (ec20330_2932_1_610 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec20330_2932_1_891 p))) (ec20330_2932_1_621 p ec20330_2932_1_186 ec20330_2932_1_225 (nat_lit 256) (ec20330_2932_1_611 p ec20330_2932_1_3 ec20330_2932_1_186 ec20330_2932_1_233 (ec20330_2932_1_844 p))) ec20330_2932_1_1092

private theorem ec20330_2932_1_1100 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec20330_2932_1_376 ec20330_2932_1_107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_521 ec20330_2932_1_448) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_977 p ec20330_2932_1_376 ec20330_2932_1_107 ec20330_2932_1_521 ec20330_2932_1_448 (ec20330_2932_1_975 p ec20330_2932_1_345 ec20330_2932_1_498 (nat_lit 100) (ec20330_2932_1_969 p ec20330_2932_1_205 ec20330_2932_1_345 (ec20330_2932_1_853 p) (ec20330_2932_1_1053 p))) (ec20330_2932_1_982 p (nat_lit 70) (ec20330_2932_1_1061 p))

private theorem ec20330_2932_1_1101 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_521 ec20330_2932_1_448) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1100 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec20330_2932_1_1102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_618 p) ec20330_2932_1_431 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_618 p) (Nat.add ec20330_2932_1_403 ec20330_2932_1_431) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_618 p) ec20330_2932_1_403 ec20330_2932_1_431 Bool.true Bool.false (ec20330_2932_1_1099 p)

private theorem ec20330_2932_1_1103 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec20330_2932_1_329 ec20330_2932_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_488 ec20330_2932_1_444) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_973 p ec20330_2932_1_329 ec20330_2932_1_116 ec20330_2932_1_488 ec20330_2932_1_444 (ec20330_2932_1_969 p ec20330_2932_1_151 ec20330_2932_1_329 (ec20330_2932_1_818 p) (ec20330_2932_1_1054 p)) (ec20330_2932_1_982 p (nat_lit 3) (ec20330_2932_1_1061 p))

private theorem ec20330_2932_1_1104 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_488 ec20330_2932_1_444) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1103 p ec20330_2932_1_465

private theorem ec20330_2932_1_1105 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) ec20330_2932_1_832 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.add ec20330_2932_1_772 ec20330_2932_1_832) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_944 p ec20330_2932_1_772 ec20330_2932_1_832 Bool.true Bool.false (ec20330_2932_1_1095 p)

private theorem ec20330_2932_1_1106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.mul (Nat.succ (nat_lit 32767)) ec20330_2932_1_709) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_971 p ec20330_2932_1_709 Bool.true (nat_lit 32767) (ec20330_2932_1_1101 p)

private theorem ec20330_2932_1_1107 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_2932_1_680 p) (ec20330_2932_1_638 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_582 ec20330_2932_1_704) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_973 p (ec20330_2932_1_680 p) (ec20330_2932_1_638 p) ec20330_2932_1_582 ec20330_2932_1_704 (ec20330_2932_1_969 p ec20330_2932_1_348 (ec20330_2932_1_680 p) (ec20330_2932_1_952 p) (ec20330_2932_1_966 p)) (ec20330_2932_1_1087 p)

private theorem ec20330_2932_1_1108 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.mul (Nat.succ (nat_lit 24)) ec20330_2932_1_690) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_971 p ec20330_2932_1_690 Bool.false (nat_lit 24) (ec20330_2932_1_1104 p)

private theorem ec20330_2932_1_1109 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_582 ec20330_2932_1_704) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1107 p (ec20330_2932_1_639 p)

private theorem ec20330_2932_1_1110 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec20330_2932_1_413 p) (ec20330_2932_1_476 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_585 ec20330_2932_1_722) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_977 p (ec20330_2932_1_413 p) (ec20330_2932_1_476 p) ec20330_2932_1_585 ec20330_2932_1_722 (ec20330_2932_1_975 p (ec20330_2932_1_380 p) ec20330_2932_1_570 (nat_lit 65536) (ec20330_2932_1_969 p ec20330_2932_1_338 (ec20330_2932_1_380 p) (ec20330_2932_1_948 p) (ec20330_2932_1_1026 p))) (ec20330_2932_1_1080 p)

private theorem ec20330_2932_1_1111 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_585 ec20330_2932_1_722) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1110 p (ec20330_2932_1_530 p)

private theorem ec20330_2932_1_1112 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_2932_1_518 p) (ec20330_2932_1_388 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_692 ec20330_2932_1_710) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1009 p (ec20330_2932_1_518 p) (ec20330_2932_1_388 p) ec20330_2932_1_692 ec20330_2932_1_710 (ec20330_2932_1_1000 p ec20330_2932_1_416 (ec20330_2932_1_518 p) (ec20330_2932_1_987 p) (ec20330_2932_1_1056 p)) (ec20330_2932_1_1006 p (ec20330_2932_1_355 p) ec20330_2932_1_702 (nat_lit 3) (ec20330_2932_1_1001 p ec20330_2932_1_446 (ec20330_2932_1_355 p) (ec20330_2932_1_989 p) (ec20330_2932_1_1050 p)))

private theorem ec20330_2932_1_1113 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_692 ec20330_2932_1_710) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1112 p (ec20330_2932_1_807 p)

private theorem ec20330_2932_1_1114 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (ec20330_2932_1_638 p) ec20330_2932_1_827 → @Eq Real (ec20330_2932_1_680 p) (ec20330_2932_1_638 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_633 ec20330_2932_1_827) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1009 p (ec20330_2932_1_680 p) (ec20330_2932_1_638 p) ec20330_2932_1_633 ec20330_2932_1_827 (ec20330_2932_1_1098 p)

private theorem ec20330_2932_1_1115 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (ec20330_2932_1_365 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 ec20330_2932_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1001 p ec20330_2932_1_307 (ec20330_2932_1_365 p) (ec20330_2932_1_923 p) (ec20330_2932_1_1096 p)

private theorem ec20330_2932_1_1116 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_307 (ec20330_2932_1_923 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_307 (ec20330_2932_1_365 p) (ec20330_2932_1_923 p) (ec20330_2932_1_1096 p)

private theorem ec20330_2932_1_1117 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_2932_1_365 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_499 ec20330_2932_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1000 p ec20330_2932_1_307 (ec20330_2932_1_365 p) (ec20330_2932_1_923 p) (ec20330_2932_1_1096 p)

private theorem ec20330_2932_1_1118 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) ec20330_2932_1_481 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_719 ec20330_2932_1_481) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_972 p ec20330_2932_1_719 ec20330_2932_1_481 Bool.true Bool.true (ec20330_2932_1_1106 p)

private theorem ec20330_2932_1_1119 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec20330_2932_1_124 (ec20330_2932_1_354 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_450 ec20330_2932_1_443) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_977 p ec20330_2932_1_124 (ec20330_2932_1_354 p) ec20330_2932_1_450 ec20330_2932_1_443 (ec20330_2932_1_975 p ec20330_2932_1_72 ec20330_2932_1_418 (nat_lit 18446744073709551616) (ec20330_2932_1_969 p ec20330_2932_1_10 ec20330_2932_1_72 (ec20330_2932_1_455 p) (ec20330_2932_1_1058 p))) (ec20330_2932_1_970 p ec20330_2932_1_53 (ec20330_2932_1_354 p) (ec20330_2932_1_566 p) (ec20330_2932_1_1057 p))

private theorem ec20330_2932_1_1120 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_2932_1_393 p) (ec20330_2932_1_354 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_447 ec20330_2932_1_395) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec20330_2932_1_968 p) (ec20330_2932_1_354 p) (ec20330_2932_1_393 p) ec20330_2932_1_447 ec20330_2932_1_395 (ec20330_2932_1_969 p ec20330_2932_1_53 (ec20330_2932_1_354 p) (ec20330_2932_1_566 p) (ec20330_2932_1_1057 p)) (ec20330_2932_1_970 p (nat_lit 1) (ec20330_2932_1_393 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120892581961462917503386700)) (ec20330_2932_1_1060 p))

private theorem ec20330_2932_1_1121 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_447 ec20330_2932_1_395) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1120 p (ec20330_2932_1_378 p)

private theorem ec20330_2932_1_1122 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.mul (Nat.succ (nat_lit 24)) ec20330_2932_1_817) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_971 p ec20330_2932_1_817 Bool.false (nat_lit 24) (ec20330_2932_1_1109 p)

private theorem ec20330_2932_1_1123 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) ec20330_2932_1_872 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_705 ec20330_2932_1_872) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_972 p ec20330_2932_1_705 ec20330_2932_1_872 Bool.false Bool.false (ec20330_2932_1_1108 p)

private theorem ec20330_2932_1_1124 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.mul (Nat.succ (nat_lit 24)) ec20330_2932_1_824) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_971 p ec20330_2932_1_824 Bool.true (nat_lit 24) (ec20330_2932_1_1111 p)

private theorem ec20330_2932_1_1125 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_618 p) (Nat.add ec20330_2932_1_403 ec20330_2932_1_431) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1102 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_2932_1_618 p) ec20330_2932_1_410 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_2932_1_618 p) ec20330_2932_1_186 (ec20330_2932_1_93 p) ec20330_2932_1_235 ec20330_2932_1_275 (ec20330_2932_1_610 p ec20330_2932_1_3 ec20330_2932_1_186 ec20330_2932_1_233 (ec20330_2932_1_844 p)) (ec20330_2932_1_611 p ec20330_2932_1_49 (ec20330_2932_1_93 p) ec20330_2932_1_415 (ec20330_2932_1_612 p)) (ec20330_2932_1_1014 p)))

private theorem ec20330_2932_1_1126 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec20330_2932_1_648) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_971 p ec20330_2932_1_648 Bool.false (nat_lit 1638399) (ec20330_2932_1_1121 p)

private theorem ec20330_2932_1_1127 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) ec20330_2932_1_729 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_820 ec20330_2932_1_729) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_972 p ec20330_2932_1_820 ec20330_2932_1_729 Bool.false Bool.false (ec20330_2932_1_1122 p)

private theorem ec20330_2932_1_1128 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 24)) ec20330_2932_1_839) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_839 Bool.false (nat_lit 24) (ec20330_2932_1_1113 p)

private theorem ec20330_2932_1_1129 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (ec20330_2932_1_680 p) ec20330_2932_1_635 → @LT.lt Real Real.instLT (ec20330_2932_1_365 p) (ec20330_2932_1_680 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_625 ec20330_2932_1_635) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1004 p (ec20330_2932_1_365 p) (ec20330_2932_1_680 p) ec20330_2932_1_625 ec20330_2932_1_635 (ec20330_2932_1_1117 p)

private theorem ec20330_2932_1_1130 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_286 (ec20330_2932_1_915 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_286 ec20330_2932_1_29 (ec20330_2932_1_915 p) (ec20330_2932_1_1116 p)

private theorem ec20330_2932_1_1131 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) ec20330_2932_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 ec20330_2932_1_286) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1001 p ec20330_2932_1_286 ec20330_2932_1_29 (ec20330_2932_1_915 p) (ec20330_2932_1_1116 p)

private theorem ec20330_2932_1_1132 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_2932_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_499 ec20330_2932_1_286) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1000 p ec20330_2932_1_286 ec20330_2932_1_29 (ec20330_2932_1_915 p) (ec20330_2932_1_1116 p)

private theorem ec20330_2932_1_1133 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) ec20330_2932_1_874 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_825 ec20330_2932_1_874) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_972 p ec20330_2932_1_825 ec20330_2932_1_874 Bool.true Bool.true (ec20330_2932_1_1124 p)

private theorem ec20330_2932_1_1134 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec20330_2932_1_133 (ec20330_2932_1_172 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_141 (ec20330_2932_1_552 p) ec20330_2932_1_637 ec20330_2932_1_133 (ec20330_2932_1_172 p) ec20330_2932_1_195 ec20330_2932_1_298 (ec20330_2932_1_621 p ec20330_2932_1_72 ec20330_2932_1_171 (nat_lit 3519) (ec20330_2932_1_611 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec20330_2932_1_891 p))) (ec20330_2932_1_619 p (ec20330_2932_1_93 p) ec20330_2932_1_251 (nat_lit 256) (ec20330_2932_1_610 p ec20330_2932_1_49 (ec20330_2932_1_93 p) ec20330_2932_1_415 (ec20330_2932_1_612 p))) (nat_lit 0) ((by decide +kernel)) (ec20330_2932_1_1125 p)

private theorem ec20330_2932_1_1135 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) ec20330_2932_1_883 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_674 ec20330_2932_1_883) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_972 p ec20330_2932_1_674 ec20330_2932_1_883 Bool.false Bool.false (ec20330_2932_1_1126 p)

private theorem ec20330_2932_1_1136 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_592 p) (Nat.add ec20330_2932_1_209 ec20330_2932_1_294) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_2932_1_592 p) ec20330_2932_1_133 (ec20330_2932_1_172 p) ec20330_2932_1_209 ec20330_2932_1_294 (ec20330_2932_1_602 p ec20330_2932_1_72 ec20330_2932_1_156 (nat_lit 3519) (ec20330_2932_1_588 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec20330_2932_1_887 p))) (ec20330_2932_1_599 p (ec20330_2932_1_93 p) ec20330_2932_1_275 (nat_lit 256) (ec20330_2932_1_591 p ec20330_2932_1_49 (ec20330_2932_1_93 p) (ec20330_2932_1_373 p) (ec20330_2932_1_593 p))) (ec20330_2932_1_1134 p)

private theorem ec20330_2932_1_1137 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec20330_2932_1_393 p) (ec20330_2932_1_608 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_411 ec20330_2932_1_756) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_2932_1_968 p) (ec20330_2932_1_393 p) (ec20330_2932_1_608 p) ec20330_2932_1_411 ec20330_2932_1_756 (ec20330_2932_1_969 p (nat_lit 1) (ec20330_2932_1_393 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120892581961462917503386700)) (ec20330_2932_1_1060 p)) (ec20330_2932_1_976 p (ec20330_2932_1_380 p) ec20330_2932_1_372 ec20330_2932_1_572 ec20330_2932_1_520 (ec20330_2932_1_970 p ec20330_2932_1_338 (ec20330_2932_1_380 p) (ec20330_2932_1_948 p) (ec20330_2932_1_1026 p)) (ec20330_2932_1_974 p ec20330_2932_1_345 ec20330_2932_1_495 (nat_lit 2) (ec20330_2932_1_970 p ec20330_2932_1_205 ec20330_2932_1_345 (ec20330_2932_1_853 p) (ec20330_2932_1_1053 p))))

private theorem ec20330_2932_1_1138 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_592 p) ec20330_2932_1_432 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_592 p) (Nat.add ec20330_2932_1_424 ec20330_2932_1_432) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_592 p) ec20330_2932_1_424 ec20330_2932_1_432 Bool.true Bool.false (ec20330_2932_1_1136 p)

private theorem ec20330_2932_1_1139 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec20330_2932_1_29)) (Nat.mul (nat_lit 256) ec20330_2932_1_613) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1003 p ec20330_2932_1_29 ec20330_2932_1_613 (nat_lit 256) (ec20330_2932_1_1132 p)

private theorem ec20330_2932_1_1140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) ec20330_2932_1_845 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_841 ec20330_2932_1_845) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1010 p ec20330_2932_1_841 ec20330_2932_1_845 Bool.false Bool.false (ec20330_2932_1_1128 p)

private theorem ec20330_2932_1_1141 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (ec20330_2932_1_386 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 ec20330_2932_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1001 p ec20330_2932_1_203 (ec20330_2932_1_386 p) (ec20330_2932_1_889 p) (ec20330_2932_1_1130 p)

private theorem ec20330_2932_1_1142 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_2932_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_499 ec20330_2932_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1000 p ec20330_2932_1_203 (ec20330_2932_1_386 p) (ec20330_2932_1_889 p) (ec20330_2932_1_1130 p)

private theorem ec20330_2932_1_1143 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_203 (ec20330_2932_1_889 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_203 (ec20330_2932_1_386 p) (ec20330_2932_1_889 p) (ec20330_2932_1_1130 p)

private theorem ec20330_2932_1_1144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec20330_2932_1_345) ec20330_2932_1_583 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec20330_2932_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec20330_2932_1_345) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_626 ec20330_2932_1_583) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1005 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec20330_2932_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec20330_2932_1_345) ec20330_2932_1_626 ec20330_2932_1_583 (ec20330_2932_1_1139 p)

private theorem ec20330_2932_1_1145 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_2932_1_383 p)) (Nat.mul (nat_lit 4) ec20330_2932_1_708) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (Nat.add (Nat.add ec20330_2932_1_1012 ec20330_2932_1_1025) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec20330_2932_1_708) (ec20330_2932_1_509 ec20330_2932_1_307))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (Nat.add ec20330_2932_1_1012 ec20330_2932_1_1025) s → @LE.le Real Real.instLE (ec20330_2932_1_365 p) (ec20330_2932_1_383 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) (Nat.add ec20330_2932_1_1012 ec20330_2932_1_1025) (ec20330_2932_1_365 p) (ec20330_2932_1_383 p) (ec20330_2932_1_509 ec20330_2932_1_307) (Nat.mul (nat_lit 4) ec20330_2932_1_708) (ec20330_2932_1_1115 p)

private theorem ec20330_2932_1_1146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) ec20330_2932_1_29 ec20330_2932_1_615 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_386 p) ec20330_2932_1_29) (Nat.add ec20330_2932_1_603 ec20330_2932_1_615) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1008 p (ec20330_2932_1_386 p) ec20330_2932_1_29 ec20330_2932_1_603 ec20330_2932_1_615 (ec20330_2932_1_1141 p)

private theorem ec20330_2932_1_1147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (ec20330_2932_1_380 p) ec20330_2932_1_712 → @Eq Real (ec20330_2932_1_386 p) (ec20330_2932_1_380 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_598 ec20330_2932_1_712) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1009 p (ec20330_2932_1_386 p) (ec20330_2932_1_380 p) ec20330_2932_1_598 ec20330_2932_1_712 (ec20330_2932_1_1142 p)

private theorem ec20330_2932_1_1148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_2932_1_492 p) (ec20330_2932_1_518 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_678 ec20330_2932_1_693) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1072 p (ec20330_2932_1_1001 p ec20330_2932_1_416 (ec20330_2932_1_518 p) (ec20330_2932_1_987 p) (ec20330_2932_1_1056 p))

private theorem ec20330_2932_1_1149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_2932_1_544 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_499 ec20330_2932_1_178) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1000 p ec20330_2932_1_178 (ec20330_2932_1_544 p) (ec20330_2932_1_857 p) (ec20330_2932_1_1143 p)

private theorem ec20330_2932_1_1150 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_178 (ec20330_2932_1_857 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_178 (ec20330_2932_1_544 p) (ec20330_2932_1_857 p) (ec20330_2932_1_1143 p)

private theorem ec20330_2932_1_1151 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (ec20330_2932_1_544 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 ec20330_2932_1_178) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1001 p ec20330_2932_1_178 (ec20330_2932_1_544 p) (ec20330_2932_1_857 p) (ec20330_2932_1_1143 p)

private theorem ec20330_2932_1_1152 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_678 ec20330_2932_1_693) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1148 p (ec20330_2932_1_390 p)

private theorem ec20330_2932_1_1153 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_592 p) (Nat.add ec20330_2932_1_424 ec20330_2932_1_432) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1138 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_2932_1_592 p) ec20330_2932_1_399 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_2932_1_592 p) (ec20330_2932_1_93 p) (ec20330_2932_1_97 p) ec20330_2932_1_251 ec20330_2932_1_225 (ec20330_2932_1_588 p ec20330_2932_1_49 (ec20330_2932_1_93 p) (ec20330_2932_1_373 p) (ec20330_2932_1_593 p)) (ec20330_2932_1_591 p ec20330_2932_1_3 (ec20330_2932_1_97 p) ec20330_2932_1_233 (ec20330_2932_1_834 p)) (ec20330_2932_1_1018 p)))

private theorem ec20330_2932_1_1154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_761 ec20330_2932_1_763) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1066 p (ec20330_2932_1_971 p ec20330_2932_1_759 Bool.false (nat_lit 74) (ec20330_2932_1_973 p (ec20330_2932_1_355 p) (ec20330_2932_1_352 p) ec20330_2932_1_541 ec20330_2932_1_554 (ec20330_2932_1_969 p ec20330_2932_1_292 (ec20330_2932_1_355 p) (ec20330_2932_1_897 p) (ec20330_2932_1_1038 p)) (ec20330_2932_1_1039 p) (ec20330_2932_1_127 p)))

private theorem ec20330_2932_1_1155 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec20330_2932_1_133 (ec20330_2932_1_145 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_141 (ec20330_2932_1_512 p) (Nat.add ec20330_2932_1_424 ec20330_2932_1_432) ec20330_2932_1_133 (ec20330_2932_1_145 p) ec20330_2932_1_195 (Nat.mul (nat_lit 256) ec20330_2932_1_235) (ec20330_2932_1_599 p ec20330_2932_1_72 ec20330_2932_1_171 (nat_lit 3519) (ec20330_2932_1_591 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec20330_2932_1_887 p))) (ec20330_2932_1_602 p (ec20330_2932_1_97 p) ec20330_2932_1_235 (nat_lit 256) (ec20330_2932_1_588 p ec20330_2932_1_3 (ec20330_2932_1_97 p) ec20330_2932_1_233 (ec20330_2932_1_834 p))) (nat_lit 0) ((by decide +kernel)) (ec20330_2932_1_1153 p)

private theorem ec20330_2932_1_1156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 24)) ec20330_2932_1_829) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_829 Bool.false (nat_lit 24) (ec20330_2932_1_1152 p)

private theorem ec20330_2932_1_1157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) ec20330_2932_1_345 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 ec20330_2932_1_81) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1001 p ec20330_2932_1_81 ec20330_2932_1_345 (ec20330_2932_1_828 p) (ec20330_2932_1_1150 p)

private theorem ec20330_2932_1_1158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_2932_1_345) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_499 ec20330_2932_1_81) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1000 p ec20330_2932_1_81 ec20330_2932_1_345 (ec20330_2932_1_828 p) (ec20330_2932_1_1150 p)

private theorem ec20330_2932_1_1159 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_81 (ec20330_2932_1_828 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_81 ec20330_2932_1_345 (ec20330_2932_1_828 p) (ec20330_2932_1_1150 p)

private theorem ec20330_2932_1_1160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_386 p) ec20330_2932_1_29) ec20330_2932_1_796 → @Eq Real (ec20330_2932_1_544 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_386 p) ec20330_2932_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_580 ec20330_2932_1_796) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1009 p (ec20330_2932_1_544 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_386 p) ec20330_2932_1_29) ec20330_2932_1_580 ec20330_2932_1_796 (ec20330_2932_1_1149 p)

private theorem ec20330_2932_1_1161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add ec20330_2932_1_809 ec20330_2932_1_852) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_914 p ec20330_2932_1_809 ec20330_2932_1_852 Bool.false Bool.false (ec20330_2932_1_908 p ec20330_2932_1_803 Bool.false (nat_lit 19199) (ec20330_2932_1_912 p ec20330_2932_1_206 ec20330_2932_1_32 ec20330_2932_1_723 ec20330_2932_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec20330_2932_1_902 p) ec20330_2932_1_63 ec20330_2932_1_31 ec20330_2932_1_502 ec20330_2932_1_504 (ec20330_2932_1_910 p ec20330_2932_1_33 ec20330_2932_1_487 (nat_lit 6) (ec20330_2932_1_905 p ec20330_2932_1_202 ec20330_2932_1_33 (ec20330_2932_1_800 p) (ec20330_2932_1_1029 p))) (ec20330_2932_1_905 p ec20330_2932_1_274 ec20330_2932_1_31 (ec20330_2932_1_822 p) (ec20330_2932_1_1028 p))) (ec20330_2932_1_903 p ec20330_2932_1_89 ec20330_2932_1_32 (ec20330_2932_1_624 p) (ec20330_2932_1_1035 p)) ec20330_2932_1_248)) (ec20330_2932_1_1068 p)

private theorem ec20330_2932_1_1162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_492 p) ec20330_2932_1_329) (Nat.add ec20330_2932_1_675 ec20330_2932_1_683) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1071 p (ec20330_2932_1_1001 p ec20330_2932_1_408 ec20330_2932_1_329 (ec20330_2932_1_984 p) (ec20330_2932_1_1059 p))

private theorem ec20330_2932_1_1163 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_688 p) (Nat.add ec20330_2932_1_231 ec20330_2932_1_261) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_2932_1_688 p) ec20330_2932_1_133 (ec20330_2932_1_145 p) ec20330_2932_1_231 ec20330_2932_1_261 (ec20330_2932_1_696 p ec20330_2932_1_72 ec20330_2932_1_153 (nat_lit 3519) (ec20330_2932_1_687 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 61424)) (ec20330_2932_1_924 p))) (ec20330_2932_1_699 p (ec20330_2932_1_97 p) ec20330_2932_1_192 (nat_lit 256) (ec20330_2932_1_689 p ec20330_2932_1_25 (ec20330_2932_1_97 p) ec20330_2932_1_213 (ec20330_2932_1_878 p))) (ec20330_2932_1_1155 p)

private theorem ec20330_2932_1_1164 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_688 p) (Nat.mul (Nat.succ (nat_lit 3)) ec20330_2932_1_407) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_697 p ec20330_2932_1_407 Bool.true (nat_lit 3) (ec20330_2932_1_1163 p)

private theorem ec20330_2932_1_1165 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_688 p) ec20330_2932_1_459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_688 p) (Nat.add ec20330_2932_1_436 ec20330_2932_1_459) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_688 p) ec20330_2932_1_436 ec20330_2932_1_459 Bool.true Bool.false (ec20330_2932_1_1164 p)

private theorem ec20330_2932_1_1166 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec20330_2932_1_345) (Nat.mul (nat_lit 406) ec20330_2932_1_573) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1020 p (nat_lit 406) (ec20330_2932_1_1157 p)

private theorem ec20330_2932_1_1167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec20330_2932_1_345) (Nat.mul (nat_lit 1) ec20330_2932_1_573) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1020 p (nat_lit 1) (ec20330_2932_1_1157 p)

private theorem ec20330_2932_1_1168 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec20330_2932_1_345)) (Nat.mul (nat_lit 100) ec20330_2932_1_571) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1003 p ec20330_2932_1_345 ec20330_2932_1_571 (nat_lit 100) (ec20330_2932_1_1158 p)

private theorem ec20330_2932_1_1169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_56 (ec20330_2932_1_737 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_56 (ec20330_2932_1_506 p) (ec20330_2932_1_737 p) (ec20330_2932_1_1159 p)

private theorem ec20330_2932_1_1170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (ec20330_2932_1_506 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 ec20330_2932_1_56) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1001 p ec20330_2932_1_56 (ec20330_2932_1_506 p) (ec20330_2932_1_737 p) (ec20330_2932_1_1159 p)

private theorem ec20330_2932_1_1171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_2932_1_506 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_499 ec20330_2932_1_56) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1000 p ec20330_2932_1_56 (ec20330_2932_1_506 p) (ec20330_2932_1_737 p) (ec20330_2932_1_1159 p)

private theorem ec20330_2932_1_1172 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) ec20330_2932_1_918 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add ec20330_2932_1_919 ec20330_2932_1_918) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_914 p ec20330_2932_1_919 ec20330_2932_1_918 Bool.false Bool.false (ec20330_2932_1_1161 p)

private theorem ec20330_2932_1_1173 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_2932_1_386 p) (ec20330_2932_1_380 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_598 ec20330_2932_1_712) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1147 p (ec20330_2932_1_1001 p ec20330_2932_1_484 (ec20330_2932_1_380 p) (ec20330_2932_1_995 p) (ec20330_2932_1_999 p))

private theorem ec20330_2932_1_1174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_598 ec20330_2932_1_712) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1173 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec20330_2932_1_355 p) (ec20330_2932_1_352 p) (ec20330_2932_1_127 p))

private theorem ec20330_2932_1_1175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_688 p) (Nat.add ec20330_2932_1_436 ec20330_2932_1_459) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1165 p (ec20330_2932_1_697 p ec20330_2932_1_423 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec20330_2932_1_688 p) (ec20330_2932_1_147 p) (ec20330_2932_1_384 p) ec20330_2932_1_288 ec20330_2932_1_257 (ec20330_2932_1_696 p (ec20330_2932_1_97 p) ec20330_2932_1_242 (nat_lit 4) (ec20330_2932_1_687 p ec20330_2932_1_25 (ec20330_2932_1_97 p) ec20330_2932_1_213 (ec20330_2932_1_878 p))) (ec20330_2932_1_689 p ec20330_2932_1_48 (ec20330_2932_1_384 p) (ec20330_2932_1_363 p) (ec20330_2932_1_695 p)) (ec20330_2932_1_312 p)))

private theorem ec20330_2932_1_1176 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add ec20330_2932_1_654 ec20330_2932_1_842) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_914 p ec20330_2932_1_654 ec20330_2932_1_842 Bool.true Bool.false (ec20330_2932_1_908 p ec20330_2932_1_630 Bool.true (nat_lit 3696) (ec20330_2932_1_909 p ec20330_2932_1_123 ec20330_2932_1_376 ec20330_2932_1_402 ec20330_2932_1_419 (ec20330_2932_1_910 p ec20330_2932_1_72 ec20330_2932_1_375 (nat_lit 69) (ec20330_2932_1_905 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3907172)) (ec20330_2932_1_1045 p))) (ec20330_2932_1_930 p (nat_lit 100) (ec20330_2932_1_1044 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec20330_2932_1_1085 p)

private theorem ec20330_2932_1_1177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) ec20330_2932_1_107 ec20330_2932_1_545 → @LT.lt Real Real.instLT ec20330_2932_1_376 ec20330_2932_1_107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_581 ec20330_2932_1_545) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1004 p ec20330_2932_1_376 ec20330_2932_1_107 ec20330_2932_1_581 ec20330_2932_1_545 (ec20330_2932_1_1168 p)

private theorem ec20330_2932_1_1178 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (ec20330_2932_1_686 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 ec20330_2932_1_1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1001 p ec20330_2932_1_1 (ec20330_2932_1_686 p) ec20330_2932_1_196 (ec20330_2932_1_1169 p)

private theorem ec20330_2932_1_1179 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p) ec20330_2932_1_1 ec20330_2932_1_196 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1002 p ec20330_2932_1_1 (ec20330_2932_1_686 p) ec20330_2932_1_196 (ec20330_2932_1_1169 p)

private theorem ec20330_2932_1_1180 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_2932_1_686 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_499 ec20330_2932_1_1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1000 p ec20330_2932_1_1 (ec20330_2932_1_686 p) ec20330_2932_1_196 (ec20330_2932_1_1169 p)

private theorem ec20330_2932_1_1181 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) ec20330_2932_1_370 ec20330_2932_1_586 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_506 p) ec20330_2932_1_370) (Nat.add ec20330_2932_1_555 ec20330_2932_1_586) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1008 p (ec20330_2932_1_506 p) ec20330_2932_1_370 ec20330_2932_1_555 ec20330_2932_1_586 (ec20330_2932_1_1170 p)

private theorem ec20330_2932_1_1182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (ec20330_2932_1_544 p) ec20330_2932_1_587 → @Eq Real (ec20330_2932_1_506 p) (ec20330_2932_1_544 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_561 ec20330_2932_1_587) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1009 p (ec20330_2932_1_506 p) (ec20330_2932_1_544 p) ec20330_2932_1_561 ec20330_2932_1_587 (ec20330_2932_1_1171 p)

private theorem ec20330_2932_1_1183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec20330_2932_1_133 (ec20330_2932_1_412 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p) (Nat.add ec20330_2932_1_436 ec20330_2932_1_459) ec20330_2932_1_133 (ec20330_2932_1_412 p) (Nat.mul (nat_lit 3519) ec20330_2932_1_160) (Nat.mul (nat_lit 64) ec20330_2932_1_255) (ec20330_2932_1_699 p ec20330_2932_1_72 ec20330_2932_1_160 (nat_lit 3519) (ec20330_2932_1_689 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 61424)) (ec20330_2932_1_924 p))) (ec20330_2932_1_696 p (ec20330_2932_1_384 p) ec20330_2932_1_255 (nat_lit 64) (ec20330_2932_1_687 p ec20330_2932_1_48 (ec20330_2932_1_384 p) (ec20330_2932_1_363 p) (ec20330_2932_1_695 p))) (nat_lit 3) ((by decide +kernel)) (ec20330_2932_1_1175 p)

private theorem ec20330_2932_1_1184 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec20330_2932_1_823) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_823 Bool.false (nat_lit 1638399) (ec20330_2932_1_1174 p)

private theorem ec20330_2932_1_1185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_2932_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_2932_1_499 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1000 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120892581961462917539994800)) (ec20330_2932_1_1179 p)

private theorem ec20330_2932_1_1186 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) ec20330_2932_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_2932_1_499 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1001 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120892581961462917539994800)) (ec20330_2932_1_1179 p)

private theorem ec20330_2932_1_1187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_506 p) ec20330_2932_1_370) ec20330_2932_1_775 → @LE.le Real Real.instLE (ec20330_2932_1_686 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_506 p) ec20330_2932_1_370) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_536 ec20330_2932_1_775) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1005 p (ec20330_2932_1_686 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_506 p) ec20330_2932_1_370) ec20330_2932_1_536 ec20330_2932_1_775 (ec20330_2932_1_1180 p)

private theorem ec20330_2932_1_1188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_739 p) (Nat.add ec20330_2932_1_199 ec20330_2932_1_304) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_745 p ec20330_2932_1_133 (ec20330_2932_1_412 p) ec20330_2932_1_199 ec20330_2932_1_304 (ec20330_2932_1_747 p ec20330_2932_1_72 ec20330_2932_1_149 (nat_lit 3519) (ec20330_2932_1_742 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 939262208)) (ec20330_2932_1_949 p))) (ec20330_2932_1_748 p (ec20330_2932_1_384 p) ec20330_2932_1_279 (nat_lit 64) (ec20330_2932_1_740 p ec20330_2932_1_51 (ec20330_2932_1_384 p) (ec20330_2932_1_529 p) (ec20330_2932_1_738 p))) (ec20330_2932_1_1183 p)

private theorem ec20330_2932_1_1189 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) ec20330_2932_1_802 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_826 ec20330_2932_1_802) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1010 p ec20330_2932_1_826 ec20330_2932_1_802 Bool.false Bool.false (ec20330_2932_1_1184 p)

private theorem ec20330_2932_1_1190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_739 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec20330_2932_1_425) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_749 p ec20330_2932_1_425 Bool.true (nat_lit 65535) (ec20330_2932_1_1188 p)

private theorem ec20330_2932_1_1191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec20330_2932_1_72)) (Nat.mul (nat_lit 18446744073709551616) ec20330_2932_1_514) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1003 p ec20330_2932_1_72 ec20330_2932_1_514 (nat_lit 18446744073709551616) (ec20330_2932_1_1185 p)

private theorem ec20330_2932_1_1192 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec20330_2932_1_72) (Nat.mul (nat_lit 70) ec20330_2932_1_510) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1016 p (nat_lit 70) (ec20330_2932_1_1186 p)

private theorem ec20330_2932_1_1193 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec20330_2932_1_72) (Nat.mul (nat_lit 3) ec20330_2932_1_510) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1016 p (nat_lit 3) (ec20330_2932_1_1186 p)

private theorem ec20330_2932_1_1194 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec20330_2932_1_72) (Nat.mul (nat_lit 1048576) ec20330_2932_1_510) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1016 p (nat_lit 1048576) (ec20330_2932_1_1186 p)

private theorem ec20330_2932_1_1195 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_739 p) ec20330_2932_1_569 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_739 p) (Nat.add ec20330_2932_1_456 ec20330_2932_1_569) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_739 p) ec20330_2932_1_456 ec20330_2932_1_569 Bool.true Bool.true (ec20330_2932_1_1190 p)

private theorem ec20330_2932_1_1196 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_787 p) (Nat.add ec20330_2932_1_254 ec20330_2932_1_330) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_791 p ec20330_2932_1_133 (ec20330_2932_1_412 p) ec20330_2932_1_254 ec20330_2932_1_330 (ec20330_2932_1_795 p ec20330_2932_1_72 ec20330_2932_1_220 (nat_lit 3519) (ec20330_2932_1_785 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 309720)) (ec20330_2932_1_986 p))) (ec20330_2932_1_797 p (ec20330_2932_1_384 p) ec20330_2932_1_319 (nat_lit 64) (ec20330_2932_1_786 p ec20330_2932_1_87 (ec20330_2932_1_384 p) ec20330_2932_1_627 (ec20330_2932_1_788 p))) (ec20330_2932_1_1183 p)

private theorem ec20330_2932_1_1197 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (Nat.add (Nat.add ec20330_2932_1_1012 ec20330_2932_1_1025) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec20330_2932_1_708) (ec20330_2932_1_509 ec20330_2932_1_307))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (Nat.add ec20330_2932_1_1012 ec20330_2932_1_1025) s → @LE.le Real Real.instLE (ec20330_2932_1_365 p) (ec20330_2932_1_383 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1145 p (ec20330_2932_1_1003 p (ec20330_2932_1_352 p) ec20330_2932_1_708 (nat_lit 4) (ec20330_2932_1_1000 p ec20330_2932_1_467 (ec20330_2932_1_352 p) (ec20330_2932_1_994 p) (ec20330_2932_1_1034 p)))

private theorem ec20330_2932_1_1198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (Nat.add (Nat.add ec20330_2932_1_1012 ec20330_2932_1_1025) (Nat.mul (Nat.succ (nat_lit 24)) (Nat.add (Nat.mul (nat_lit 4) ec20330_2932_1_708) (ec20330_2932_1_509 ec20330_2932_1_307))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (Nat.add ec20330_2932_1_1012 ec20330_2932_1_1025) s → @LE.le Real Real.instLE (ec20330_2932_1_365 p) (ec20330_2932_1_383 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1197 p (nat_lit 24)

private theorem ec20330_2932_1_1199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (Nat.add ec20330_2932_1_1012 ec20330_2932_1_1025) s → @LE.le Real Real.instLE (ec20330_2932_1_365 p) (ec20330_2932_1_383 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1198 p ((by decide +kernel))

private theorem ec20330_2932_1_1200 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)) (Nat.add ec20330_2932_1_1012 ec20330_2932_1_1025) Bool.true → @LE.le Real Real.instLE (ec20330_2932_1_365 p) (ec20330_2932_1_383 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1199 p Bool.true

private theorem ec20330_2932_1_1201 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_787 p) (Nat.mul (Nat.succ (nat_lit 9)) ec20330_2932_1_490) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_792 p ec20330_2932_1_490 Bool.true (nat_lit 9) (ec20330_2932_1_1196 p)

private theorem ec20330_2932_1_1202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_787 p) ec20330_2932_1_311 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_787 p) (Nat.add ec20330_2932_1_508 ec20330_2932_1_311) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_798 p ec20330_2932_1_508 ec20330_2932_1_311 Bool.true Bool.true (ec20330_2932_1_1201 p)

private theorem ec20330_2932_1_1203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_2932_1_72 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add (nat_lit 0) ec20330_2932_1_510) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1004 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_2932_1_72 (nat_lit 0) ec20330_2932_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec20330_2932_1_998 p)) (ec20330_2932_1_1186 p)

private theorem ec20330_2932_1_1204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add (nat_lit 0) ec20330_2932_1_510) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1203 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec20330_2932_1_1205 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_719 ec20330_2932_1_481) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1118 p (ec20330_2932_1_971 p ec20330_2932_1_438 Bool.true (nat_lit 30223145490365729339146164) (ec20330_2932_1_977 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_2932_1_72 (nat_lit 0) ec20330_2932_1_421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec20330_2932_1_968 p)) (ec20330_2932_1_1061 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec20330_2932_1_1206 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (ec20330_2932_1_354 p) ec20330_2932_1_656 → @LT.lt Real Real.instLT ec20330_2932_1_124 (ec20330_2932_1_354 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_532 ec20330_2932_1_656) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1004 p ec20330_2932_1_124 (ec20330_2932_1_354 p) ec20330_2932_1_532 ec20330_2932_1_656 (ec20330_2932_1_1191 p)

private theorem ec20330_2932_1_1207 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_787 p) (Nat.add ec20330_2932_1_508 ec20330_2932_1_311) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1202 p (ec20330_2932_1_792 p ec20330_2932_1_277 Bool.true (nat_lit 6517) (ec20330_2932_1_791 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_2932_1_72 (nat_lit 0) ec20330_2932_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec20330_2932_1_787 p)) (ec20330_2932_1_990 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec20330_2932_1_1208 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 30223145490365729338474164)) ec20330_2932_1_534) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_534 Bool.true (nat_lit 30223145490365729338474164) (ec20330_2932_1_1204 p)

private theorem ec20330_2932_1_1209 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) ec20330_2932_1_917 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_806 ec20330_2932_1_917) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_972 p ec20330_2932_1_806 ec20330_2932_1_917 Bool.true Bool.false (ec20330_2932_1_1205 p)

private theorem ec20330_2932_1_1210 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_739 p) (Nat.add ec20330_2932_1_456 ec20330_2932_1_569) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1195 p (ec20330_2932_1_749 p ec20330_2932_1_538 Bool.true (nat_lit 63) (ec20330_2932_1_745 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec20330_2932_1_384 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_354 p) ec20330_2932_1_115) ec20330_2932_1_297 ec20330_2932_1_360 (ec20330_2932_1_747 p (ec20330_2932_1_384 p) ec20330_2932_1_260 (nat_lit 65536) (ec20330_2932_1_742 p ec20330_2932_1_51 (ec20330_2932_1_384 p) (ec20330_2932_1_529 p) (ec20330_2932_1_738 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec20330_2932_1_739 p) (ec20330_2932_1_354 p) ec20330_2932_1_115 ec20330_2932_1_234 ec20330_2932_1_228 (ec20330_2932_1_740 p ec20330_2932_1_6 (ec20330_2932_1_354 p) ec20330_2932_1_217 (ec20330_2932_1_895 p)) (ec20330_2932_1_783 p (nat_lit 1048576) (ec20330_2932_1_962 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec20330_2932_1_354 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec20330_2932_1_37 p) ec20330_2932_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1)))

private theorem ec20330_2932_1_1211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_2932_1_393 p) (ec20330_2932_1_354 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_657 ec20330_2932_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1086 p (ec20330_2932_1_1091 p)

private theorem ec20330_2932_1_1212 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_657 ec20330_2932_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1211 p (ec20330_2932_1_378 p)

private theorem ec20330_2932_1_1213 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec20330_2932_1_117 (ec20330_2932_1_354 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p) (Nat.add ec20330_2932_1_456 ec20330_2932_1_569) ec20330_2932_1_117 (ec20330_2932_1_354 p) (Nat.mul (nat_lit 2554880) ec20330_2932_1_176) (ec20330_2932_1_120 ec20330_2932_1_6) (ec20330_2932_1_783 p (nat_lit 2554880) (ec20330_2932_1_962 p)) (ec20330_2932_1_742 p ec20330_2932_1_6 (ec20330_2932_1_354 p) ec20330_2932_1_217 (ec20330_2932_1_895 p)) (nat_lit 63) ((by decide +kernel)) (ec20330_2932_1_1210 p)

private theorem ec20330_2932_1_1214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec20330_2932_1_354 p) (ec20330_2932_1_393 p) → @LT.lt Real Real.instLT ec20330_2932_1_117 (ec20330_2932_1_393 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec20330_2932_1_117 (ec20330_2932_1_354 p) (ec20330_2932_1_393 p) (ec20330_2932_1_1213 p)

private theorem ec20330_2932_1_1215 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec20330_2932_1_117 (ec20330_2932_1_393 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1214 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec20330_2932_1_393 p) (ec20330_2932_1_354 p) (ec20330_2932_1_378 p))

private theorem ec20330_2932_1_1216 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec20330_2932_1_819) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_819 Bool.false (nat_lit 1638399) (ec20330_2932_1_1212 p)

private theorem ec20330_2932_1_1217 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_751 p) (Nat.add ec20330_2932_1_240 ec20330_2932_1_212) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_757 p ec20330_2932_1_117 (ec20330_2932_1_393 p) ec20330_2932_1_240 ec20330_2932_1_212 (ec20330_2932_1_758 p ec20330_2932_1_72 ec20330_2932_1_174 (nat_lit 2554880) (ec20330_2932_1_750 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 669746724868)) (ec20330_2932_1_950 p))) (ec20330_2932_1_754 p ec20330_2932_1_8 (ec20330_2932_1_393 p) ec20330_2932_1_227 (ec20330_2932_1_898 p)) (ec20330_2932_1_1215 p)

private theorem ec20330_2932_1_1218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_751 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec20330_2932_1_359) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_2932_1_751 p) ec20330_2932_1_359 Bool.true (nat_lit 65535) (ec20330_2932_1_1217 p)

private theorem ec20330_2932_1_1219 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_751 p) ec20330_2932_1_539 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_751 p) (Nat.add ec20330_2932_1_414 ec20330_2932_1_539) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_751 p) ec20330_2932_1_414 ec20330_2932_1_539 Bool.true Bool.true (ec20330_2932_1_1218 p)

private theorem ec20330_2932_1_1220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.add ec20330_2932_1_772 ec20330_2932_1_832) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1105 p (ec20330_2932_1_1093 p)

private theorem ec20330_2932_1_1221 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_820 ec20330_2932_1_729) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1127 p (ec20330_2932_1_1082 p)

private theorem ec20330_2932_1_1222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_352 p) ec20330_2932_1_115) (Nat.add ec20330_2932_1_706 ec20330_2932_1_533) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1008 p (ec20330_2932_1_352 p) ec20330_2932_1_115 ec20330_2932_1_706 ec20330_2932_1_533 (ec20330_2932_1_1049 p) (ec20330_2932_1_1194 p)

private theorem ec20330_2932_1_1223 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_787 p) (Nat.add ec20330_2932_1_632 ec20330_2932_1_634) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_798 p ec20330_2932_1_632 ec20330_2932_1_634 Bool.true Bool.true (ec20330_2932_1_798 p ec20330_2932_1_327 ec20330_2932_1_494 Bool.false Bool.true (ec20330_2932_1_792 p ec20330_2932_1_299 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_2932_1_787 p) ec20330_2932_1_114 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_2932_1_263 (nat_lit 0) (ec20330_2932_1_785 p ec20330_2932_1_9 ec20330_2932_1_114 ec20330_2932_1_243 (ec20330_2932_1_960 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec20330_2932_1_787 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec20330_2932_1_114 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec20330_2932_1_792 p ec20330_2932_1_463 Bool.true (nat_lit 4095) (ec20330_2932_1_791 p ec20330_2932_1_367 ec20330_2932_1_135 ec20330_2932_1_323 ec20330_2932_1_280 (ec20330_2932_1_795 p ec20330_2932_1_345 ec20330_2932_1_303 (nat_lit 10) (ec20330_2932_1_785 p ec20330_2932_1_41 ec20330_2932_1_345 ec20330_2932_1_387 (ec20330_2932_1_927 p))) (ec20330_2932_1_797 p ec20330_2932_1_72 ec20330_2932_1_216 (nat_lit 7) (ec20330_2932_1_990 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec20330_2932_1_57 ec20330_2932_1_511 (Nat.add ec20330_2932_1_236 ec20330_2932_1_158) ec20330_2932_1_367 ec20330_2932_1_135 (Nat.mul (nat_lit 10) ec20330_2932_1_177) (Nat.mul (nat_lit 7) ec20330_2932_1_88) (ec20330_2932_1_584 ec20330_2932_1_345 ec20330_2932_1_177 (nat_lit 10) (ec20330_2932_1_577 ec20330_2932_1_26 ec20330_2932_1_345 ec20330_2932_1_214 ec20330_2932_1_578)) (ec20330_2932_1_579 ec20330_2932_1_72 ec20330_2932_1_88 (nat_lit 7) (ec20330_2932_1_574 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec20330_2932_1_830)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec20330_2932_1_576 ec20330_2932_1_376 ec20330_2932_1_107 ec20330_2932_1_236 ec20330_2932_1_158 (ec20330_2932_1_579 ec20330_2932_1_345 ec20330_2932_1_157 (nat_lit 100) (ec20330_2932_1_574 ec20330_2932_1_26 ec20330_2932_1_345 ec20330_2932_1_214 ec20330_2932_1_578)) (ec20330_2932_1_584 ec20330_2932_1_72 ec20330_2932_1_96 (nat_lit 70) (ec20330_2932_1_577 (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec20330_2932_1_830)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec20330_2932_1_1207 p)

private theorem ec20330_2932_1_1224 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) ec20330_2932_1_953 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.add ec20330_2932_1_892 ec20330_2932_1_953) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_944 p ec20330_2932_1_892 ec20330_2932_1_953 Bool.true Bool.true (ec20330_2932_1_1220 p)

private theorem ec20330_2932_1_1225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_751 p) (Nat.add ec20330_2932_1_414 ec20330_2932_1_539) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1219 p (ec20330_2932_1_757 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec20330_2932_1_393 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_365 p) ec20330_2932_1_115) ec20330_2932_1_265 ec20330_2932_1_396 (ec20330_2932_1_758 p (ec20330_2932_1_393 p) ec20330_2932_1_215 (nat_lit 65536) (ec20330_2932_1_750 p ec20330_2932_1_8 (ec20330_2932_1_393 p) ec20330_2932_1_227 (ec20330_2932_1_898 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec20330_2932_1_751 p) (ec20330_2932_1_365 p) ec20330_2932_1_115 ec20330_2932_1_253 ec20330_2932_1_239 (ec20330_2932_1_754 p ec20330_2932_1_45 (ec20330_2932_1_365 p) (ec20330_2932_1_564 p) (ec20330_2932_1_755 p)) (ec20330_2932_1_789 p (nat_lit 1048576) (ec20330_2932_1_963 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec20330_2932_1_365 p)).2.1 (ec20330_2932_1_609 p)))

private theorem ec20330_2932_1_1226 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_841 ec20330_2932_1_845) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1140 p (ec20330_2932_1_1081 p)

private theorem ec20330_2932_1_1227 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec20330_2932_1_128 (ec20330_2932_1_365 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p) (Nat.add ec20330_2932_1_414 ec20330_2932_1_539) ec20330_2932_1_128 (ec20330_2932_1_365 p) (Nat.mul (nat_lit 167435567104) ec20330_2932_1_169) (ec20330_2932_1_106 ec20330_2932_1_45) (ec20330_2932_1_789 p (nat_lit 167435567104) (ec20330_2932_1_963 p)) (ec20330_2932_1_750 p ec20330_2932_1_45 (ec20330_2932_1_365 p) (ec20330_2932_1_564 p) (ec20330_2932_1_755 p)) (nat_lit 0) ((by decide +kernel)) (ec20330_2932_1_1225 p)

private theorem ec20330_2932_1_1228 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec20330_2932_1_365 p) (ec20330_2932_1_680 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_625 ec20330_2932_1_635) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1129 p (ec20330_2932_1_1097 p)

private theorem ec20330_2932_1_1229 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec20330_2932_1_365 p) (ec20330_2932_1_680 p) → @LT.lt Real Real.instLT ec20330_2932_1_128 (ec20330_2932_1_680 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec20330_2932_1_128 (ec20330_2932_1_365 p) (ec20330_2932_1_680 p) (ec20330_2932_1_1227 p)

private theorem ec20330_2932_1_1230 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec20330_2932_1_480 (ec20330_2932_1_384 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p) (Nat.add ec20330_2932_1_632 ec20330_2932_1_634) ec20330_2932_1_480 (ec20330_2932_1_384 p) (Nat.add ec20330_2932_1_256 ec20330_2932_1_313) (ec20330_2932_1_184 ec20330_2932_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec20330_2932_1_787 p) ec20330_2932_1_114 ec20330_2932_1_369 ec20330_2932_1_256 ec20330_2932_1_313 (ec20330_2932_1_786 p ec20330_2932_1_9 ec20330_2932_1_114 ec20330_2932_1_243 (ec20330_2932_1_960 p)) (ec20330_2932_1_797 p ec20330_2932_1_345 ec20330_2932_1_293 (nat_lit 64) (ec20330_2932_1_786 p ec20330_2932_1_41 ec20330_2932_1_345 ec20330_2932_1_387 (ec20330_2932_1_927 p)))) (ec20330_2932_1_785 p ec20330_2932_1_87 (ec20330_2932_1_384 p) ec20330_2932_1_627 (ec20330_2932_1_788 p)) (nat_lit 639) ((by decide +kernel)) (ec20330_2932_1_1223 p)

private theorem ec20330_2932_1_1231 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) ec20330_2932_1_894 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_926 ec20330_2932_1_894) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1010 p ec20330_2932_1_926 ec20330_2932_1_894 Bool.false Bool.false (ec20330_2932_1_1226 p)

private theorem ec20330_2932_1_1232 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec20330_2932_1_354 p) ec20330_2932_1_124 → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec20330_2932_1_354 p) ec20330_2932_1_124) (ec20330_2932_1_384 p) ec20330_2932_1_480 (ec20330_2932_1_46 (nat_lit 64) (ec20330_2932_1_354 p) ec20330_2932_1_72 (ec20330_2932_1_1021 p)) (ec20330_2932_1_1230 p)

private theorem ec20330_2932_1_1233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec20330_2932_1_124 (ec20330_2932_1_354 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec20330_2932_1_354 p) ec20330_2932_1_124 (ec20330_2932_1_1232 p)

private theorem ec20330_2932_1_1234 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add ec20330_2932_1_805 ec20330_2932_1_886) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1073 p (ec20330_2932_1_1176 p)

private theorem ec20330_2932_1_1235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec20330_2932_1_329 ec20330_2932_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_681 ec20330_2932_1_540) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1009 p ec20330_2932_1_329 ec20330_2932_1_116 ec20330_2932_1_681 ec20330_2932_1_540 (ec20330_2932_1_1000 p ec20330_2932_1_408 ec20330_2932_1_329 (ec20330_2932_1_984 p) (ec20330_2932_1_1059 p)) (ec20330_2932_1_1193 p)

private theorem ec20330_2932_1_1236 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_681 ec20330_2932_1_540) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1235 p ec20330_2932_1_465

private theorem ec20330_2932_1_1237 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec20330_2932_1_413 p) (ec20330_2932_1_476 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_724 ec20330_2932_1_812) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1004 p (ec20330_2932_1_413 p) (ec20330_2932_1_476 p) ec20330_2932_1_724 ec20330_2932_1_812 (ec20330_2932_1_1003 p (ec20330_2932_1_380 p) ec20330_2932_1_714 (nat_lit 65536) (ec20330_2932_1_1000 p ec20330_2932_1_484 (ec20330_2932_1_380 p) (ec20330_2932_1_995 p) (ec20330_2932_1_999 p))) (ec20330_2932_1_1222 p)

private theorem ec20330_2932_1_1238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_724 ec20330_2932_1_812) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1237 p (ec20330_2932_1_530 p)

private theorem ec20330_2932_1_1239 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) ec20330_2932_1_981 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_902 p) (Nat.add ec20330_2932_1_931 ec20330_2932_1_981) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_914 p ec20330_2932_1_931 ec20330_2932_1_981 Bool.true Bool.false (ec20330_2932_1_1234 p)

private theorem ec20330_2932_1_1240 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 24)) ec20330_2932_1_804) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_804 Bool.false (nat_lit 24) (ec20330_2932_1_1236 p)

private theorem ec20330_2932_1_1241 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 24)) ec20330_2932_1_880) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_880 Bool.true (nat_lit 24) (ec20330_2932_1_1238 p)

private theorem ec20330_2932_1_1242 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_705 ec20330_2932_1_872) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1123 p (ec20330_2932_1_1154 p)

private theorem ec20330_2932_1_1243 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_386 p) ec20330_2932_1_29) (Nat.add ec20330_2932_1_603 ec20330_2932_1_615) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1146 p (ec20330_2932_1_1131 p)

private theorem ec20330_2932_1_1244 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_2932_1_680 p) (ec20330_2932_1_638 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_633 ec20330_2932_1_827) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1114 p (ec20330_2932_1_1162 p)

private theorem ec20330_2932_1_1245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_633 ec20330_2932_1_827) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1244 p (ec20330_2932_1_639 p)

private theorem ec20330_2932_1_1246 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) ec20330_2932_1_932 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_901 ec20330_2932_1_932) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_972 p ec20330_2932_1_901 ec20330_2932_1_932 Bool.false Bool.true (ec20330_2932_1_1242 p)

private theorem ec20330_2932_1_1247 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec20330_2932_1_393 p) (ec20330_2932_1_686 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_640 ec20330_2932_1_543) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1094 p (ec20330_2932_1_1178 p)

private theorem ec20330_2932_1_1248 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec20330_2932_1_124 (ec20330_2932_1_354 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_532 ec20330_2932_1_656) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1206 p (ec20330_2932_1_1078 p)

private theorem ec20330_2932_1_1249 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 24)) ec20330_2932_1_876) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_876 Bool.false (nat_lit 24) (ec20330_2932_1_1245 p)

private theorem ec20330_2932_1_1250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) ec20330_2932_1_833 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_879 ec20330_2932_1_833) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1010 p ec20330_2932_1_879 ec20330_2932_1_833 Bool.false Bool.false (ec20330_2932_1_1249 p)

private theorem ec20330_2932_1_1251 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec20330_2932_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec20330_2932_1_345) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_626 ec20330_2932_1_583) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1144 p (ec20330_2932_1_1166 p)

private theorem ec20330_2932_1_1252 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_626 ec20330_2932_1_583) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1251 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec20330_2932_1_1253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec20330_2932_1_793) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_793 Bool.false (nat_lit 6399) (ec20330_2932_1_1252 p)

private theorem ec20330_2932_1_1254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_2932_1_506 p) (ec20330_2932_1_544 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_561 ec20330_2932_1_587) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1182 p (ec20330_2932_1_1151 p)

private theorem ec20330_2932_1_1255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_561 ec20330_2932_1_587) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1254 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec20330_2932_1_492 p) (ec20330_2932_1_518 p) (ec20330_2932_1_390 p))

private theorem ec20330_2932_1_1256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.add ec20330_2932_1_389 ec20330_2932_1_426) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_939 p ec20330_2932_1_124 (ec20330_2932_1_354 p) ec20330_2932_1_389 ec20330_2932_1_426 (ec20330_2932_1_943 p ec20330_2932_1_72 ec20330_2932_1_366 (nat_lit 18446744073709551616) (ec20330_2932_1_935 p ec20330_2932_1_16 ec20330_2932_1_72 (ec20330_2932_1_457 p) (ec20330_2932_1_1048 p))) (ec20330_2932_1_1043 p) (ec20330_2932_1_1233 p)

private theorem ec20330_2932_1_1257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.mul (Nat.succ (nat_lit 24)) ec20330_2932_1_631) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_940 p ec20330_2932_1_631 Bool.true (nat_lit 24) (ec20330_2932_1_1256 p)

private theorem ec20330_2932_1_1258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) ec20330_2932_1_782 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_936 p) (Nat.add ec20330_2932_1_649 ec20330_2932_1_782) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_944 p ec20330_2932_1_649 ec20330_2932_1_782 Bool.true Bool.false (ec20330_2932_1_1257 p)

private theorem ec20330_2932_1_1259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec20330_2932_1_776) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_776 Bool.false (nat_lit 1638399) (ec20330_2932_1_1255 p)

private theorem ec20330_2932_1_1260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_2932_1_998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_506 p) ec20330_2932_1_370) (Nat.add ec20330_2932_1_555 ec20330_2932_1_586) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1181 p (ec20330_2932_1_1167 p)

private theorem ec20330_2932_1_1261 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) ec20330_2932_1_808 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_780 ec20330_2932_1_808) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1010 p ec20330_2932_1_780 ec20330_2932_1_808 Bool.false Bool.false (ec20330_2932_1_1259 p)

private theorem ec20330_2932_1_1262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec20330_2932_1_376 ec20330_2932_1_107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_581 ec20330_2932_1_545) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1177 p (ec20330_2932_1_1192 p)

private theorem ec20330_2932_1_1263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_581 ec20330_2932_1_545) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1262 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec20330_2932_1_1264 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_674 ec20330_2932_1_883) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1135 p (ec20330_2932_1_1221 p)

private theorem ec20330_2932_1_1265 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 42367)) ec20330_2932_1_764) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_764 Bool.true (nat_lit 42367) (ec20330_2932_1_1263 p)

private theorem ec20330_2932_1_1266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) ec20330_2932_1_821 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_777 ec20330_2932_1_821) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1010 p ec20330_2932_1_777 ec20330_2932_1_821 Bool.true Bool.false (ec20330_2932_1_1265 p)

private theorem ec20330_2932_1_1267 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_450 ec20330_2932_1_443) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1119 p (ec20330_2932_1_1233 p)

private theorem ec20330_2932_1_1268 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec20330_2932_1_679) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_971 p ec20330_2932_1_679 Bool.true (nat_lit 1638399) (ec20330_2932_1_1267 p)

private theorem ec20330_2932_1_1269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) ec20330_2932_1_815 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_685 ec20330_2932_1_815) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_972 p ec20330_2932_1_685 ec20330_2932_1_815 Bool.true Bool.false (ec20330_2932_1_1268 p)

private theorem ec20330_2932_1_1270 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_2932_1_544 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_386 p) ec20330_2932_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_580 ec20330_2932_1_796) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1160 p (ec20330_2932_1_1243 p)

private theorem ec20330_2932_1_1271 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_580 ec20330_2932_1_796) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1270 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec20330_2932_1_518 p) (ec20330_2932_1_355 p) Bool.false (nat_lit 3) (nat_lit 1) (ec20330_2932_1_548 p) ((by decide +kernel))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_2932_1_352 p) (ec20330_2932_1_355 p) ((ec20330_2932_1_309 p).1 (ec20330_2932_1_1023 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec20330_2932_1_355 p) (ec20330_2932_1_352 p) (ec20330_2932_1_127 p))))

private theorem ec20330_2932_1_1272 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec20330_2932_1_854) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_854 Bool.false (nat_lit 1638399) (ec20330_2932_1_1271 p)

private theorem ec20330_2932_1_1273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_879 ec20330_2932_1_833) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1250 p (ec20330_2932_1_1156 p)

private theorem ec20330_2932_1_1274 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) ec20330_2932_1_900 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_856 ec20330_2932_1_900) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1010 p ec20330_2932_1_856 ec20330_2932_1_900 Bool.false Bool.true (ec20330_2932_1_1272 p)

private theorem ec20330_2932_1_1275 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) ec20330_2932_1_888 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_946 ec20330_2932_1_888) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1010 p ec20330_2932_1_946 ec20330_2932_1_888 Bool.false Bool.false (ec20330_2932_1_1273 p)

private theorem ec20330_2932_1_1276 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_826 ec20330_2932_1_802) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1189 p (ec20330_2932_1_1253 p)

private theorem ec20330_2932_1_1277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec20330_2932_1_686 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_506 p) ec20330_2932_1_370) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_536 ec20330_2932_1_775) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1187 p (ec20330_2932_1_1260 p)

private theorem ec20330_2932_1_1278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_532 ec20330_2932_1_656) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1248 p (ec20330_2932_1_1233 p)

private theorem ec20330_2932_1_1279 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec20330_2932_1_794) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1007 p ec20330_2932_1_794 Bool.true (nat_lit 1638399) (ec20330_2932_1_1278 p)

private theorem ec20330_2932_1_1280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) ec20330_2932_1_837 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_801 ec20330_2932_1_837) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1010 p ec20330_2932_1_801 ec20330_2932_1_837 Bool.true Bool.false (ec20330_2932_1_1279 p)

private theorem ec20330_2932_1_1281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_806 ec20330_2932_1_917) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1209 p (ec20330_2932_1_1264 p)

private theorem ec20330_2932_1_1282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) ec20330_2932_1_985 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_968 p) (Nat.add ec20330_2932_1_951 ec20330_2932_1_985) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_972 p ec20330_2932_1_951 ec20330_2932_1_985 Bool.true Bool.true (ec20330_2932_1_1281 p)

private theorem ec20330_2932_1_1283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_777 ec20330_2932_1_821) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1266 p (ec20330_2932_1_1216 p)

private theorem ec20330_2932_1_1284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_780 ec20330_2932_1_808) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1261 p (ec20330_2932_1_1240 p)

private theorem ec20330_2932_1_1285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_926 ec20330_2932_1_894) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1231 p (ec20330_2932_1_1276 p)

private theorem ec20330_2932_1_1286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) ec20330_2932_1_991 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_980 ec20330_2932_1_991) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1010 p ec20330_2932_1_980 ec20330_2932_1_991 Bool.false Bool.true (ec20330_2932_1_1285 p)

private theorem ec20330_2932_1_1287 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_2932_1_998 p) (Nat.add ec20330_2932_1_946 ec20330_2932_1_888) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_1275 p (ec20330_2932_1_1284 p)

private theorem ec20330_2932_1_1288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec20330_2932_1_680 p) (ec20330_2932_1_365 p)) → @LT.lt Real Real.instLT (ec20330_2932_1_365 p) (ec20330_2932_1_680 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec20330_2932_1_680 p) (ec20330_2932_1_365 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec20330_2932_1_680 p) (ec20330_2932_1_365 p) h

private theorem ec20330_2932_1_1289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec20330_2932_1_680 p) (ec20330_2932_1_365 p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_365 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_680 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec20330_2932_1_680 p) (ec20330_2932_1_365 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec20330_2932_1_365 p) (ec20330_2932_1_680 p) (ec20330_2932_1_1288 p h) (ec20330_2932_1_379 p)

private theorem ec20330_2932_1_1290 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec20330_2932_1_680 p) (ec20330_2932_1_365 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_2932_1_680 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec20330_2932_1_680 p) (ec20330_2932_1_365 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_2932_1_365 p) (ec20330_2932_1_680 p) (ec20330_2932_1_609 p) (ec20330_2932_1_1288 p h)

private theorem ec20330_2932_1_1291 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec20330_2932_1_680 p) (ec20330_2932_1_365 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec20330_2932_1_680 p) (ec20330_2932_1_365 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p) (Nat.add ec20330_2932_1_931 ec20330_2932_1_981) (ec20330_2932_1_1239 p (ec20330_2932_1_1172 p (ec20330_2932_1_914 p ec20330_2932_1_760 ec20330_2932_1_870 Bool.false Bool.false (ec20330_2932_1_908 p ec20330_2932_1_746 Bool.false (nat_lit 19199) (ec20330_2932_1_911 p ec20330_2932_1_186 (ec20330_2932_1_93 p) ec20330_2932_1_513 ec20330_2932_1_565 (ec20330_2932_1_905 p ec20330_2932_1_305 ec20330_2932_1_186 (ec20330_2932_1_843 p) (ec20330_2932_1_1024 p)) (ec20330_2932_1_903 p ec20330_2932_1_328 (ec20330_2932_1_93 p) (ec20330_2932_1_882 p) (ec20330_2932_1_907 p)) (ec20330_2932_1_1014 p))) (ec20330_2932_1_914 p ec20330_2932_1_728 ec20330_2932_1_779 Bool.false Bool.false (ec20330_2932_1_908 p ec20330_2932_1_716 Bool.false (nat_lit 19199) (ec20330_2932_1_911 p (ec20330_2932_1_93 p) (ec20330_2932_1_97 p) ec20330_2932_1_563 ec20330_2932_1_430 (ec20330_2932_1_905 p ec20330_2932_1_328 (ec20330_2932_1_93 p) (ec20330_2932_1_882 p) (ec20330_2932_1_907 p)) (ec20330_2932_1_1040 p) (ec20330_2932_1_1018 p))) (ec20330_2932_1_908 p ec20330_2932_1_774 Bool.false (nat_lit 6399) (ec20330_2932_1_1064 p (ec20330_2932_1_70 (ec20330_2932_1_354 p) (ec20330_2932_1_37 p) (ec20330_2932_1_1021 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p) (Nat.add ec20330_2932_1_892 ec20330_2932_1_953) (ec20330_2932_1_354 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec20330_2932_1_37 p)) ec20330_2932_1_426 (Nat.mul (nat_lit 4) ec20330_2932_1_477) (ec20330_2932_1_1043 p) (ec20330_2932_1_943 p (ec20330_2932_1_37 p) ec20330_2932_1_477 (nat_lit 4) (ec20330_2932_1_935 p ec20330_2932_1_210 (ec20330_2932_1_37 p) (ec20330_2932_1_873 p) (ec20330_2932_1_1030 p))) (nat_lit 24) ((by decide +kernel)) Bool.true (ec20330_2932_1_1224 p (ec20330_2932_1_944 p ec20330_2932_1_831 ec20330_2932_1_896 Bool.true Bool.true (ec20330_2932_1_944 p ec20330_2932_1_732 ec20330_2932_1_620 Bool.false Bool.true (ec20330_2932_1_940 p ec20330_2932_1_721 Bool.false (nat_lit 49) (ec20330_2932_1_942 p (ec20330_2932_1_380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec20330_2932_1_79 p)) ec20330_2932_1_485 ec20330_2932_1_515 (ec20330_2932_1_935 p ec20330_2932_1_267 (ec20330_2932_1_380 p) (ec20330_2932_1_885 p) (ec20330_2932_1_1027 p)) (ec20330_2932_1_941 p (ec20330_2932_1_79 p) ec20330_2932_1_496 (nat_lit 2) (ec20330_2932_1_938 p ec20330_2932_1_301 (ec20330_2932_1_79 p) (ec20330_2932_1_899 p) (ec20330_2932_1_1013 p))) (ec20330_2932_1_309 p).2.1)) (ec20330_2932_1_940 p ec20330_2932_1_604 Bool.true (nat_lit 49) (ec20330_2932_1_939 p (ec20330_2932_1_393 p) (ec20330_2932_1_686 p) ec20330_2932_1_350 ec20330_2932_1_394 (ec20330_2932_1_935 p (nat_lit 1) (ec20330_2932_1_393 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1844674407370955164000)) (ec20330_2932_1_1051 p)) (ec20330_2932_1_938 p ec20330_2932_1_54 (ec20330_2932_1_686 p) (ec20330_2932_1_559 p) (ec20330_2932_1_1042 p)) (ec20330_2932_1_1289 p h)))) (ec20330_2932_1_944 p ec20330_2932_1_733 ec20330_2932_1_858 Bool.false Bool.true (ec20330_2932_1_940 p ec20330_2932_1_730 Bool.false (nat_lit 99) (ec20330_2932_1_945 p (ec20330_2932_1_79 p) (ec20330_2932_1_126 p) ec20330_2932_1_497 ec20330_2932_1_526 (ec20330_2932_1_935 p ec20330_2932_1_301 (ec20330_2932_1_79 p) (ec20330_2932_1_899 p) (ec20330_2932_1_1013 p)) (ec20330_2932_1_938 p ec20330_2932_1_320 (ec20330_2932_1_126 p) (ec20330_2932_1_922 p) (ec20330_2932_1_934 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec20330_2932_1_40 p) (ec20330_2932_1_71 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds p).2.1 (ec20330_2932_1_1023 p)))) (ec20330_2932_1_1258 p (ec20330_2932_1_940 p ec20330_2932_1_781 Bool.false (nat_lit 49) (ec20330_2932_1_945 p (ec20330_2932_1_686 p) (ec20330_2932_1_608 p) ec20330_2932_1_400 ec20330_2932_1_703 (ec20330_2932_1_935 p ec20330_2932_1_54 (ec20330_2932_1_686 p) (ec20330_2932_1_559 p) (ec20330_2932_1_1042 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec20330_2932_1_936 p) (ec20330_2932_1_380 p) ec20330_2932_1_372 ec20330_2932_1_491 ec20330_2932_1_464 (ec20330_2932_1_938 p ec20330_2932_1_267 (ec20330_2932_1_380 p) (ec20330_2932_1_885 p) (ec20330_2932_1_1027 p)) (ec20330_2932_1_941 p ec20330_2932_1_345 ec20330_2932_1_453 (nat_lit 2) (ec20330_2932_1_938 p ec20330_2932_1_168 ec20330_2932_1_345 (ec20330_2932_1_851 p) (ec20330_2932_1_1033 p)))) (ec20330_2932_1_70 (ec20330_2932_1_680 p) (ec20330_2932_1_352 p) (ec20330_2932_1_1290 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p) (Nat.add ec20330_2932_1_951 ec20330_2932_1_985) (ec20330_2932_1_680 p) (ec20330_2932_1_383 p) (ec20330_2932_1_382 ec20330_2932_1_348) (Nat.mul (nat_lit 4) ec20330_2932_1_553) (ec20330_2932_1_970 p ec20330_2932_1_348 (ec20330_2932_1_680 p) (ec20330_2932_1_952 p) (ec20330_2932_1_966 p)) (ec20330_2932_1_975 p (ec20330_2932_1_352 p) ec20330_2932_1_553 (nat_lit 4) (ec20330_2932_1_969 p ec20330_2932_1_326 (ec20330_2932_1_352 p) (ec20330_2932_1_925 p) (ec20330_2932_1_1031 p))) (nat_lit 24) ((by decide +kernel)) Bool.true (ec20330_2932_1_1282 p (ec20330_2932_1_1246 p (ec20330_2932_1_1133 p (ec20330_2932_1_1269 p (ec20330_2932_1_971 p ec20330_2932_1_811 Bool.false (nat_lit 1638399) (ec20330_2932_1_1137 p (ec20330_2932_1_70 (ec20330_2932_1_365 p) (ec20330_2932_1_352 p) (ec20330_2932_1_379 p) (ec20330_2932_1_1200 p (ec20330_2932_1_1010 p ec20330_2932_1_1012 ec20330_2932_1_1025 Bool.true Bool.true (ec20330_2932_1_1010 p ec20330_2932_1_954 ec20330_2932_1_983 Bool.true Bool.false (ec20330_2932_1_1010 p ec20330_2932_1_859 ec20330_2932_1_890 Bool.true Bool.true (ec20330_2932_1_1010 p ec20330_2932_1_813 ec20330_2932_1_568 Bool.true Bool.true (ec20330_2932_1_1007 p ec20330_2932_1_810 Bool.true (nat_lit 24) (ec20330_2932_1_1228 p (ec20330_2932_1_1288 p h))) (ec20330_2932_1_1208 p)) (ec20330_2932_1_1283 p)) (ec20330_2932_1_1287 p)) (ec20330_2932_1_1286 p (ec20330_2932_1_1010 p ec20330_2932_1_928 ec20330_2932_1_958 Bool.true Bool.true (ec20330_2932_1_1010 p ec20330_2932_1_799 ec20330_2932_1_881 Bool.true Bool.true (ec20330_2932_1_1007 p ec20330_2932_1_784 Bool.true (nat_lit 1638399) (ec20330_2932_1_1247 p (ec20330_2932_1_1289 p h))) (ec20330_2932_1_1241 p)) (ec20330_2932_1_1274 p (ec20330_2932_1_1280 p (ec20330_2932_1_1007 p ec20330_2932_1_835 Bool.false (nat_lit 1638399) (ec20330_2932_1_1277 p (ec20330_2932_1_46 (nat_lit 1) (ec20330_2932_1_680 p) (ec20330_2932_1_492 p) (ec20330_2932_1_1290 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p) (Nat.add ec20330_2932_1_503 ec20330_2932_1_349) (ec20330_2932_1_680 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec20330_2932_1_492 p)) (ec20330_2932_1_113 ec20330_2932_1_39) (Nat.mul (nat_lit 2) ec20330_2932_1_164) (ec20330_2932_1_849 p ec20330_2932_1_39 (ec20330_2932_1_680 p) (ec20330_2932_1_694 p) (ec20330_2932_1_848 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_850 p) (ec20330_2932_1_492 p) ec20330_2932_1_164 (nat_lit 2) (ec20330_2932_1_847 p (nat_lit 1) (ec20330_2932_1_492 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec20330_2932_1_988 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_2932_1_850 p) ec20330_2932_1_503 ec20330_2932_1_349 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec20330_2932_1_850 p) (ec20330_2932_1_680 p) (ec20330_2932_1_638 p) ec20330_2932_1_266 ec20330_2932_1_347 (ec20330_2932_1_847 p ec20330_2932_1_39 (ec20330_2932_1_680 p) (ec20330_2932_1_694 p) (ec20330_2932_1_848 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec20330_2932_1_850 p) (ec20330_2932_1_492 p) ec20330_2932_1_329 ec20330_2932_1_173 ec20330_2932_1_188 (ec20330_2932_1_996 p) (ec20330_2932_1_849 p ec20330_2932_1_13 ec20330_2932_1_329 (ec20330_2932_1_535 p) (ec20330_2932_1_959 p))) (ec20330_2932_1_639 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_2932_1_850 p) ec20330_2932_1_329 (ec20330_2932_1_492 p) ec20330_2932_1_193 ec20330_2932_1_173 (ec20330_2932_1_847 p ec20330_2932_1_13 ec20330_2932_1_329 (ec20330_2932_1_535 p) (ec20330_2932_1_959 p)) (ec20330_2932_1_996 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p) (Nat.add ec20330_2932_1_397 ec20330_2932_1_528) ec20330_2932_1_329 (ec20330_2932_1_492 p) (ec20330_2932_1_136 ec20330_2932_1_35) (ec20330_2932_1_132 ec20330_2932_1_19) (ec20330_2932_1_765 p ec20330_2932_1_35 ec20330_2932_1_329 (ec20330_2932_1_623 p) (ec20330_2932_1_767 p)) (ec20330_2932_1_768 p ec20330_2932_1_19 (ec20330_2932_1_492 p) ec20330_2932_1_223 (ec20330_2932_1_916 p)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec20330_2932_1_773 p ec20330_2932_1_397 ec20330_2932_1_528 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_2932_1_769 p) ec20330_2932_1_329 ec20330_2932_1_116 ec20330_2932_1_272 ec20330_2932_1_198 (ec20330_2932_1_768 p ec20330_2932_1_35 ec20330_2932_1_329 (ec20330_2932_1_623 p) (ec20330_2932_1_767 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_2932_1_769 p) ec20330_2932_1_72 ec20330_2932_1_161 (nat_lit 3) (ec20330_2932_1_979 p)) ec20330_2932_1_676) (ec20330_2932_1_773 p ec20330_2932_1_374 ec20330_2932_1_289 Bool.true Bool.true (ec20330_2932_1_771 p ec20330_2932_1_104 (ec20330_2932_1_492 p) ec20330_2932_1_200 ec20330_2932_1_241 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_769 p) ec20330_2932_1_72 ec20330_2932_1_148 (nat_lit 167435567101) (ec20330_2932_1_768 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 669742268412)) (ec20330_2932_1_957 p))) (ec20330_2932_1_765 p ec20330_2932_1_19 (ec20330_2932_1_492 p) ec20330_2932_1_223 (ec20330_2932_1_916 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p) (Nat.add ec20330_2932_1_445 ec20330_2932_1_743) ec20330_2932_1_104 (ec20330_2932_1_492 p) (Nat.mul (nat_lit 167435567101) ec20330_2932_1_224) (ec20330_2932_1_183 ec20330_2932_1_18) (ec20330_2932_1_875 p (nat_lit 167435567101) (ec20330_2932_1_1022 p)) (ec20330_2932_1_865 p ec20330_2932_1_18 (ec20330_2932_1_492 p) ec20330_2932_1_194 (ec20330_2932_1_993 p)) (nat_lit 0) ((by decide +kernel)) (ec20330_2932_1_866 p ec20330_2932_1_445 ec20330_2932_1_743 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_2932_1_862 p) ec20330_2932_1_329 ec20330_2932_1_116 ec20330_2932_1_295 ec20330_2932_1_268 (ec20330_2932_1_865 p ec20330_2932_1_38 ec20330_2932_1_329 (ec20330_2932_1_622 p) (ec20330_2932_1_965 p)) (ec20330_2932_1_875 p (nat_lit 3) (ec20330_2932_1_1022 p)) ec20330_2932_1_676) (ec20330_2932_1_866 p ec20330_2932_1_469 ec20330_2932_1_605 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_2932_1_862 p) ec20330_2932_1_128 (ec20330_2932_1_680 p) ec20330_2932_1_264 ec20330_2932_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_2932_1_862 p) ec20330_2932_1_72 ec20330_2932_1_237 (nat_lit 167435567104) (ec20330_2932_1_865 p (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 669742268428)) (ec20330_2932_1_1017 p))) (ec20330_2932_1_864 p ec20330_2932_1_92 (ec20330_2932_1_680 p) (ec20330_2932_1_735 p) (ec20330_2932_1_863 p)) (ec20330_2932_1_1229 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec20330_2932_1_365 p) (ec20330_2932_1_680 p) (ec20330_2932_1_1288 p h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec20330_2932_1_862 p) (ec20330_2932_1_680 p) (ec20330_2932_1_638 p) ec20330_2932_1_318 ec20330_2932_1_451 (ec20330_2932_1_865 p ec20330_2932_1_92 (ec20330_2932_1_680 p) (ec20330_2932_1_735 p) (ec20330_2932_1_863 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec20330_2932_1_862 p) (ec20330_2932_1_492 p) ec20330_2932_1_329 ec20330_2932_1_269 ec20330_2932_1_291 (ec20330_2932_1_864 p ec20330_2932_1_18 (ec20330_2932_1_492 p) ec20330_2932_1_194 (ec20330_2932_1_993 p)) (ec20330_2932_1_864 p ec20330_2932_1_38 ec20330_2932_1_329 (ec20330_2932_1_622 p) (ec20330_2932_1_965 p))) (ec20330_2932_1_639 p)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_2932_1_769 p) ec20330_2932_1_226 Bool.true (nat_lit 167435567097) (ec20330_2932_1_771 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_2932_1_72 (nat_lit 0) ec20330_2932_1_161 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec20330_2932_1_769 p)) (ec20330_2932_1_979 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))))))))))))))))))))))))))))))))) ((by decide +kernel))

private theorem ec20330_3365_1_35 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec20330_3365_1_26) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec20330_3365_1_26 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec20330_3365_1_26

private theorem ec20330_3365_1_40 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_31 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec20330_3365_1_31 p)

private theorem ec20330_3365_1_60 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec20330_3365_1_45 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec20330_3365_1_45 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec20330_3365_1_45

private theorem ec20330_3365_1_61 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec20330_3365_1_24 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_24 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_24 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec20330_3365_1_24 p))) (And (@LT.lt Real Real.instLT (ec20330_3365_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec20330_3365_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_24 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec20330_3365_1_24 p))) (@LE.le Real Real.instLE (ec20330_3365_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec20330_3365_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec20330_3365_1_24 p)

private theorem ec20330_3365_1_65 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec20330_3365_1_22 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec20330_3365_1_22) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec20330_3365_1_22 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

private theorem ec20330_3365_1_66 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec20330_3365_1_30)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec20330_3365_1_30) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec20330_3365_1_30

private theorem ec20330_3365_1_69 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec20330_3365_1_84 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec20330_3365_1_26) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec20330_3365_1_26 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec20330_3365_1_106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_31 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_3365_1_31 p) ec20330_3365_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_3365_1_31 p) ec20330_3365_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec20330_3365_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_31 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_31 p) → @LE.le Real Real.instLE (ec20330_3365_1_31 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec20330_3365_1_31 p) ec20330_3365_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec20330_3365_1_31 p) ec20330_3365_1_30 ((by decide +kernel))).2

private theorem ec20330_3365_1_107 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec20330_3365_1_101 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec20330_3365_1_101 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec20330_3365_1_101 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec20330_3365_1_110 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_108 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_108 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec20330_3365_1_108 p)

private theorem ec20330_3365_1_115 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec20330_3365_1_67 (ec20330_3365_1_24 p)) (ec20330_3365_1_24 p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec20330_3365_1_67 (ec20330_3365_1_24 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec20330_3365_1_135 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec20330_3365_1_64 (ec20330_3365_1_25 p)) (ec20330_3365_1_25 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec20330_3365_1_64 (ec20330_3365_1_25 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec20330_3365_1_22)

private theorem ec20330_3365_1_146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec20330_3365_1_117 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec20330_3365_1_117 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1

private theorem ec20330_3365_1_149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_31 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_121 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_31 p) → @LT.lt Real Real.instLT (ec20330_3365_1_121 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec20330_3365_1_31 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_121 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec20330_3365_1_31 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec20330_3365_1_121 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_31 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_121 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_31 p) → @LE.le Real Real.instLE (ec20330_3365_1_121 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec20330_3365_1_31 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_121 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec20330_3365_1_31 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec20330_3365_1_121 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_31 p) → @LE.le Real Real.instLE (ec20330_3365_1_31 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_121 p) → @LE.le Real Real.instLE (ec20330_3365_1_121 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_31 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_121 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_31 p) (ec20330_3365_1_121 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_31 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_121 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec20330_3365_1_31 p) (ec20330_3365_1_121 p)

private theorem ec20330_3365_1_155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec20330_3365_1_32 ec20330_3365_1_138 ec20330_3365_1_32 ec20330_3365_1_138 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec20330_3365_1_32 ec20330_3365_1_138

private theorem ec20330_3365_1_156 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec20330_3365_1_32 ec20330_3365_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec20330_3365_1_32 ec20330_3365_1_138) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec20330_3365_1_32 ec20330_3365_1_138

private theorem ec20330_3365_1_161 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec20330_3365_1_32 ec20330_3365_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec20330_3365_1_32 ec20330_3365_1_138) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec20330_3365_1_32 ec20330_3365_1_138

private theorem ec20330_3365_1_174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p) ec20330_3365_1_23 (ec20330_3365_1_166 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p)

private theorem ec20330_3365_1_175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p)

private theorem ec20330_3365_1_177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec20330_3365_1_27 (ec20330_3365_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec20330_3365_1_27 (ec20330_3365_1_168 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_27 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec20330_3365_1_27 (ec20330_3365_1_168 p)

private theorem ec20330_3365_1_178 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p)

private theorem ec20330_3365_1_180 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec20330_3365_1_27 (ec20330_3365_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec20330_3365_1_27 (ec20330_3365_1_168 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_27 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec20330_3365_1_27 (ec20330_3365_1_168 p)

private theorem ec20330_3365_1_181 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec20330_3365_1_27 (ec20330_3365_1_168 p) ec20330_3365_1_27 (ec20330_3365_1_168 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec20330_3365_1_27 (ec20330_3365_1_168 p)

private theorem ec20330_3365_1_183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_176 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec20330_3365_1_176 p)

private theorem ec20330_3365_1_184 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec20330_3365_1_176 p)

private theorem ec20330_3365_1_190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_120 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_147 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_120 p) → @LT.lt Real Real.instLT (ec20330_3365_1_147 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec20330_3365_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_147 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec20330_3365_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec20330_3365_1_147 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_120 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_147 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_120 p) → @LE.le Real Real.instLE (ec20330_3365_1_147 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec20330_3365_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_147 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec20330_3365_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec20330_3365_1_147 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_120 p) → @LE.le Real Real.instLE (ec20330_3365_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_147 p) → @LE.le Real Real.instLE (ec20330_3365_1_147 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_120 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_147 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_120 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_147 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)

private theorem ec20330_3365_1_193 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_120 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_147 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_120 p) → @LE.le Real Real.instLE (ec20330_3365_1_147 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec20330_3365_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_147 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec20330_3365_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec20330_3365_1_147 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_120 p) → @LE.le Real Real.instLE (ec20330_3365_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_147 p) → @LE.le Real Real.instLE (ec20330_3365_1_147 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_120 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_147 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_120 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_147 p)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec20330_3365_1_190 p).2.2.2.2

private theorem ec20330_3365_1_196 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec20330_3365_1_124 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec20330_3365_1_62 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec20330_3365_1_124 p) (ec20330_3365_1_62 p) Bool.false (nat_lit 1) (nat_lit 0) (ec20330_3365_1_60 (ec20330_3365_1_62 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec20330_3365_1_199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_176 p) ec20330_3365_1_93 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_176 p) (Nat.mul (Nat.succ n) ec20330_3365_1_93) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_3365_1_176 p) ec20330_3365_1_93

private theorem ec20330_3365_1_202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec20330_3365_1_198 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_198 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_198 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec20330_3365_1_198 p))) (And (@LT.lt Real Real.instLT (ec20330_3365_1_198 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec20330_3365_1_198 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_198 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec20330_3365_1_198 p))) (@LE.le Real Real.instLE (ec20330_3365_1_198 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec20330_3365_1_198 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec20330_3365_1_198 p)

private theorem ec20330_3365_1_204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_198 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec20330_3365_1_198 p))) (And (@LT.lt Real Real.instLT (ec20330_3365_1_198 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec20330_3365_1_198 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec20330_3365_1_198 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec20330_3365_1_198 p))) (@LE.le Real Real.instLE (ec20330_3365_1_198 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec20330_3365_1_198 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec20330_3365_1_202 p).2

private theorem ec20330_3365_1_227 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_176 p) ec20330_3365_1_103 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_176 p) ec20330_3365_1_112 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_176 p) (Nat.add ec20330_3365_1_103 ec20330_3365_1_112) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_3365_1_176 p) ec20330_3365_1_103 ec20330_3365_1_112

private theorem ec20330_3365_1_237 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec20330_3365_1_32 ec20330_3365_1_138 ec20330_3365_1_4 ec20330_3365_1_87 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec20330_3365_1_32 ec20330_3365_1_138 ec20330_3365_1_4 ec20330_3365_1_68 ec20330_3365_1_87 ec20330_3365_1_155

private theorem ec20330_3365_1_256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_213 p) ec20330_3365_1_92) (ec20330_3365_1_213 p) Bool.false (nat_lit 1) (nat_lit 100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec20330_3365_1_213 p) ec20330_3365_1_92 Bool.false (nat_lit 1) (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec20330_3365_1_63 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec20330_3365_1_281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p)) (ec20330_3365_1_24 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_23 ec20330_3365_1_6) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_175 p ec20330_3365_1_6 (ec20330_3365_1_24 p) (ec20330_3365_1_145 p) (ec20330_3365_1_174 p)

private theorem ec20330_3365_1_282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p) ec20330_3365_1_6 (ec20330_3365_1_145 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p) ec20330_3365_1_6 (ec20330_3365_1_24 p) (ec20330_3365_1_145 p) (ec20330_3365_1_174 p)

private theorem ec20330_3365_1_283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec20330_3365_1_27 (ec20330_3365_1_168 p) ec20330_3365_1_1 (ec20330_3365_1_144 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec20330_3365_1_27 (ec20330_3365_1_168 p) ec20330_3365_1_1 (ec20330_3365_1_25 p) (ec20330_3365_1_144 p) (ec20330_3365_1_181 p)

private theorem ec20330_3365_1_319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p) ec20330_3365_1_28 (ec20330_3365_1_315 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p)

private theorem ec20330_3365_1_320 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_28 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p)

private theorem ec20330_3365_1_321 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_28 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p)

private theorem ec20330_3365_1_323 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_322 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec20330_3365_1_322 p)

private theorem ec20330_3365_1_325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec20330_3365_1_322 p)

private theorem ec20330_3365_1_328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_120 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_23 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_178 p (nat_lit 1) (ec20330_3365_1_120 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec20330_3365_1_282 p)

private theorem ec20330_3365_1_338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec20330_3365_1_215 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec20330_3365_1_205 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec20330_3365_1_215 p) (ec20330_3365_1_205 p) Bool.false (nat_lit 1) (nat_lit 0) (ec20330_3365_1_60 (ec20330_3365_1_205 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec20330_3365_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_322 p) ec20330_3365_1_89 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_322 p) ec20330_3365_1_119 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_322 p) (Nat.add ec20330_3365_1_89 ec20330_3365_1_119) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_3365_1_322 p) ec20330_3365_1_89 ec20330_3365_1_119

private theorem ec20330_3365_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec20330_3365_1_205 p) (ec20330_3365_1_215 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec20330_3365_1_215 p) (ec20330_3365_1_205 p) (ec20330_3365_1_338 p)

private theorem ec20330_3365_1_416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_176 p) (Nat.add ec20330_3365_1_85 ec20330_3365_1_56) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec20330_3365_1_176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec20330_3365_1_24 p)) (ec20330_3365_1_120 p) ec20330_3365_1_85 ec20330_3365_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_3365_1_176 p) (ec20330_3365_1_24 p) ec20330_3365_1_77 (nat_lit 10) (ec20330_3365_1_178 p ec20330_3365_1_6 (ec20330_3365_1_24 p) (ec20330_3365_1_145 p) (ec20330_3365_1_174 p))) (ec20330_3365_1_175 p (nat_lit 1) (ec20330_3365_1_120 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec20330_3365_1_282 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec20330_3365_1_120 p) (ec20330_3365_1_24 p) Bool.false (nat_lit 10) (nat_lit 0) (ec20330_3365_1_115 p))

private theorem ec20330_3365_1_417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p) ec20330_3365_1_9 (ec20330_3365_1_248 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p) ec20330_3365_1_9 (ec20330_3365_1_215 p) (ec20330_3365_1_248 p) (ec20330_3365_1_319 p)

private theorem ec20330_3365_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p)) (ec20330_3365_1_215 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_28 ec20330_3365_1_9) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_320 p ec20330_3365_1_9 (ec20330_3365_1_215 p) (ec20330_3365_1_248 p) (ec20330_3365_1_319 p)

private theorem ec20330_3365_1_432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_241 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_28 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_321 p (nat_lit 1) (ec20330_3365_1_241 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec20330_3365_1_417 p)

private theorem ec20330_3365_1_436 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_3365_1_68 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec20330_3365_1_32 ec20330_3365_1_138 (Nat.add ec20330_3365_1_98 ec20330_3365_1_114) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_3365_1_68 (nat_lit 0) (ec20330_3365_1_39 ec20330_3365_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec20330_3365_1_160) (ec20330_3365_1_156 ec20330_3365_1_4 ec20330_3365_1_68 ec20330_3365_1_87 ec20330_3365_1_155) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec20330_3365_1_160 ec20330_3365_1_98 ec20330_3365_1_114 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec20330_3365_1_160 ec20330_3365_1_76 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec20330_3365_1_160 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_3365_1_45 (nat_lit 0) ec20330_3365_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec20330_3365_1_160) (ec20330_3365_1_161 (nat_lit 1) ec20330_3365_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec20330_3365_1_237) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec20330_3365_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec20330_3365_1_45) ec20330_3365_1_68 ec20330_3365_1_72 ec20330_3365_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec20330_3365_1_160 ec20330_3365_1_45 ec20330_3365_1_55 (nat_lit 1000000) (ec20330_3365_1_156 (nat_lit 1) ec20330_3365_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec20330_3365_1_237)) (ec20330_3365_1_161 ec20330_3365_1_4 ec20330_3365_1_68 ec20330_3365_1_87 ec20330_3365_1_155) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec20330_3365_1_68 ec20330_3365_1_45 Bool.false (nat_lit 1000000) (nat_lit 0) ec20330_3365_1_35)))

private theorem ec20330_3365_1_438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_24 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_3365_1_68 (ec20330_3365_1_24 p) ec20330_3365_1_436 (ec20330_3365_1_84 p)

private theorem ec20330_3365_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_31 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_24 p) (ec20330_3365_1_31 p) (ec20330_3365_1_438 p) (ec20330_3365_1_69 p)

private theorem ec20330_3365_1_445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_131 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_128 p) (ec20330_3365_1_131 p) ((ec20330_3365_1_106 p).1 (ec20330_3365_1_440 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec20330_3365_1_131 p) (ec20330_3365_1_128 p) (ec20330_3365_1_66 p))

private theorem ec20330_3365_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_25 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_131 p) (ec20330_3365_1_25 p) (ec20330_3365_1_445 p) (ec20330_3365_1_146 p)

private theorem ec20330_3365_1_467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_322 p) (Nat.add ec20330_3365_1_71 ec20330_3365_1_75) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec20330_3365_1_322 p) (ec20330_3365_1_215 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec20330_3365_1_241 p)) ec20330_3365_1_71 ec20330_3365_1_75 (ec20330_3365_1_321 p ec20330_3365_1_9 (ec20330_3365_1_215 p) (ec20330_3365_1_248 p) (ec20330_3365_1_319 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_3365_1_322 p) (ec20330_3365_1_241 p) ec20330_3365_1_57 (nat_lit 100) (ec20330_3365_1_320 p (nat_lit 1) (ec20330_3365_1_241 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec20330_3365_1_417 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec20330_3365_1_241 p) (ec20330_3365_1_213 p) Bool.false (nat_lit 1) (nat_lit 99) (ec20330_3365_1_256 p))

private theorem ec20330_3365_1_468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)

private theorem ec20330_3365_1_469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_214 (ec20330_3365_1_466 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)

private theorem ec20330_3365_1_471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)

private theorem ec20330_3365_1_472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)

private theorem ec20330_3365_1_473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec20330_3365_1_470 p)

private theorem ec20330_3365_1_474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_3365_1_470 p)

private theorem ec20330_3365_1_475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec20330_3365_1_470 p)

private theorem ec20330_3365_1_476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec20330_3365_1_470 p)

private theorem ec20330_3365_1_477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_3365_1_470 p)

private theorem ec20330_3365_1_478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_3365_1_470 p)

private theorem ec20330_3365_1_479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec20330_3365_1_470 p)

private theorem ec20330_3365_1_480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec20330_3365_1_470 p)

private theorem ec20330_3365_1_481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_3365_1_470 p)

private theorem ec20330_3365_1_482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec20330_3365_1_470 p)

private theorem ec20330_3365_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_3365_1_470 p)

private theorem ec20330_3365_1_485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_121 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec20330_3365_1_27 (ec20330_3365_1_168 p) (Nat.add ec20330_3365_1_102 ec20330_3365_1_116) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_121 p) (nat_lit 0) (ec20330_3365_1_36 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec20330_3365_1_179 p)) (ec20330_3365_1_177 p (nat_lit 1) (ec20330_3365_1_121 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec20330_3365_1_283 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec20330_3365_1_179 p) ec20330_3365_1_102 ec20330_3365_1_116 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec20330_3365_1_179 p) ec20330_3365_1_86 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_3365_1_179 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_25 p) (nat_lit 0) ec20330_3365_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec20330_3365_1_179 p)) (ec20330_3365_1_180 p ec20330_3365_1_1 (ec20330_3365_1_25 p) (ec20330_3365_1_144 p) (ec20330_3365_1_181 p)) (ec20330_3365_1_447 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec20330_3365_1_179 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec20330_3365_1_25 p)) (ec20330_3365_1_121 p) ec20330_3365_1_91 ec20330_3365_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec20330_3365_1_179 p) (ec20330_3365_1_25 p) ec20330_3365_1_73 (nat_lit 4) (ec20330_3365_1_177 p ec20330_3365_1_1 (ec20330_3365_1_25 p) (ec20330_3365_1_144 p) (ec20330_3365_1_181 p))) (ec20330_3365_1_180 p (nat_lit 1) (ec20330_3365_1_121 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec20330_3365_1_283 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec20330_3365_1_121 p) (ec20330_3365_1_25 p) Bool.false (nat_lit 4) (nat_lit 0) (ec20330_3365_1_135 p))))

private theorem ec20330_3365_1_487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_13 ec20330_3365_1_279 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec20330_3365_1_13) (Nat.mul n ec20330_3365_1_279) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_482 p ec20330_3365_1_13 ec20330_3365_1_279

private theorem ec20330_3365_1_488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_14 ec20330_3365_1_302 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec20330_3365_1_14) (Nat.mul n ec20330_3365_1_302) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_482 p ec20330_3365_1_14 ec20330_3365_1_302

private theorem ec20330_3365_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec20330_3365_1_190 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p) ec20330_3365_1_165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_120 p) (nat_lit 0) ec20330_3365_1_52 (ec20330_3365_1_183 p) (ec20330_3365_1_328 p) (nat_lit 0) ((by decide +kernel)) (ec20330_3365_1_227 p Bool.true Bool.false (ec20330_3365_1_199 p Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_3365_1_176 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_24 p) (nat_lit 0) ec20330_3365_1_78 (ec20330_3365_1_184 p) (ec20330_3365_1_281 p) (ec20330_3365_1_438 p))) (ec20330_3365_1_416 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_153 p) (ec20330_3365_1_147 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec20330_3365_1_108 p) (ec20330_3365_1_31 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_121 p) (ec20330_3365_1_108 p) (ec20330_3365_1_485 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec20330_3365_1_108 p) (ec20330_3365_1_121 p) (ec20330_3365_1_65 p))) (ec20330_3365_1_440 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec20330_3365_1_147 p) (ec20330_3365_1_153 p) (ec20330_3365_1_107 p)))

private theorem ec20330_3365_1_493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_215 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_205 p) (ec20330_3365_1_215 p) ((ec20330_3365_1_204 p).1 (ec20330_3365_1_492 p)) (ec20330_3365_1_391 p)

private theorem ec20330_3365_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_212 (ec20330_3365_1_465 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_212 (ec20330_3365_1_129 p) (ec20330_3365_1_465 p) (ec20330_3365_1_469 p)

private theorem ec20330_3365_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_211 (ec20330_3365_1_464 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_211 (ec20330_3365_1_164 p) (ec20330_3365_1_464 p) (ec20330_3365_1_494 p)

private theorem ec20330_3365_1_496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_164 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_211) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_211 (ec20330_3365_1_164 p) (ec20330_3365_1_464 p) (ec20330_3365_1_494 p)

private theorem ec20330_3365_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_211) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_211 (ec20330_3365_1_164 p) (ec20330_3365_1_464 p) (ec20330_3365_1_494 p)

private theorem ec20330_3365_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_241 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p) ec20330_3365_1_158 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_241 p) (nat_lit 0) ec20330_3365_1_58 (ec20330_3365_1_323 p) (ec20330_3365_1_432 p) (nat_lit 99) ((by decide +kernel)) (ec20330_3365_1_343 p Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec20330_3365_1_322 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_215 p) (nat_lit 0) ec20330_3365_1_70 (ec20330_3365_1_325 p) (ec20330_3365_1_418 p) (ec20330_3365_1_493 p)) (ec20330_3365_1_467 p))

private theorem ec20330_3365_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (Nat.add ec20330_3365_1_490 ec20330_3365_1_491) Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29046896) ec20330_3365_1_214 (Nat.add ec20330_3365_1_490 ec20330_3365_1_491)) Bool.true → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) (Nat.add ec20330_3365_1_490 ec20330_3365_1_491)

private theorem ec20330_3365_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_490 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_491 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_490 ec20330_3365_1_491) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_490 ec20330_3365_1_491

private theorem ec20330_3365_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_490 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_491 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_490 ec20330_3365_1_491) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_500 p Bool.true

private theorem ec20330_3365_1_502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_490 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_491 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_490 ec20330_3365_1_491) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_501 p Bool.false

private theorem ec20330_3365_1_503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_54 p) (ec20330_3365_1_129 p)) ec20330_3365_1_364 → @Eq Real (ec20330_3365_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_54 p) (ec20330_3365_1_129 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_304 ec20330_3365_1_364) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p (ec20330_3365_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_54 p) (ec20330_3365_1_129 p)) ec20330_3365_1_304 ec20330_3365_1_364 (ec20330_3365_1_496 p)

private theorem ec20330_3365_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_210 (ec20330_3365_1_463 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_210 ec20330_3365_1_14 (ec20330_3365_1_463 p) (ec20330_3365_1_495 p)

private theorem ec20330_3365_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_210) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_210 ec20330_3365_1_14 (ec20330_3365_1_463 p) (ec20330_3365_1_495 p)

private theorem ec20330_3365_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) ec20330_3365_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_210) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_210 ec20330_3365_1_14 (ec20330_3365_1_463 p) (ec20330_3365_1_495 p)

private theorem ec20330_3365_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec20330_3365_1_14) (Nat.mul (nat_lit 256) ec20330_3365_1_302) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_488 p (nat_lit 256) (ec20330_3365_1_506 p)

private theorem ec20330_3365_1_508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec20330_3365_1_14)) (Nat.mul (nat_lit 6) ec20330_3365_1_303) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_483 p ec20330_3365_1_14 ec20330_3365_1_303 (nat_lit 6) (ec20330_3365_1_505 p)

private theorem ec20330_3365_1_509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec20330_3365_1_14) (Nat.mul (nat_lit 2) ec20330_3365_1_302) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_488 p (nat_lit 2) (ec20330_3365_1_506 p)

private theorem ec20330_3365_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_209 (ec20330_3365_1_462 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_209 (ec20330_3365_1_157 p) (ec20330_3365_1_462 p) (ec20330_3365_1_504 p)

private theorem ec20330_3365_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_209 (ec20330_3365_1_157 p) (ec20330_3365_1_462 p) (ec20330_3365_1_504 p)

private theorem ec20330_3365_1_512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_209 (ec20330_3365_1_157 p) (ec20330_3365_1_462 p) (ec20330_3365_1_504 p)

private theorem ec20330_3365_1_513 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_17 ec20330_3365_1_254 → @Eq Real ec20330_3365_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec20330_3365_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_306 ec20330_3365_1_254) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec20330_3365_1_14) ec20330_3365_1_17 ec20330_3365_1_306 ec20330_3365_1_254 (ec20330_3365_1_508 p)

private theorem ec20330_3365_1_514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_164 p) ec20330_3365_1_308 → @Eq Real (ec20330_3365_1_157 p) (ec20330_3365_1_164 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_301 ec20330_3365_1_308) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p (ec20330_3365_1_157 p) (ec20330_3365_1_164 p) ec20330_3365_1_301 ec20330_3365_1_308 (ec20330_3365_1_512 p)

private theorem ec20330_3365_1_515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_208 (ec20330_3365_1_461 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_208 (ec20330_3365_1_51 p) (ec20330_3365_1_461 p) (ec20330_3365_1_510 p)

private theorem ec20330_3365_1_516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_51 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_208) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_208 (ec20330_3365_1_51 p) (ec20330_3365_1_461 p) (ec20330_3365_1_510 p)

private theorem ec20330_3365_1_517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_51 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_208) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_208 (ec20330_3365_1_51 p) (ec20330_3365_1_461 p) (ec20330_3365_1_510 p)

private theorem ec20330_3365_1_518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec20330_3365_1_51 p))) (Nat.mul (nat_lit 2) ec20330_3365_1_297) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_483 p (ec20330_3365_1_51 p) ec20330_3365_1_297 (nat_lit 2) (ec20330_3365_1_516 p)

private theorem ec20330_3365_1_519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_19 ec20330_3365_1_267 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_51 p) ec20330_3365_1_19) (Nat.add ec20330_3365_1_298 ec20330_3365_1_267) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_475 p (ec20330_3365_1_51 p) ec20330_3365_1_19 ec20330_3365_1_298 ec20330_3365_1_267 (ec20330_3365_1_517 p)

private theorem ec20330_3365_1_520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_206 (ec20330_3365_1_459 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_206 (ec20330_3365_1_136 p) (ec20330_3365_1_459 p) (ec20330_3365_1_515 p)

private theorem ec20330_3365_1_521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_136 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_206) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_206 (ec20330_3365_1_136 p) (ec20330_3365_1_459 p) (ec20330_3365_1_515 p)

private theorem ec20330_3365_1_522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_136 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_206) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_206 (ec20330_3365_1_136 p) (ec20330_3365_1_459 p) (ec20330_3365_1_515 p)

private theorem ec20330_3365_1_523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_136 p) ec20330_3365_1_296 → @Eq Real (ec20330_3365_1_136 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec20330_3365_1_51 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_299 ec20330_3365_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec20330_3365_1_51 p)) (ec20330_3365_1_136 p) ec20330_3365_1_299 ec20330_3365_1_296 (ec20330_3365_1_518 p)

private theorem ec20330_3365_1_524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_139 p) ec20330_3365_1_276 → @Eq Real (ec20330_3365_1_139 p) (ec20330_3365_1_136 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_295 ec20330_3365_1_276) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p (ec20330_3365_1_136 p) (ec20330_3365_1_139 p) ec20330_3365_1_295 ec20330_3365_1_276 (ec20330_3365_1_522 p)

private theorem ec20330_3365_1_525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_201) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_201 ec20330_3365_1_20 (ec20330_3365_1_458 p) (ec20330_3365_1_520 p)

private theorem ec20330_3365_1_526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) ec20330_3365_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_201) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_201 ec20330_3365_1_20 (ec20330_3365_1_458 p) (ec20330_3365_1_520 p)

private theorem ec20330_3365_1_527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_201 (ec20330_3365_1_458 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_201 ec20330_3365_1_20 (ec20330_3365_1_458 p) (ec20330_3365_1_520 p)

private theorem ec20330_3365_1_528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_157 p) (ec20330_3365_1_164 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_301 ec20330_3365_1_308) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_514 p (ec20330_3365_1_497 p)

private theorem ec20330_3365_1_529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_301 ec20330_3365_1_308) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_528 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec20330_3365_1_153 p) (ec20330_3365_1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec20330_3365_1_31 p) (ec20330_3365_1_108 p) (ec20330_3365_1_121 p) (ec20330_3365_1_153 p) (ec20330_3365_1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec20330_3365_1_97 p (ec20330_3365_1_108 p)) (ec20330_3365_1_153 p) (ec20330_3365_1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec20330_3365_1_31 p) (ec20330_3365_1_108 p) (ec20330_3365_1_111 p) (ec20330_3365_1_154 p) (ec20330_3365_1_173 p) (ec20330_3365_1_40 p) (ec20330_3365_1_110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec20330_3365_1_31 p) ec20330_3365_1_45 (ec20330_3365_1_154 p) (ec20330_3365_1_154 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec20330_3365_1_154 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec20330_3365_1_108 p) (ec20330_3365_1_31 p) (ec20330_3365_1_154 p) (ec20330_3365_1_111 p) (ec20330_3365_1_173 p) (ec20330_3365_1_110 p) (ec20330_3365_1_40 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec20330_3365_1_31 p) (ec20330_3365_1_154 p) ec20330_3365_1_45 (ec20330_3365_1_154 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec20330_3365_1_154 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec20330_3365_1_162 p)) (ec20330_3365_1_65 p)))

private theorem ec20330_3365_1_530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_42 ec20330_3365_1_14) ec20330_3365_1_374 → @Eq Real ec20330_3365_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_42 ec20330_3365_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_293 ec20330_3365_1_374) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p ec20330_3365_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_42 ec20330_3365_1_14) ec20330_3365_1_293 ec20330_3365_1_374 (ec20330_3365_1_525 p)

private theorem ec20330_3365_1_531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_50 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_197) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_197 (ec20330_3365_1_50 p) (ec20330_3365_1_457 p) (ec20330_3365_1_527 p)

private theorem ec20330_3365_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_50 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_197) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_197 (ec20330_3365_1_50 p) (ec20330_3365_1_457 p) (ec20330_3365_1_527 p)

private theorem ec20330_3365_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_197 (ec20330_3365_1_457 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_197 (ec20330_3365_1_50 p) (ec20330_3365_1_457 p) (ec20330_3365_1_527 p)

private theorem ec20330_3365_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_383 Bool.false (nat_lit 255) (ec20330_3365_1_529 p)

private theorem ec20330_3365_1_535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_54 p) ec20330_3365_1_255 → @LE.le Real Real.instLE (ec20330_3365_1_50 p) (ec20330_3365_1_54 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_291 ec20330_3365_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_477 p (ec20330_3365_1_50 p) (ec20330_3365_1_54 p) ec20330_3365_1_291 ec20330_3365_1_255 (ec20330_3365_1_532 p)

private theorem ec20330_3365_1_536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_20 ec20330_3365_1_294 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_50 p) ec20330_3365_1_20) (Nat.add ec20330_3365_1_292 ec20330_3365_1_294) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_475 p (ec20330_3365_1_50 p) ec20330_3365_1_20 ec20330_3365_1_292 ec20330_3365_1_294 (ec20330_3365_1_531 p)

private theorem ec20330_3365_1_537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_195) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_195 (ec20330_3365_1_151 p) (ec20330_3365_1_455 p) (ec20330_3365_1_533 p)

private theorem ec20330_3365_1_538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_195 (ec20330_3365_1_455 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_195 (ec20330_3365_1_151 p) (ec20330_3365_1_455 p) (ec20330_3365_1_533 p)

private theorem ec20330_3365_1_539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_151 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_195) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_195 (ec20330_3365_1_151 p) (ec20330_3365_1_455 p) (ec20330_3365_1_533 p)

private theorem ec20330_3365_1_540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_157 p) ec20330_3365_1_300 → @Eq Real (ec20330_3365_1_151 p) (ec20330_3365_1_157 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_290 ec20330_3365_1_300) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p (ec20330_3365_1_151 p) (ec20330_3365_1_157 p) ec20330_3365_1_290 ec20330_3365_1_300 (ec20330_3365_1_539 p)

private theorem ec20330_3365_1_541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_192 (ec20330_3365_1_126 p) (ec20330_3365_1_453 p) (ec20330_3365_1_538 p)

private theorem ec20330_3365_1_542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_126 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_192 (ec20330_3365_1_126 p) (ec20330_3365_1_453 p) (ec20330_3365_1_538 p)

private theorem ec20330_3365_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_192 (ec20330_3365_1_453 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_192 (ec20330_3365_1_126 p) (ec20330_3365_1_453 p) (ec20330_3365_1_538 p)

private theorem ec20330_3365_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_151 p) ec20330_3365_1_289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_126 p) (ec20330_3365_1_151 p)) (Nat.add ec20330_3365_1_286 ec20330_3365_1_289) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_475 p (ec20330_3365_1_126 p) (ec20330_3365_1_151 p) ec20330_3365_1_286 ec20330_3365_1_289 (ec20330_3365_1_541 p)

private theorem ec20330_3365_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_50 p) ec20330_3365_1_20) ec20330_3365_1_373 → @Eq Real (ec20330_3365_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_50 p) ec20330_3365_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_285 ec20330_3365_1_373) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p (ec20330_3365_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_50 p) ec20330_3365_1_20) ec20330_3365_1_285 ec20330_3365_1_373 (ec20330_3365_1_542 p)

private theorem ec20330_3365_1_546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_189 (ec20330_3365_1_452 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_189 ec20330_3365_1_13 (ec20330_3365_1_452 p) (ec20330_3365_1_543 p)

private theorem ec20330_3365_1_547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_189) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_189 ec20330_3365_1_13 (ec20330_3365_1_452 p) (ec20330_3365_1_543 p)

private theorem ec20330_3365_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) ec20330_3365_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_189) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_189 ec20330_3365_1_13 (ec20330_3365_1_452 p) (ec20330_3365_1_543 p)

private theorem ec20330_3365_1_549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec20330_3365_1_13) (Nat.mul (nat_lit 1) ec20330_3365_1_279) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_487 p (nat_lit 1) (ec20330_3365_1_548 p)

private theorem ec20330_3365_1_550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec20330_3365_1_13) (Nat.mul (nat_lit 2) ec20330_3365_1_279) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_487 p (nat_lit 2) (ec20330_3365_1_548 p)

private theorem ec20330_3365_1_551 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec20330_3365_1_13)) (Nat.mul (nat_lit 6) ec20330_3365_1_280) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_483 p ec20330_3365_1_13 ec20330_3365_1_280 (nat_lit 6) (ec20330_3365_1_547 p)

private theorem ec20330_3365_1_552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_186 (ec20330_3365_1_83 p) (ec20330_3365_1_450 p) (ec20330_3365_1_546 p)

private theorem ec20330_3365_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_186 (ec20330_3365_1_83 p) (ec20330_3365_1_450 p) (ec20330_3365_1_546 p)

private theorem ec20330_3365_1_554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_186 (ec20330_3365_1_450 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_186 (ec20330_3365_1_83 p) (ec20330_3365_1_450 p) (ec20330_3365_1_546 p)

private theorem ec20330_3365_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_17) ec20330_3365_1_253 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_46 ec20330_3365_1_17)) (Nat.add ec20330_3365_1_284 ec20330_3365_1_253) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_476 p ec20330_3365_1_46 ec20330_3365_1_17 ec20330_3365_1_284 ec20330_3365_1_253 (ec20330_3365_1_551 p)

private theorem ec20330_3365_1_556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_15 ec20330_3365_1_261 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_38 ec20330_3365_1_15) (Nat.add ec20330_3365_1_287 ec20330_3365_1_261) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_475 p ec20330_3365_1_38 ec20330_3365_1_15 ec20330_3365_1_287 ec20330_3365_1_261 (ec20330_3365_1_550 p)

private theorem ec20330_3365_1_557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_14 ec20330_3365_1_302 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_42 ec20330_3365_1_14) (Nat.add ec20330_3365_1_288 ec20330_3365_1_302) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_475 p ec20330_3365_1_42 ec20330_3365_1_14 ec20330_3365_1_288 ec20330_3365_1_302 (ec20330_3365_1_549 p)

private theorem ec20330_3365_1_558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_50 p)) ec20330_3365_1_291 → @Eq Real (ec20330_3365_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_50 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_277 ec20330_3365_1_291) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p (ec20330_3365_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_50 p)) ec20330_3365_1_277 ec20330_3365_1_291 (ec20330_3365_1_553 p)

private theorem ec20330_3365_1_559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_182 (ec20330_3365_1_449 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_182 (ec20330_3365_1_139 p) (ec20330_3365_1_449 p) (ec20330_3365_1_554 p)

private theorem ec20330_3365_1_560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_139 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_182) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_182 (ec20330_3365_1_139 p) (ec20330_3365_1_449 p) (ec20330_3365_1_554 p)

private theorem ec20330_3365_1_561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_139 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_182) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_182 (ec20330_3365_1_139 p) (ec20330_3365_1_449 p) (ec20330_3365_1_554 p)

private theorem ec20330_3365_1_562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_136 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec20330_3365_1_51 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_299 ec20330_3365_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_523 p (ec20330_3365_1_521 p)

private theorem ec20330_3365_1_563 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_299 ec20330_3365_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_562 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec20330_3365_1_25 p) ec20330_3365_1_29 ((by decide +kernel))).2.2.1

private theorem ec20330_3365_1_564 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_203 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_172) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_172 (ec20330_3365_1_203 p) (ec20330_3365_1_446 p) (ec20330_3365_1_559 p)

private theorem ec20330_3365_1_565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_172 (ec20330_3365_1_446 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_172 (ec20330_3365_1_203 p) (ec20330_3365_1_446 p) (ec20330_3365_1_559 p)

private theorem ec20330_3365_1_566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_172) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_172 (ec20330_3365_1_203 p) (ec20330_3365_1_446 p) (ec20330_3365_1_559 p)

private theorem ec20330_3365_1_567 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_380) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_380 Bool.false (nat_lit 255) (ec20330_3365_1_563 p)

private theorem ec20330_3365_1_568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_203 p))) ec20330_3365_1_273 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_479 p (ec20330_3365_1_203 p) ec20330_3365_1_273 (ec20330_3365_1_566 p)

private theorem ec20330_3365_1_569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_126 p) (ec20330_3365_1_151 p)) ec20330_3365_1_369 → @Eq Real (ec20330_3365_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_126 p) (ec20330_3365_1_151 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_274 ec20330_3365_1_369) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p (ec20330_3365_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_126 p) (ec20330_3365_1_151 p)) ec20330_3365_1_274 ec20330_3365_1_369 (ec20330_3365_1_564 p)

private theorem ec20330_3365_1_570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_207 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_171) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_171 (ec20330_3365_1_207 p) (ec20330_3365_1_442 p) (ec20330_3365_1_565 p)

private theorem ec20330_3365_1_571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_171) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_171 (ec20330_3365_1_207 p) (ec20330_3365_1_442 p) (ec20330_3365_1_565 p)

private theorem ec20330_3365_1_572 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_171 (ec20330_3365_1_442 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_171 (ec20330_3365_1_207 p) (ec20330_3365_1_442 p) (ec20330_3365_1_565 p)

private theorem ec20330_3365_1_573 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_151 p) (ec20330_3365_1_157 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_290 ec20330_3365_1_300) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_540 p (ec20330_3365_1_511 p)

private theorem ec20330_3365_1_574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_290 ec20330_3365_1_300) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_573 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec20330_3365_1_147 p) (ec20330_3365_1_153 p) (ec20330_3365_1_107 p))

private theorem ec20330_3365_1_575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_403 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_381 ec20330_3365_1_403) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_381 ec20330_3365_1_403 Bool.false Bool.false (ec20330_3365_1_567 p)

private theorem ec20330_3365_1_576 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_207 p) ec20330_3365_1_272 → @Eq Real (ec20330_3365_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_203 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_273 ec20330_3365_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_203 p)) (ec20330_3365_1_207 p) ec20330_3365_1_273 ec20330_3365_1_272 (ec20330_3365_1_568 p)

private theorem ec20330_3365_1_577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_219 p) ec20330_3365_1_233 → @Eq Real (ec20330_3365_1_219 p) (ec20330_3365_1_207 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_271 ec20330_3365_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p (ec20330_3365_1_207 p) (ec20330_3365_1_219 p) ec20330_3365_1_271 ec20330_3365_1_233 (ec20330_3365_1_570 p)

private theorem ec20330_3365_1_578 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_150 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_169) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_169 (ec20330_3365_1_150 p) (ec20330_3365_1_437 p) (ec20330_3365_1_572 p)

private theorem ec20330_3365_1_579 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_169) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_169 (ec20330_3365_1_150 p) (ec20330_3365_1_437 p) (ec20330_3365_1_572 p)

private theorem ec20330_3365_1_580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_169 (ec20330_3365_1_437 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_169 (ec20330_3365_1_150 p) (ec20330_3365_1_437 p) (ec20330_3365_1_572 p)

private theorem ec20330_3365_1_581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_376) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_376 Bool.false (nat_lit 255) (ec20330_3365_1_574 p)

private theorem ec20330_3365_1_582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_139 p)) ec20330_3365_1_275 → @Eq Real (ec20330_3365_1_150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_139 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_270 ec20330_3365_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p (ec20330_3365_1_150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_139 p)) ec20330_3365_1_270 ec20330_3365_1_275 (ec20330_3365_1_578 p)

private theorem ec20330_3365_1_583 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_42 ec20330_3365_1_14) (Nat.add ec20330_3365_1_288 ec20330_3365_1_302) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_557 p (ec20330_3365_1_506 p)

private theorem ec20330_3365_1_584 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_167) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_167 ec20330_3365_1_19 (ec20330_3365_1_435 p) (ec20330_3365_1_580 p)

private theorem ec20330_3365_1_585 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_167 (ec20330_3365_1_435 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_167 ec20330_3365_1_19 (ec20330_3365_1_435 p) (ec20330_3365_1_580 p)

private theorem ec20330_3365_1_586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) ec20330_3365_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_167) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_167 ec20330_3365_1_19 (ec20330_3365_1_435 p) (ec20330_3365_1_580 p)

private theorem ec20330_3365_1_587 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_427 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_378 ec20330_3365_1_427) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_378 ec20330_3365_1_427 Bool.false Bool.false (ec20330_3365_1_581 p)

private theorem ec20330_3365_1_588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_38 ec20330_3365_1_287 → @Eq Real ec20330_3365_1_19 ec20330_3365_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_266 ec20330_3365_1_287) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p ec20330_3365_1_19 ec20330_3365_1_38 ec20330_3365_1_266 ec20330_3365_1_287 (ec20330_3365_1_584 p)

private theorem ec20330_3365_1_589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_50 p) ec20330_3365_1_20) (Nat.add ec20330_3365_1_292 ec20330_3365_1_294) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_536 p (ec20330_3365_1_526 p)

private theorem ec20330_3365_1_590 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_132 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_163) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_163 (ec20330_3365_1_132 p) (ec20330_3365_1_431 p) (ec20330_3365_1_585 p)

private theorem ec20330_3365_1_591 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_163) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_163 (ec20330_3365_1_132 p) (ec20330_3365_1_431 p) (ec20330_3365_1_585 p)

private theorem ec20330_3365_1_592 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_163 (ec20330_3365_1_431 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_163 (ec20330_3365_1_132 p) (ec20330_3365_1_431 p) (ec20330_3365_1_585 p)

private theorem ec20330_3365_1_593 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_19 ec20330_3365_1_267 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_132 p) ec20330_3365_1_19) (Nat.add ec20330_3365_1_263 ec20330_3365_1_267) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_475 p (ec20330_3365_1_132 p) ec20330_3365_1_19 ec20330_3365_1_263 ec20330_3365_1_267 (ec20330_3365_1_591 p)

private theorem ec20330_3365_1_594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_83 p) ec20330_3365_1_278 → @Eq Real (ec20330_3365_1_132 p) (ec20330_3365_1_83 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_264 ec20330_3365_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p (ec20330_3365_1_132 p) (ec20330_3365_1_83 p) ec20330_3365_1_264 ec20330_3365_1_278 (ec20330_3365_1_590 p)

private theorem ec20330_3365_1_595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_159) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_159 ec20330_3365_1_15 (ec20330_3365_1_430 p) (ec20330_3365_1_592 p)

private theorem ec20330_3365_1_596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) ec20330_3365_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_159) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_159 ec20330_3365_1_15 (ec20330_3365_1_430 p) (ec20330_3365_1_592 p)

private theorem ec20330_3365_1_597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_159 (ec20330_3365_1_430 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_159 ec20330_3365_1_15 (ec20330_3365_1_430 p) (ec20330_3365_1_592 p)

private theorem ec20330_3365_1_598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec20330_3365_1_14) ec20330_3365_1_307 → @Eq Real ec20330_3365_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec20330_3365_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_262 ec20330_3365_1_307) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p ec20330_3365_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec20330_3365_1_14) ec20330_3365_1_262 ec20330_3365_1_307 (ec20330_3365_1_595 p)

private theorem ec20330_3365_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) ec20330_3365_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_152) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_152 ec20330_3365_1_18 (ec20330_3365_1_429 p) (ec20330_3365_1_597 p)

private theorem ec20330_3365_1_600 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_152 (ec20330_3365_1_429 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_152 ec20330_3365_1_18 (ec20330_3365_1_429 p) (ec20330_3365_1_597 p)

private theorem ec20330_3365_1_601 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_152) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_152 ec20330_3365_1_18 (ec20330_3365_1_429 p) (ec20330_3365_1_597 p)

private theorem ec20330_3365_1_602 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_18)) ec20330_3365_1_260 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_479 p ec20330_3365_1_18 ec20330_3365_1_260 (ec20330_3365_1_599 p)

private theorem ec20330_3365_1_603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_38 ec20330_3365_1_15) ec20330_3365_1_354 → @Eq Real ec20330_3365_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_38 ec20330_3365_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_259 ec20330_3365_1_354) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p ec20330_3365_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_38 ec20330_3365_1_15) ec20330_3365_1_259 ec20330_3365_1_354 (ec20330_3365_1_601 p)

private theorem ec20330_3365_1_604 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_54 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_148) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_148 (ec20330_3365_1_54 p) (ec20330_3365_1_428 p) (ec20330_3365_1_600 p)

private theorem ec20330_3365_1_605 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_148 (ec20330_3365_1_428 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_148 (ec20330_3365_1_54 p) (ec20330_3365_1_428 p) (ec20330_3365_1_600 p)

private theorem ec20330_3365_1_606 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_54 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_148) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_148 (ec20330_3365_1_54 p) (ec20330_3365_1_428 p) (ec20330_3365_1_600 p)

private theorem ec20330_3365_1_607 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_16 ec20330_3365_1_250 → @Eq Real ec20330_3365_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_260 ec20330_3365_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_18) ec20330_3365_1_16 ec20330_3365_1_260 ec20330_3365_1_250 (ec20330_3365_1_602 p)

private theorem ec20330_3365_1_608 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec20330_3365_1_54 p))) (Nat.mul (nat_lit 500) ec20330_3365_1_257) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_483 p (ec20330_3365_1_54 p) ec20330_3365_1_257 (nat_lit 500) (ec20330_3365_1_606 p)

private theorem ec20330_3365_1_609 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_129 p) ec20330_3365_1_309 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_54 p) (ec20330_3365_1_129 p)) (Nat.add ec20330_3365_1_255 ec20330_3365_1_309) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_475 p (ec20330_3365_1_54 p) (ec20330_3365_1_129 p) ec20330_3365_1_255 ec20330_3365_1_309 (ec20330_3365_1_604 p)

private theorem ec20330_3365_1_610 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) ec20330_3365_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_143) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_143 ec20330_3365_1_17 (ec20330_3365_1_425 p) (ec20330_3365_1_605 p)

private theorem ec20330_3365_1_611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_143 (ec20330_3365_1_425 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_143 ec20330_3365_1_17 (ec20330_3365_1_425 p) (ec20330_3365_1_605 p)

private theorem ec20330_3365_1_612 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_143) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_143 ec20330_3365_1_17 (ec20330_3365_1_425 p) (ec20330_3365_1_605 p)

private theorem ec20330_3365_1_613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_139 p) (ec20330_3365_1_136 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_295 ec20330_3365_1_276) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_524 p (ec20330_3365_1_560 p)

private theorem ec20330_3365_1_614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_295 ec20330_3365_1_276) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_613 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec20330_3365_1_127 p) (ec20330_3365_1_130 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) ec20330_3365_1_29))

private theorem ec20330_3365_1_615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_141 p) ec20330_3365_1_251 → @Eq Real (ec20330_3365_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec20330_3365_1_54 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_258 ec20330_3365_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec20330_3365_1_54 p)) (ec20330_3365_1_141 p) ec20330_3365_1_258 ec20330_3365_1_251 (ec20330_3365_1_608 p)

private theorem ec20330_3365_1_616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_126 p) (ec20330_3365_1_151 p)) (Nat.add ec20330_3365_1_286 ec20330_3365_1_289) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_544 p (ec20330_3365_1_537 p)

private theorem ec20330_3365_1_617 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_134 (ec20330_3365_1_422 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_134 (ec20330_3365_1_141 p) (ec20330_3365_1_422 p) (ec20330_3365_1_611 p)

private theorem ec20330_3365_1_618 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_141 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_134) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_134 (ec20330_3365_1_141 p) (ec20330_3365_1_422 p) (ec20330_3365_1_611 p)

private theorem ec20330_3365_1_619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_134) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_134 (ec20330_3365_1_141 p) (ec20330_3365_1_422 p) (ec20330_3365_1_611 p)

private theorem ec20330_3365_1_620 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_368) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_368 Bool.false (nat_lit 255) (ec20330_3365_1_614 p)

private theorem ec20330_3365_1_621 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_140 p) ec20330_3365_1_230 → @Eq Real (ec20330_3365_1_140 p) (ec20330_3365_1_141 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_252 ec20330_3365_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p (ec20330_3365_1_141 p) (ec20330_3365_1_140 p) ec20330_3365_1_252 ec20330_3365_1_230 (ec20330_3365_1_618 p)

private theorem ec20330_3365_1_622 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_123 ec20330_3365_1_16 (ec20330_3365_1_420 p) (ec20330_3365_1_617 p)

private theorem ec20330_3365_1_623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) ec20330_3365_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_123 ec20330_3365_1_16 (ec20330_3365_1_420 p) (ec20330_3365_1_617 p)

private theorem ec20330_3365_1_624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_123 (ec20330_3365_1_420 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_123 ec20330_3365_1_16 (ec20330_3365_1_420 p) (ec20330_3365_1_617 p)

private theorem ec20330_3365_1_625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_50 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_277 ec20330_3365_1_291) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_558 p (ec20330_3365_1_532 p)

private theorem ec20330_3365_1_626 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_277 ec20330_3365_1_291) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_625 p (ec20330_3365_1_61 p).1

private theorem ec20330_3365_1_627 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_54 p) (ec20330_3365_1_129 p)) (Nat.add ec20330_3365_1_255 ec20330_3365_1_309) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_609 p (ec20330_3365_1_472 p ec20330_3365_1_212 (ec20330_3365_1_129 p) (ec20330_3365_1_465 p) (ec20330_3365_1_469 p))

private theorem ec20330_3365_1_628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_334 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_372 ec20330_3365_1_334) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_372 ec20330_3365_1_334 Bool.false Bool.false (ec20330_3365_1_620 p)

private theorem ec20330_3365_1_629 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_366) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_366 Bool.false (nat_lit 255) (ec20330_3365_1_626 p)

private theorem ec20330_3365_1_630 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_118 (ec20330_3365_1_187 p) (ec20330_3365_1_414 p) (ec20330_3365_1_624 p)

private theorem ec20330_3365_1_631 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_118 (ec20330_3365_1_414 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_118 (ec20330_3365_1_187 p) (ec20330_3365_1_414 p) (ec20330_3365_1_624 p)

private theorem ec20330_3365_1_632 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_118 (ec20330_3365_1_187 p) (ec20330_3365_1_414 p) (ec20330_3365_1_624 p)

private theorem ec20330_3365_1_633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_51 p) ec20330_3365_1_19) (Nat.add ec20330_3365_1_298 ec20330_3365_1_267) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_519 p (ec20330_3365_1_586 p)

private theorem ec20330_3365_1_634 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_150 p) ec20330_3365_1_269 → @Eq Real (ec20330_3365_1_187 p) (ec20330_3365_1_150 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_247 ec20330_3365_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p (ec20330_3365_1_187 p) (ec20330_3365_1_150 p) ec20330_3365_1_247 ec20330_3365_1_269 (ec20330_3365_1_630 p)

private theorem ec20330_3365_1_635 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec20330_3365_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec20330_3365_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_262 ec20330_3365_1_307) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_598 p (ec20330_3365_1_509 p)

private theorem ec20330_3365_1_636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_262 ec20330_3365_1_307) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_635 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec20330_3365_1_637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_109 ec20330_3365_1_11 (ec20330_3365_1_411 p) (ec20330_3365_1_631 p)

private theorem ec20330_3365_1_638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_109 (ec20330_3365_1_411 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_109 ec20330_3365_1_11 (ec20330_3365_1_411 p) (ec20330_3365_1_631 p)

private theorem ec20330_3365_1_639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) ec20330_3365_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_109 ec20330_3365_1_11 (ec20330_3365_1_411 p) (ec20330_3365_1_631 p)

private theorem ec20330_3365_1_640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_365) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_365 Bool.false (nat_lit 255) (ec20330_3365_1_636 p)

private theorem ec20330_3365_1_641 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_82 ec20330_3365_1_224 → @Eq Real ec20330_3365_1_82 ec20330_3365_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_242 ec20330_3365_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p ec20330_3365_1_11 ec20330_3365_1_82 ec20330_3365_1_242 ec20330_3365_1_224 (ec20330_3365_1_637 p)

private theorem ec20330_3365_1_642 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_105 (ec20330_3365_1_405 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_105 (ec20330_3365_1_191 p) (ec20330_3365_1_405 p) (ec20330_3365_1_638 p)

private theorem ec20330_3365_1_643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_191 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_105 (ec20330_3365_1_191 p) (ec20330_3365_1_405 p) (ec20330_3365_1_638 p)

private theorem ec20330_3365_1_644 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_191 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_105 (ec20330_3365_1_191 p) (ec20330_3365_1_405 p) (ec20330_3365_1_638 p)

private theorem ec20330_3365_1_645 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_342 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_367 ec20330_3365_1_342) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_367 ec20330_3365_1_342 Bool.false Bool.false (ec20330_3365_1_640 p)

private theorem ec20330_3365_1_646 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_187 p) ec20330_3365_1_246 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_191 p) (ec20330_3365_1_187 p)) (Nat.add ec20330_3365_1_239 ec20330_3365_1_246) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_475 p (ec20330_3365_1_191 p) (ec20330_3365_1_187 p) ec20330_3365_1_239 ec20330_3365_1_246 (ec20330_3365_1_643 p)

private theorem ec20330_3365_1_647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_132 p) ec20330_3365_1_19) ec20330_3365_1_345 → @Eq Real (ec20330_3365_1_191 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_132 p) ec20330_3365_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_240 ec20330_3365_1_345) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p (ec20330_3365_1_191 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_132 p) ec20330_3365_1_19) ec20330_3365_1_240 ec20330_3365_1_345 (ec20330_3365_1_644 p)

private theorem ec20330_3365_1_648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_268 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_100 (ec20330_3365_1_268 p) (ec20330_3365_1_384 p) (ec20330_3365_1_642 p)

private theorem ec20330_3365_1_649 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_100 (ec20330_3365_1_384 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_100 (ec20330_3365_1_268 p) (ec20330_3365_1_384 p) (ec20330_3365_1_642 p)

private theorem ec20330_3365_1_650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_268 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_100 (ec20330_3365_1_268 p) (ec20330_3365_1_384 p) (ec20330_3365_1_642 p)

private theorem ec20330_3365_1_651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec20330_3365_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_42 ec20330_3365_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_293 ec20330_3365_1_374) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_530 p (ec20330_3365_1_583 p)

private theorem ec20330_3365_1_652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_293 ec20330_3365_1_374) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_651 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec20330_3365_1_653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_219 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_90) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_90 (ec20330_3365_1_219 p) (ec20330_3365_1_329 p) (ec20330_3365_1_649 p)

private theorem ec20330_3365_1_654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_219 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_90) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_90 (ec20330_3365_1_219 p) (ec20330_3365_1_329 p) (ec20330_3365_1_649 p)

private theorem ec20330_3365_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_90 (ec20330_3365_1_329 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_90 (ec20330_3365_1_219 p) (ec20330_3365_1_329 p) (ec20330_3365_1_649 p)

private theorem ec20330_3365_1_656 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_191 p) (ec20330_3365_1_187 p)) ec20330_3365_1_327 → @Eq Real (ec20330_3365_1_268 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_191 p) (ec20330_3365_1_187 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_235 ec20330_3365_1_327) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p (ec20330_3365_1_268 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_191 p) (ec20330_3365_1_187 p)) ec20330_3365_1_235 ec20330_3365_1_327 (ec20330_3365_1_648 p)

private theorem ec20330_3365_1_657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_54 p) (ec20330_3365_1_129 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_304 ec20330_3365_1_364) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_503 p (ec20330_3365_1_627 p)

private theorem ec20330_3365_1_658 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec20330_3365_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec20330_3365_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_306 ec20330_3365_1_254) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_513 p (ec20330_3365_1_610 p)

private theorem ec20330_3365_1_659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_306 ec20330_3365_1_254) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_658 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec20330_3365_1_660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_51 p) ec20330_3365_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_310 ec20330_3365_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_480 p (ec20330_3365_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_51 p) ec20330_3365_1_19) ec20330_3365_1_310 ec20330_3365_1_363 (ec20330_3365_1_471 p ec20330_3365_1_212 (ec20330_3365_1_129 p) (ec20330_3365_1_465 p) (ec20330_3365_1_469 p)) (ec20330_3365_1_633 p)

private theorem ec20330_3365_1_661 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_310 ec20330_3365_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_660 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec20330_3365_1_121 p) (ec20330_3365_1_25 p) Bool.false (nat_lit 4) (nat_lit 1) (ec20330_3365_1_135 p) ((by decide +kernel))).1 (ec20330_3365_1_447 p))

private theorem ec20330_3365_1_662 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_402) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_402 Bool.false (nat_lit 255) (ec20330_3365_1_652 p)

private theorem ec20330_3365_1_663 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_245 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_74) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_74 (ec20330_3365_1_245 p) (ec20330_3365_1_243 p) (ec20330_3365_1_655 p)

private theorem ec20330_3365_1_664 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_245 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_74) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_74 (ec20330_3365_1_245 p) (ec20330_3365_1_243 p) (ec20330_3365_1_655 p)

private theorem ec20330_3365_1_665 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_74 (ec20330_3365_1_243 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_74 (ec20330_3365_1_245 p) (ec20330_3365_1_243 p) (ec20330_3365_1_655 p)

private theorem ec20330_3365_1_666 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_16) ec20330_3365_1_249 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_219 p) ec20330_3365_1_16)) (Nat.add ec20330_3365_1_234 ec20330_3365_1_249) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_476 p (ec20330_3365_1_219 p) ec20330_3365_1_16 ec20330_3365_1_234 ec20330_3365_1_249 (ec20330_3365_1_653 p)

private theorem ec20330_3365_1_667 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 127743)) ec20330_3365_1_361) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_361 Bool.false (nat_lit 127743) (ec20330_3365_1_659 p)

private theorem ec20330_3365_1_668 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_304 ec20330_3365_1_364) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_657 p ((ec20330_3365_1_149 p).2.2.2.2.2.2.2.2.2.2.1 ((ec20330_3365_1_149 p).1 (ec20330_3365_1_440 p) (ec20330_3365_1_485 p)))

private theorem ec20330_3365_1_669 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (ec20330_3365_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_49) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_49 (ec20330_3365_1_140 p) ec20330_3365_1_200 (ec20330_3365_1_665 p)

private theorem ec20330_3365_1_670 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_140 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_49) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_49 (ec20330_3365_1_140 p) ec20330_3365_1_200 (ec20330_3365_1_665 p)

private theorem ec20330_3365_1_671 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_49 ec20330_3365_1_200 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_49 (ec20330_3365_1_140 p) ec20330_3365_1_200 (ec20330_3365_1_665 p)

private theorem ec20330_3365_1_672 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_399 Bool.false (nat_lit 255) (ec20330_3365_1_661 p)

private theorem ec20330_3365_1_673 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_268 p) ec20330_3365_1_236 → @LT.lt Real Real.instLT (ec20330_3365_1_245 p) (ec20330_3365_1_268 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_231 ec20330_3365_1_236) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_474 p (ec20330_3365_1_245 p) (ec20330_3365_1_268 p) ec20330_3365_1_231 ec20330_3365_1_236 (ec20330_3365_1_664 p)

private theorem ec20330_3365_1_674 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_397) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_397 Bool.false (nat_lit 255) (ec20330_3365_1_668 p)

private theorem ec20330_3365_1_675 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_21) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_21 ec20330_3365_1_82 ec20330_3365_1_170 (ec20330_3365_1_671 p)

private theorem ec20330_3365_1_676 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) ec20330_3365_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_21) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_21 ec20330_3365_1_82 ec20330_3365_1_170 (ec20330_3365_1_671 p)

private theorem ec20330_3365_1_677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_21 ec20330_3365_1_170 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_21 ec20330_3365_1_82 ec20330_3365_1_170 (ec20330_3365_1_671 p)

private theorem ec20330_3365_1_678 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_51 p) ec20330_3365_1_298 → @LE.le Real Real.instLE (ec20330_3365_1_140 p) (ec20330_3365_1_51 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_229 ec20330_3365_1_298) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_477 p (ec20330_3365_1_140 p) (ec20330_3365_1_51 p) ec20330_3365_1_229 ec20330_3365_1_298 (ec20330_3365_1_670 p)

private theorem ec20330_3365_1_679 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_382 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_401 ec20330_3365_1_382) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_401 ec20330_3365_1_382 Bool.false Bool.false (ec20330_3365_1_672 p)

private theorem ec20330_3365_1_680 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p) ec20330_3365_1_0 ec20330_3365_1_88 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_468 p ec20330_3365_1_0 ec20330_3365_1_125 ec20330_3365_1_88 (ec20330_3365_1_677 p)

private theorem ec20330_3365_1_681 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 ec20330_3365_1_0) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p ec20330_3365_1_0 ec20330_3365_1_125 ec20330_3365_1_88 (ec20330_3365_1_677 p)

private theorem ec20330_3365_1_682 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) ec20330_3365_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 ec20330_3365_1_0) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p ec20330_3365_1_0 ec20330_3365_1_125 ec20330_3365_1_88 (ec20330_3365_1_677 p)

private theorem ec20330_3365_1_683 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_50 p) ec20330_3365_1_292 → @LE.le Real Real.instLE ec20330_3365_1_82 (ec20330_3365_1_50 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_225 ec20330_3365_1_292) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_477 p ec20330_3365_1_82 (ec20330_3365_1_50 p) ec20330_3365_1_225 ec20330_3365_1_292 (ec20330_3365_1_675 p)

private theorem ec20330_3365_1_684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_424 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_400 ec20330_3365_1_424) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_400 ec20330_3365_1_424 Bool.false Bool.false (ec20330_3365_1_674 p)

private theorem ec20330_3365_1_685 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) ec20330_3365_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec20330_3365_1_214 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_472 p (nat_lit 1) ec20330_3365_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29046896)) (ec20330_3365_1_680 p)

private theorem ec20330_3365_1_686 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec20330_3365_1_214 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_471 p (nat_lit 1) ec20330_3365_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29046896)) (ec20330_3365_1_680 p)

private theorem ec20330_3365_1_687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec20330_3365_1_125)) (Nat.mul (nat_lit 594) ec20330_3365_1_223) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_483 p ec20330_3365_1_125 ec20330_3365_1_223 (nat_lit 594) (ec20330_3365_1_681 p)

private theorem ec20330_3365_1_688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_13 ec20330_3365_1_279 → @Eq Real ec20330_3365_1_13 ec20330_3365_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_223 ec20330_3365_1_279) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p ec20330_3365_1_125 ec20330_3365_1_13 ec20330_3365_1_223 ec20330_3365_1_279 (ec20330_3365_1_681 p)

private theorem ec20330_3365_1_689 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_50 p) ec20330_3365_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_285 ec20330_3365_1_373) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_545 p (ec20330_3365_1_589 p)

private theorem ec20330_3365_1_690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_125 ec20330_3365_1_222 → @Eq Real ec20330_3365_1_125 ec20330_3365_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_220 ec20330_3365_1_222) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p ec20330_3365_1_45 ec20330_3365_1_125 ec20330_3365_1_220 ec20330_3365_1_222 (ec20330_3365_1_686 p)

private theorem ec20330_3365_1_691 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec20330_3365_1_14) ec20330_3365_1_305 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec20330_3365_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec20330_3365_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_226 ec20330_3365_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_477 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec20330_3365_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec20330_3365_1_14) ec20330_3365_1_226 ec20330_3365_1_305 (ec20330_3365_1_687 p)

private theorem ec20330_3365_1_692 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_285 ec20330_3365_1_373) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_689 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec20330_3365_1_120 p) (ec20330_3365_1_24 p) Bool.false (nat_lit 10) (nat_lit 1) (ec20330_3365_1_115 p) ((by decide +kernel))).1 (ec20330_3365_1_438 p))

private theorem ec20330_3365_1_693 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec20330_3365_1_50 p) (ec20330_3365_1_54 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_291 ec20330_3365_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_535 p (ec20330_3365_1_604 p)

private theorem ec20330_3365_1_694 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_3365_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add (nat_lit 0) ec20330_3365_1_218) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_474 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec20330_3365_1_45 (nat_lit 0) ec20330_3365_1_218 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec20330_3365_1_470 p)) (ec20330_3365_1_685 p)

private theorem ec20330_3365_1_695 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add (nat_lit 0) ec20330_3365_1_218) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_694 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec20330_3365_1_696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_291 ec20330_3365_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_693 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec20330_3365_1_24 p) (ec20330_3365_1_31 p) (ec20330_3365_1_69 p) (ec20330_3365_1_438 p))

private theorem ec20330_3365_1_697 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec20330_3365_1_19 ec20330_3365_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_266 ec20330_3365_1_287) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_588 p (ec20330_3365_1_550 p)

private theorem ec20330_3365_1_698 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_266 ec20330_3365_1_287) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_697 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec20330_3365_1_699 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_396) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_396 Bool.false (nat_lit 255) (ec20330_3365_1_692 p)

private theorem ec20330_3365_1_700 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_139 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_270 ec20330_3365_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_582 p (ec20330_3365_1_561 p)

private theorem ec20330_3365_1_701 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_270 ec20330_3365_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_700 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec20330_3365_1_127 p)).1

private theorem ec20330_3365_1_702 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 2541325)) ec20330_3365_1_221) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_221 Bool.true (nat_lit 2541325) (ec20330_3365_1_695 p)

private theorem ec20330_3365_1_703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 127743)) ec20330_3365_1_352) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_352 Bool.false (nat_lit 127743) (ec20330_3365_1_696 p)

private theorem ec20330_3365_1_704 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 511)) ec20330_3365_1_359) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_359 Bool.false (nat_lit 511) (ec20330_3365_1_698 p)

private theorem ec20330_3365_1_705 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_353) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_353 Bool.false (nat_lit 255) (ec20330_3365_1_701 p)

private theorem ec20330_3365_1_706 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec20330_3365_1_203 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_273 ec20330_3365_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_576 p (ec20330_3365_1_571 p)

private theorem ec20330_3365_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_132 p) (ec20330_3365_1_83 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_264 ec20330_3365_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_594 p (ec20330_3365_1_552 p)

private theorem ec20330_3365_1_708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_273 ec20330_3365_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_706 p (ec20330_3365_1_202 p).1

private theorem ec20330_3365_1_709 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_264 ec20330_3365_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_707 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec20330_3365_1_124 p) (ec20330_3365_1_62 p) (ec20330_3365_1_196 p))

private theorem ec20330_3365_1_710 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_398 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_356 ec20330_3365_1_398) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_356 ec20330_3365_1_398 Bool.false Bool.false (ec20330_3365_1_703 p)

private theorem ec20330_3365_1_711 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_370 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_360 ec20330_3365_1_370) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_360 ec20330_3365_1_370 Bool.false Bool.false (ec20330_3365_1_704 p)

private theorem ec20330_3365_1_712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_38 ec20330_3365_1_15) (Nat.add ec20330_3365_1_287 ec20330_3365_1_261) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_556 p (ec20330_3365_1_596 p)

private theorem ec20330_3365_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_351) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_351 Bool.false (nat_lit 255) (ec20330_3365_1_708 p)

private theorem ec20330_3365_1_714 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_350) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_350 Bool.false (nat_lit 255) (ec20330_3365_1_709 p)

private theorem ec20330_3365_1_715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_357 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_355 ec20330_3365_1_357) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_355 ec20330_3365_1_357 Bool.false Bool.false (ec20330_3365_1_714 p)

private theorem ec20330_3365_1_716 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec20330_3365_1_140 p) (ec20330_3365_1_51 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_229 ec20330_3365_1_298) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_678 p (ec20330_3365_1_517 p)

private theorem ec20330_3365_1_717 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_229 ec20330_3365_1_298) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_716 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec20330_3365_1_131 p) (ec20330_3365_1_25 p) (ec20330_3365_1_146 p) (ec20330_3365_1_445 p))

private theorem ec20330_3365_1_718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_46 ec20330_3365_1_17)) (Nat.add ec20330_3365_1_284 ec20330_3365_1_253) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_555 p (ec20330_3365_1_612 p)

private theorem ec20330_3365_1_719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec20330_3365_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec20330_3365_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_226 ec20330_3365_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_691 p (ec20330_3365_1_507 p)

private theorem ec20330_3365_1_720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_226 ec20330_3365_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_719 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec20330_3365_1_721 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_344) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_344 Bool.false (nat_lit 255) (ec20330_3365_1_717 p)

private theorem ec20330_3365_1_722 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 2990)) ec20330_3365_1_347) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_347 Bool.false (nat_lit 2990) (ec20330_3365_1_720 p)

private theorem ec20330_3365_1_723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) ec20330_3365_1_11 ec20330_3365_1_244 → @Eq Real ec20330_3365_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_46 ec20330_3365_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_349 ec20330_3365_1_244) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_46 ec20330_3365_1_17) ec20330_3365_1_11 ec20330_3365_1_349 ec20330_3365_1_244 (ec20330_3365_1_718 p)

private theorem ec20330_3365_1_724 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_387 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_346 ec20330_3365_1_387) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_346 ec20330_3365_1_387 Bool.false Bool.false (ec20330_3365_1_721 p)

private theorem ec20330_3365_1_725 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_385 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_348 ec20330_3365_1_385) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_348 ec20330_3365_1_385 Bool.false Bool.false (ec20330_3365_1_722 p)

private theorem ec20330_3365_1_726 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_132 p) ec20330_3365_1_19) (Nat.add ec20330_3365_1_263 ec20330_3365_1_267) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_593 p (ec20330_3365_1_586 p)

private theorem ec20330_3365_1_727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_126 p) (ec20330_3365_1_151 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_274 ec20330_3365_1_369) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_569 p (ec20330_3365_1_616 p)

private theorem ec20330_3365_1_728 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec20330_3365_1_82 (ec20330_3365_1_50 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_225 ec20330_3365_1_292) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_683 p (ec20330_3365_1_531 p)

private theorem ec20330_3365_1_729 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_225 ec20330_3365_1_292) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_728 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec20330_3365_1_68 (ec20330_3365_1_24 p) (ec20330_3365_1_84 p) ec20330_3365_1_436)

private theorem ec20330_3365_1_730 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 127743)) ec20330_3365_1_340) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_340 Bool.false (nat_lit 127743) (ec20330_3365_1_729 p)

private theorem ec20330_3365_1_731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_274 ec20330_3365_1_369) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_727 p ((ec20330_3365_1_193 p).2.2.2.2.2.2.1 (ec20330_3365_1_492 p))

private theorem ec20330_3365_1_732 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_394) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_394 Bool.false (nat_lit 255) (ec20330_3365_1_731 p)

private theorem ec20330_3365_1_733 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_377 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_395 ec20330_3365_1_377) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_395 ec20330_3365_1_377 Bool.false Bool.false (ec20330_3365_1_732 p)

private theorem ec20330_3365_1_734 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_187 p) (ec20330_3365_1_150 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_247 ec20330_3365_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_634 p (ec20330_3365_1_579 p)

private theorem ec20330_3365_1_735 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_247 ec20330_3365_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_734 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec20330_3365_1_185 p) (ec20330_3365_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec20330_3365_1_185 p) (ec20330_3365_1_142 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec20330_3365_1_94 (ec20330_3365_1_142 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)))

private theorem ec20330_3365_1_736 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_339) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_339 Bool.false (nat_lit 255) (ec20330_3365_1_735 p)

private theorem ec20330_3365_1_737 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec20330_3365_1_13 ec20330_3365_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_223 ec20330_3365_1_279) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_688 p (ec20330_3365_1_548 p)

private theorem ec20330_3365_1_738 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_223 ec20330_3365_1_279) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_737 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec20330_3365_1_739 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_358 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_341 ec20330_3365_1_358) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_341 ec20330_3365_1_358 Bool.false Bool.false (ec20330_3365_1_736 p)

private theorem ec20330_3365_1_740 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 764671)) ec20330_3365_1_332) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_332 Bool.false (nat_lit 764671) (ec20330_3365_1_738 p)

private theorem ec20330_3365_1_741 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_219 p) (ec20330_3365_1_207 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_271 ec20330_3365_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_577 p (ec20330_3365_1_654 p)

private theorem ec20330_3365_1_742 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_271 ec20330_3365_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_741 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec20330_3365_1_215 p) (ec20330_3365_1_205 p) (ec20330_3365_1_338 p))

private theorem ec20330_3365_1_743 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_381 ec20330_3365_1_403) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_575 p (ec20330_3365_1_662 p)

private theorem ec20330_3365_1_744 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_330) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_330 Bool.false (nat_lit 255) (ec20330_3365_1_742 p)

private theorem ec20330_3365_1_745 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec20330_3365_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec20330_3365_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_260 ec20330_3365_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_607 p (ec20330_3365_1_623 p)

private theorem ec20330_3365_1_746 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_260 ec20330_3365_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_745 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 100))

private theorem ec20330_3365_1_747 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec20330_3365_1_54 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_258 ec20330_3365_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_615 p (ec20330_3365_1_619 p)

private theorem ec20330_3365_1_748 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_258 ec20330_3365_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_747 p (ec20330_3365_1_106 p).2.1

private theorem ec20330_3365_1_749 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_331) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_331 Bool.false (nat_lit 255) (ec20330_3365_1_746 p)

private theorem ec20330_3365_1_750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_333) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_333 Bool.false (nat_lit 255) (ec20330_3365_1_748 p)

private theorem ec20330_3365_1_751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_362 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_336 ec20330_3365_1_362) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_336 ec20330_3365_1_362 Bool.false Bool.false (ec20330_3365_1_749 p)

private theorem ec20330_3365_1_752 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_337 ec20330_3365_1_335) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_337 ec20330_3365_1_335 Bool.false Bool.false (ec20330_3365_1_750 p)

private theorem ec20330_3365_1_753 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_348 ec20330_3365_1_385) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_725 p (ec20330_3365_1_534 p)

private theorem ec20330_3365_1_754 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_413 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_415 ec20330_3365_1_413) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_415 ec20330_3365_1_413 Bool.false Bool.false (ec20330_3365_1_753 p)

private theorem ec20330_3365_1_755 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_191 p) (ec20330_3365_1_187 p)) (Nat.add ec20330_3365_1_239 ec20330_3365_1_246) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_646 p (ec20330_3365_1_632 p)

private theorem ec20330_3365_1_756 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_219 p) ec20330_3365_1_16)) (Nat.add ec20330_3365_1_234 ec20330_3365_1_249) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_666 p (ec20330_3365_1_622 p)

private theorem ec20330_3365_1_757 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_140 p) (ec20330_3365_1_141 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_252 ec20330_3365_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_621 p (ec20330_3365_1_669 p)

private theorem ec20330_3365_1_758 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_252 ec20330_3365_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_757 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec20330_3365_1_131 p) (ec20330_3365_1_128 p) (ec20330_3365_1_66 p))

private theorem ec20330_3365_1_759 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec20330_3365_1_470 p) (ec20330_3365_1_245 p) ec20330_3365_1_232 → @Eq Real (ec20330_3365_1_245 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_219 p) ec20330_3365_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_324 ec20330_3365_1_232) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_473 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_219 p) ec20330_3365_1_16) (ec20330_3365_1_245 p) ec20330_3365_1_324 ec20330_3365_1_232 (ec20330_3365_1_756 p)

private theorem ec20330_3365_1_760 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_318) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_318 Bool.false (nat_lit 255) (ec20330_3365_1_758 p)

private theorem ec20330_3365_1_761 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec20330_3365_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_38 ec20330_3365_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_259 ec20330_3365_1_354) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_603 p (ec20330_3365_1_712 p)

private theorem ec20330_3365_1_762 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_259 ec20330_3365_1_354) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_761 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec20330_3365_1_763 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec20330_3365_1_82 ec20330_3365_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_242 ec20330_3365_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_641 p (ec20330_3365_1_676 p)

private theorem ec20330_3365_1_764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_242 ec20330_3365_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_763 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec20330_3365_1_68 Bool.false (nat_lit 1000000) (nat_lit 1) ec20330_3365_1_35)

private theorem ec20330_3365_1_765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec20330_3365_1_245 p) (ec20330_3365_1_268 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_231 ec20330_3365_1_236) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_673 p (ec20330_3365_1_650 p)

private theorem ec20330_3365_1_766 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_390) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_390 Bool.false (nat_lit 255) (ec20330_3365_1_762 p)

private theorem ec20330_3365_1_767 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 127743)) ec20330_3365_1_314) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_314 Bool.false (nat_lit 127743) (ec20330_3365_1_764 p)

private theorem ec20330_3365_1_768 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_409 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_393 ec20330_3365_1_409) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_393 ec20330_3365_1_409 Bool.false Bool.false (ec20330_3365_1_766 p)

private theorem ec20330_3365_1_769 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_389 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_316 ec20330_3365_1_389) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_316 ec20330_3365_1_389 Bool.false Bool.false (ec20330_3365_1_767 p)

private theorem ec20330_3365_1_770 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_360 ec20330_3365_1_370) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_711 p (ec20330_3365_1_629 p)

private theorem ec20330_3365_1_771 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec20330_3365_1_125 ec20330_3365_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_220 ec20330_3365_1_222) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_690 p (ec20330_3365_1_682 p)

private theorem ec20330_3365_1_772 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_220 ec20330_3365_1_222) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_771 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec20330_3365_1_125 ec20330_3365_1_45 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec20330_3365_1_773 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 2541325)) ec20330_3365_1_311) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_311 Bool.false (nat_lit 2541325) (ec20330_3365_1_772 p)

private theorem ec20330_3365_1_774 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec20330_3365_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec20330_3365_1_46 ec20330_3365_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_349 ec20330_3365_1_244) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_723 p (ec20330_3365_1_639 p)

private theorem ec20330_3365_1_775 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_349 ec20330_3365_1_244) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_774 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec20330_3365_1_776 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_326 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_312 ec20330_3365_1_326) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_312 ec20330_3365_1_326 Bool.false Bool.false (ec20330_3365_1_773 p)

private theorem ec20330_3365_1_777 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 127743)) ec20330_3365_1_388) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_388 Bool.false (nat_lit 127743) (ec20330_3365_1_775 p)

private theorem ec20330_3365_1_778 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_378 ec20330_3365_1_427) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_587 p (ec20330_3365_1_743 p)

private theorem ec20330_3365_1_779 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_191 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_132 p) ec20330_3365_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_240 ec20330_3365_1_345) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_647 p (ec20330_3365_1_726 p)

private theorem ec20330_3365_1_780 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_240 ec20330_3365_1_345) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_779 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec20330_3365_1_188 p) (ec20330_3365_1_122 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec20330_3365_1_113 (ec20330_3365_1_122 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))) ((by decide +kernel))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_62 p) (ec20330_3365_1_124 p) ((ec20330_3365_1_61 p).2.1 (ec20330_3365_1_438 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec20330_3365_1_124 p) (ec20330_3365_1_62 p) (ec20330_3365_1_196 p))))

private theorem ec20330_3365_1_781 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_386) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_386 Bool.false (nat_lit 255) (ec20330_3365_1_780 p)

private theorem ec20330_3365_1_782 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_356 ec20330_3365_1_398) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_710 p (ec20330_3365_1_699 p)

private theorem ec20330_3365_1_783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_419 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_423 ec20330_3365_1_419) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_423 ec20330_3365_1_419 Bool.false Bool.false (ec20330_3365_1_782 p)

private theorem ec20330_3365_1_784 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_367 ec20330_3365_1_342) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_645 p (ec20330_3365_1_730 p)

private theorem ec20330_3365_1_785 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_355 ec20330_3365_1_357) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_715 p (ec20330_3365_1_705 p)

private theorem ec20330_3365_1_786 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_372 ec20330_3365_1_334) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_628 p (ec20330_3365_1_740 p)

private theorem ec20330_3365_1_787 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_412 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_410 ec20330_3365_1_412) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_410 ec20330_3365_1_412 Bool.false Bool.false (ec20330_3365_1_785 p)

private theorem ec20330_3365_1_788 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_439 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_408 ec20330_3365_1_439) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_408 ec20330_3365_1_439 Bool.false Bool.false (ec20330_3365_1_786 p)

private theorem ec20330_3365_1_789 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_336 ec20330_3365_1_362) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_751 p (ec20330_3365_1_667 p)

private theorem ec20330_3365_1_790 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_433 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_407 ec20330_3365_1_433) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_407 ec20330_3365_1_433 Bool.false Bool.false (ec20330_3365_1_789 p)

private theorem ec20330_3365_1_791 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_341 ec20330_3365_1_358) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_739 p (ec20330_3365_1_713 p)

private theorem ec20330_3365_1_792 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_268 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_191 p) (ec20330_3365_1_187 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_235 ec20330_3365_1_327) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_656 p (ec20330_3365_1_755 p)

private theorem ec20330_3365_1_793 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec20330_3365_1_245 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_3365_1_219 p) ec20330_3365_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_324 ec20330_3365_1_232) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_759 p (ec20330_3365_1_663 p)

private theorem ec20330_3365_1_794 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_324 ec20330_3365_1_232) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_793 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec20330_3365_1_241 p) (ec20330_3365_1_213 p) Bool.false (nat_lit 1) (nat_lit 100) (ec20330_3365_1_256 p) ((by decide +kernel))).1 (ec20330_3365_1_493 p))

private theorem ec20330_3365_1_795 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.mul (Nat.succ (nat_lit 255)) ec20330_3365_1_375) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_481 p ec20330_3365_1_375 Bool.false (nat_lit 255) (ec20330_3365_1_794 p)

private theorem ec20330_3365_1_796 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_337 ec20330_3365_1_335) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_752 p (ec20330_3365_1_744 p)

private theorem ec20330_3365_1_797 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_406 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_404 ec20330_3365_1_406) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_404 ec20330_3365_1_406 Bool.false Bool.false (ec20330_3365_1_796 p)

private theorem ec20330_3365_1_798 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_346 ec20330_3365_1_387) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_724 p (ec20330_3365_1_781 p)

private theorem ec20330_3365_1_799 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_312 ec20330_3365_1_326) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_776 p (ec20330_3365_1_760 p)

private theorem ec20330_3365_1_800 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_316 ec20330_3365_1_389) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_769 p (ec20330_3365_1_777 p)

private theorem ec20330_3365_1_801 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_393 ec20330_3365_1_409) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_768 p (ec20330_3365_1_784 p)

private theorem ec20330_3365_1_802 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_395 ec20330_3365_1_377) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_733 p (ec20330_3365_1_795 p)

private theorem ec20330_3365_1_803 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_410 ec20330_3365_1_412) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_787 p (ec20330_3365_1_770 p)

private theorem ec20330_3365_1_804 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_454 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_441 ec20330_3365_1_454) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_441 ec20330_3365_1_454 Bool.false Bool.false (ec20330_3365_1_803 p)

private theorem ec20330_3365_1_805 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_408 ec20330_3365_1_439) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_788 p (ec20330_3365_1_778 p)

private theorem ec20330_3365_1_806 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_400 ec20330_3365_1_424) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_684 p (ec20330_3365_1_802 p)

private theorem ec20330_3365_1_807 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_415 ec20330_3365_1_413) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_754 p (ec20330_3365_1_800 p)

private theorem ec20330_3365_1_808 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_451 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_443 ec20330_3365_1_451) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_443 ec20330_3365_1_451 Bool.false Bool.false (ec20330_3365_1_807 p)

private theorem ec20330_3365_1_809 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_423 ec20330_3365_1_419) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_783 p (ec20330_3365_1_798 p)

private theorem ec20330_3365_1_810 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_460 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_448 ec20330_3365_1_460) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_448 ec20330_3365_1_460 Bool.false Bool.false (ec20330_3365_1_809 p)

private theorem ec20330_3365_1_811 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_404 ec20330_3365_1_406) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_797 p (ec20330_3365_1_791 p)

private theorem ec20330_3365_1_812 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_407 ec20330_3365_1_433) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_790 p (ec20330_3365_1_801 p)

private theorem ec20330_3365_1_813 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_441 ec20330_3365_1_454) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_804 p (ec20330_3365_1_805 p)

private theorem ec20330_3365_1_814 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_443 ec20330_3365_1_451) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_808 p (ec20330_3365_1_812 p)

private theorem ec20330_3365_1_815 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) ec20330_3365_1_489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec20330_3365_1_470 p) (Nat.add ec20330_3365_1_484 ec20330_3365_1_489) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_478 p ec20330_3365_1_484 ec20330_3365_1_489 Bool.false Bool.false (ec20330_3365_1_814 p)

private theorem ec20330_3365_1_816 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec20330_3365_1_265 p) (ec20330_3365_1_238 p)) → @LT.lt Real Real.instLT (ec20330_3365_1_238 p) (ec20330_3365_1_265 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec20330_3365_1_265 p) (ec20330_3365_1_238 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec20330_3365_1_265 p) (ec20330_3365_1_238 p) h

private theorem ec20330_3365_1_817 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec20330_3365_1_265 p) (ec20330_3365_1_238 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec20330_3365_1_265 p) (ec20330_3365_1_238 p))) ↦ ec20330_3365_1_499 p (ec20330_3365_1_502 p (ec20330_3365_1_478 p ec20330_3365_1_456 ec20330_3365_1_486 Bool.true Bool.false (ec20330_3365_1_478 p ec20330_3365_1_421 ec20330_3365_1_434 Bool.true Bool.false (ec20330_3365_1_478 p ec20330_3365_1_371 ec20330_3365_1_392 Bool.true Bool.false (ec20330_3365_1_478 p ec20330_3365_1_317 ec20330_3365_1_228 Bool.true Bool.true (ec20330_3365_1_481 p ec20330_3365_1_313 Bool.true (nat_lit 255) (ec20330_3365_1_765 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec20330_3365_1_241 p) (ec20330_3365_1_265 p) (ec20330_3365_1_816 p h) (ec20330_3365_1_498 p)))) (ec20330_3365_1_702 p)) (ec20330_3365_1_799 p)) (ec20330_3365_1_811 p)) (ec20330_3365_1_813 p)) (ec20330_3365_1_815 p (ec20330_3365_1_810 p (ec20330_3365_1_478 p ec20330_3365_1_426 ec20330_3365_1_444 Bool.false Bool.false (ec20330_3365_1_679 p (ec20330_3365_1_481 p ec20330_3365_1_379 Bool.false (nat_lit 255) (ec20330_3365_1_792 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec20330_3365_1_188 p) (ec20330_3365_1_194 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_241 p) (ec20330_3365_1_265 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p) ec20330_3365_1_158 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_241 p) (nat_lit 0) ec20330_3365_1_58 (ec20330_3365_1_323 p) (ec20330_3365_1_432 p) (nat_lit 99) ((by decide +kernel)) Bool.false (ec20330_3365_1_343 p Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_3365_1_322 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_215 p) (nat_lit 0) ec20330_3365_1_70 (ec20330_3365_1_325 p) (ec20330_3365_1_418 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_205 p) (ec20330_3365_1_215 p) ((ec20330_3365_1_204 p).2.2.1 ((ec20330_3365_1_193 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p) ec20330_3365_1_165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_120 p) (nat_lit 0) ec20330_3365_1_52 (ec20330_3365_1_183 p) (ec20330_3365_1_328 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec20330_3365_1_227 p Bool.false Bool.false (ec20330_3365_1_199 p Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec20330_3365_1_176 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec20330_3365_1_24 p) (nat_lit 0) ec20330_3365_1_78 (ec20330_3365_1_184 p) (ec20330_3365_1_281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)).1)) (ec20330_3365_1_416 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec20330_3365_1_133 p)).1)) (ec20330_3365_1_391 p))) (ec20330_3365_1_467 p))) (ec20330_3365_1_816 p h)))))) (ec20330_3365_1_806 p))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Subdivide the three intervals determined by the two output times. -/
lemma Frame.exists_grid_q846_oai (c : Frame p) : Nonempty (Grid c) := by
  have hL : L p ≤ c.openTime := by linarith only [rates_q846 p, c.output_times_q846]
  have hH : c.closeTime ≤ H p := by linarith only [rates_q846 p, c.output_times_q846]
  obtain ⟨f, fm, f0, f1, f2, f3, hf⟩ := interpolate hL c.output_times_q846.2.1.le hH
  let N : ℕ := p.m ^ 2
  have hN : 0 < (N : ℝ) := by exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast
    (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (nat_lit 0)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (nat_lit 0)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat
    (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat
    (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat
    (nat_lit 500))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))
    (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (Nat.mul
    (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1)
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real
    (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (nat_lit 0)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real
    (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) h)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))))) ((by decide +kernel)))
  refine ⟨⟨3 * N, ?_, fun i ↦ f ((i.val : ℝ) / N), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec20330_2932_1_680 p) (ec20330_2932_1_365 p)) (ec20330_2932_1_1291 p))
  · intro i j hij
    apply fm
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hN.le
  · simpa
  · simpa [hN.ne']
  · intro i
    refine (hf _ _ (by gcongr; exact Nat.le_succ _)).trans ?_
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
      add_div, add_sub_cancel_left]
    have hspan : H p - L p = 4 * ρ p := by rw [H, L]; ring
    rw [hspan]
    exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec20330_3365_1_265 p) (ec20330_3365_1_238 p)) (ec20330_3365_1_817 p))
  · exact ⟨⟨N, by omega⟩, by simpa [hN.ne']⟩
  · exact ⟨⟨2 * N, by omega⟩, by simpa [hN.ne']⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.exists_grid_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.exists_grid_q846_oai
