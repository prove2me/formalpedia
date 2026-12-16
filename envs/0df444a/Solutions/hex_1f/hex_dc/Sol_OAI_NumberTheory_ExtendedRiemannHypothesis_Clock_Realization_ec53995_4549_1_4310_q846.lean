-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4310_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:19:34.621715+00:00
-- url     : https://prove2.me/submissions/650f98c0-7069-4307-ae84-95747a47955d

import Lean
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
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

section Natural
variable (m n : ℕ)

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec53995_1246_1_169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_1246_1_7 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1246_1_16 ec53995_1246_1_5) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_112 ec53995_1246_1_80) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_149 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1246_1_16 ec53995_1246_1_5) ec53995_1246_1_7 ec53995_1246_1_112 ec53995_1246_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_1246_1_142 p) ec53995_1246_1_16 ec53995_1246_1_5 ec53995_1246_1_83 ec53995_1246_1_85 (ec53995_1246_1_146 p ec53995_1246_1_6 ec53995_1246_1_81 (nat_lit 6) (ec53995_1246_1_140 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p))) (ec53995_1246_1_140 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p))) (ec53995_1246_1_144 p ec53995_1246_1_37 ec53995_1246_1_7 (ec53995_1246_1_123 p) (ec53995_1246_1_159 p))

private theorem ec53995_1246_1_170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_112 ec53995_1246_1_80) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_169 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec53995_1246_1_171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_70 ec53995_1246_1_74) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_148 p ec53995_1246_1_31 (ec53995_1246_1_23 p) ec53995_1246_1_70 ec53995_1246_1_74 (ec53995_1246_1_140 p ec53995_1246_1_20 ec53995_1246_1_31 (ec53995_1246_1_94 p) (ec53995_1246_1_163 p)) (ec53995_1246_1_144 p ec53995_1246_1_29 (ec53995_1246_1_23 p) (ec53995_1246_1_103 p) (ec53995_1246_1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_1246_1_26 (ec53995_1246_1_13 p) (ec53995_1246_1_32 p) ec53995_1246_1_154)

private theorem ec53995_1246_1_175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ (nat_lit 838860543)) ec53995_1246_1_99) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_147 p ec53995_1246_1_99 Bool.false (nat_lit 838860543) (ec53995_1246_1_171 p)

private theorem ec53995_1246_1_188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_110 ec53995_1246_1_117) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_110 ec53995_1246_1_117 Bool.false Bool.false (ec53995_1246_1_147 p ec53995_1246_1_108 Bool.false (nat_lit 5033163263) (ec53995_1246_1_149 p ec53995_1246_1_42 ec53995_1246_1_6 ec53995_1246_1_76 ec53995_1246_1_82 (ec53995_1246_1_161 p) (ec53995_1246_1_144 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec53995_1246_1_147 p ec53995_1246_1_115 Bool.false (nat_lit 838860543) (ec53995_1246_1_149 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53995_1246_1_8) ec53995_1246_1_5 ec53995_1246_1_88 ec53995_1246_1_84 (ec53995_1246_1_146 p ec53995_1246_1_8 ec53995_1246_1_86 (nat_lit 6) (ec53995_1246_1_140 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p))) (ec53995_1246_1_144 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))))

private theorem ec53995_1246_1_191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_114 ec53995_1246_1_101) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_114 ec53995_1246_1_101 Bool.false Bool.false (ec53995_1246_1_147 p ec53995_1246_1_113 Bool.false (nat_lit 19660793) (ec53995_1246_1_148 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_1246_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53995_1246_1_8) ec53995_1246_1_78 ec53995_1246_1_90 (ec53995_1246_1_146 p ec53995_1246_1_42 ec53995_1246_1_76 (nat_lit 594) (ec53995_1246_1_161 p)) (ec53995_1246_1_150 p ec53995_1246_1_8 ec53995_1246_1_87 (nat_lit 256) (ec53995_1246_1_144 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)) (ec53995_1246_1_175 p)

variable (η : ℝ) {C : Type}

variable {η}

variable (η)

variable {η}

private theorem ec53995_4549_1_63 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53995_4549_1_77 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53995_4549_1_63 (nat_lit 0)

private theorem ec53995_4549_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_4549_1_89) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_4549_1_89 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4549_1_89

private theorem ec53995_4549_1_158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_4549_1_112 p)

private theorem ec53995_4549_1_183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53995_4549_1_90 p)

private theorem ec53995_4549_1_218 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec53995_4549_1_225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec53995_4549_1_235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec53995_4549_1_110)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec53995_4549_1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec53995_4549_1_110

private theorem ec53995_4549_1_284 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4549_1_162) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_162 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec53995_4549_1_162

private theorem ec53995_4549_1_288 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4549_1_162) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec53995_4549_1_162

private theorem ec53995_4549_1_301 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4549_1_162) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec53995_4549_1_162 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec53995_4549_1_162

private theorem ec53995_4549_1_319 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4549_1_162), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 s ec53995_4549_1_162 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec53995_4549_1_162

private theorem ec53995_4549_1_324 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4549_1_162) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_162 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec53995_4549_1_162

private theorem ec53995_4549_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_4549_1_89) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_4549_1_89 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec53995_4549_1_432 :
    @LE.le Real Real.instLE ec53995_4549_1_222 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53995_4549_1_222 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53995_4549_1_437 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec53995_4549_1_442 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec53995_4549_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_110 ((by decide +kernel))).2

private theorem ec53995_4549_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_98 ((by decide +kernel))).2

private theorem ec53995_4549_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_108)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_108)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_108) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_108 ((by decide +kernel))).2

private theorem ec53995_4549_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_532 p).2.1

private theorem ec53995_4549_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_108)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_534 p).2.1

private theorem ec53995_4549_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_533 p).2.1

private theorem ec53995_4549_1_576 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_555 p C f) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_555 p C f) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53995_4549_1_555 p C f)

private theorem ec53995_4549_1_590 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_4549_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53995_4549_1_214 Bool.false (nat_lit 1000000) (nat_lit 1) ec53995_4549_1_128

private theorem ec53995_4549_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53995_4549_1_594 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53995_4549_1_594 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1

private theorem ec53995_4549_1_750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LE.le Real Real.instLE (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_632 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_632 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_183 p (ec53995_4549_1_632 p)

private theorem ec53995_4549_1_781 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 ec53995_4549_1_71 ec53995_4549_1_669 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669

private theorem ec53995_4549_1_788 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669

private theorem ec53995_4549_1_798 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669

private theorem ec53995_4549_1_812 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_630 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_630 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_630 p) → @LE.le Real Real.instLE (ec53995_4549_1_630 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_4549_1_630 p) ec53995_4549_1_76 ((by decide +kernel))).2

private theorem ec53995_4549_1_836 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_630 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_812 p).2.1

private theorem ec53995_4549_1_861 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (b : Real), (@LE.le Real Real.instLE (ec53995_4549_1_838 p) b → False) → @LT.lt Real Real.instLT b (ec53995_4549_1_838 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_4549_1_838 p)

private theorem ec53995_4549_1_948 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 ec53995_4549_1_186 ec53995_4549_1_797 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797

private theorem ec53995_4549_1_950 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_4549_1_838 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_4549_1_838 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 17) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53995_4549_1_838 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 17) y) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_77 (nat_lit 17) (ec53995_4549_1_838 p)

private theorem ec53995_4549_1_954 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797

private theorem ec53995_4549_1_957 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797

private theorem ec53995_4549_1_960 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797

private theorem ec53995_4549_1_961 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_945 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_945 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_945

private theorem ec53995_4549_1_964 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_945 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_945 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_945

private theorem ec53995_4549_1_972 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_945 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_945 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_945

private theorem ec53995_4549_1_1029 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905

private theorem ec53995_4549_1_1030 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905

private theorem ec53995_4549_1_1036 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905 ec53995_4549_1_111 ec53995_4549_1_905 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905

private theorem ec53995_4549_1_1050 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1038 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1038 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_1038

private theorem ec53995_4549_1_1052 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1038 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1038 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_1038

private theorem ec53995_4549_1_1064 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_162 d) :=
  ec53995_4549_1_324 ec53995_4549_1_899

private theorem ec53995_4549_1_1065 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 ec53995_4549_1_162 ec53995_4549_1_899 :=
  ec53995_4549_1_319 ec53995_4549_1_899

private theorem ec53995_4549_1_1071 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_162 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_284 (ec53995_4549_1_882 p)

private theorem ec53995_4549_1_1073 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_162 d) :=
  ec53995_4549_1_284 ec53995_4549_1_899

private theorem ec53995_4549_1_1074 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) ec53995_4549_1_162 (ec53995_4549_1_882 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_319 (ec53995_4549_1_882 p)

private theorem ec53995_4549_1_1077 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_288 (ec53995_4549_1_882 p)

private theorem ec53995_4549_1_1078 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_162 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_324 (ec53995_4549_1_882 p)

private theorem ec53995_4549_1_1079 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 d t :=
  ec53995_4549_1_288 ec53995_4549_1_899

private theorem ec53995_4549_1_1086 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1069 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1069 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_1069

private theorem ec53995_4549_1_1094 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1069 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1069 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_1069

private theorem ec53995_4549_1_1097 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1068 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1068 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_1068 p)

private theorem ec53995_4549_1_1098 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1068 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1068 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_1068 p)

private theorem ec53995_4549_1_1144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_162 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_324 (ec53995_4549_1_946 p)

private theorem ec53995_4549_1_1154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_288 (ec53995_4549_1_946 p)

private theorem ec53995_4549_1_1161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) ec53995_4549_1_162 (ec53995_4549_1_946 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_319 (ec53995_4549_1_946 p)

private theorem ec53995_4549_1_1162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_162 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_284 (ec53995_4549_1_946 p)

private theorem ec53995_4549_1_1165 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_1143 p)

private theorem ec53995_4549_1_1167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1143 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_1143 p)

private theorem ec53995_4549_1_1238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_635 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_637 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53995_4549_1_635 p) (ec53995_4549_1_637 p) (ec53995_4549_1_235 p)

private theorem ec53995_4549_1_1242 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_326 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037

private theorem ec53995_4549_1_1249 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037

private theorem ec53995_4549_1_1261 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 ec53995_4549_1_326 ec53995_4549_1_1037 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037

private theorem ec53995_4549_1_1271 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_326 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037

private theorem ec53995_4549_1_1272 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_1245

private theorem ec53995_4549_1_1273 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_1245

private theorem ec53995_4549_1_1274 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_1245

private theorem ec53995_4549_1_1275 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_1245

private theorem ec53995_4549_1_1280 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_1245

private theorem ec53995_4549_1_1282 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120

private theorem ec53995_4549_1_1283 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 ec53995_4549_1_163 ec53995_4549_1_1114 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114

private theorem ec53995_4549_1_1287 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_171 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120

private theorem ec53995_4549_1_1299 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 ec53995_4549_1_171 ec53995_4549_1_1120 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120

private theorem ec53995_4549_1_1305 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_171 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120

private theorem ec53995_4549_1_1306 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114

private theorem ec53995_4549_1_1307 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114

private theorem ec53995_4549_1_1311 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114

private theorem ec53995_4549_1_1315 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1313 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1313 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_1313

private theorem ec53995_4549_1_1317 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1291 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1291 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_1291

private theorem ec53995_4549_1_1318 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1313 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1313 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_1313

private theorem ec53995_4549_1_1319 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1313 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1313 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_1313

private theorem ec53995_4549_1_1320 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1291 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1291 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_1291

private theorem ec53995_4549_1_1385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) ec53995_4549_1_180 (ec53995_4549_1_1234 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p)

private theorem ec53995_4549_1_1387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_180 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p)

private theorem ec53995_4549_1_1398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p)

private theorem ec53995_4549_1_1402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_180 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p)

private theorem ec53995_4549_1_1405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_1394 p)

private theorem ec53995_4549_1_1407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1394 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_1394 p)

private theorem ec53995_4549_1_1410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_1394 p)

private theorem ec53995_4549_1_1492 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_146) ec53995_4549_1_422 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4549_1_146)) (Nat.mul n ec53995_4549_1_422) :=
  ec53995_4549_1_1272 ec53995_4549_1_146 ec53995_4549_1_422

private theorem ec53995_4549_1_1561 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 ec53995_4549_1_51 ec53995_4549_1_377 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 ec53995_4549_1_51 ec53995_4549_1_214 ec53995_4549_1_377 ec53995_4549_1_781

private theorem ec53995_4549_1_1596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1583 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4549_1_1583 p C f)

private theorem ec53995_4549_1_1646 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) ec53995_4549_1_164 (ec53995_4549_1_1582 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p)

private theorem ec53995_4549_1_1650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 705336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 705336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 705336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_164 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p)

private theorem ec53995_4549_1_1651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 705336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 705336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 705336) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p)

private theorem ec53995_4549_1_1653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 705336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 705336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 705336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_164 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p)

private theorem ec53995_4549_1_1655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1645 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1645 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_1645 p)

private theorem ec53995_4549_1_1657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1645 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1645 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_1645 p)

private theorem ec53995_4549_1_1659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_1645 p)

private theorem ec53995_4549_1_1727 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 ec53995_4549_1_73 ec53995_4549_1_609 :=
  ec53995_4549_1_954 ec53995_4549_1_73 ec53995_4549_1_64 ec53995_4549_1_609 ec53995_4549_1_948

private theorem ec53995_4549_1_1751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) ec53995_4549_1_262 (ec53995_4549_1_1691 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)

private theorem ec53995_4549_1_1752 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3687960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3687960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3687960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_262 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)

private theorem ec53995_4549_1_1755 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3687960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3687960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3687960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_262 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)

private theorem ec53995_4549_1_1757 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3687960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3687960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3687960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)

private theorem ec53995_4549_1_1759 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1756 p)

private theorem ec53995_4549_1_1760 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_1756 p)

private theorem ec53995_4549_1_1761 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1756 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1756 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_1756 p)

private theorem ec53995_4549_1_1764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1756 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1756 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1756 p)

private theorem ec53995_4549_1_1765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1756 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1756 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_1756 p)

private theorem ec53995_4549_1_1800 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905 ec53995_4549_1_60 ec53995_4549_1_398 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905 ec53995_4549_1_60 ec53995_4549_1_620 ec53995_4549_1_398 ec53995_4549_1_1036

private theorem ec53995_4549_1_1816 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) ec53995_4549_1_80 (ec53995_4549_1_658 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1077 p ec53995_4549_1_80 (ec53995_4549_1_169 p) (ec53995_4549_1_658 p) (ec53995_4549_1_1074 p)

private theorem ec53995_4549_1_1818 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 ec53995_4549_1_80 ec53995_4549_1_710 :=
  ec53995_4549_1_1079 ec53995_4549_1_80 ec53995_4549_1_66 ec53995_4549_1_710 ec53995_4549_1_1065

private theorem ec53995_4549_1_1855 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) ec53995_4549_1_80 ec53995_4549_1_710 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1154 p ec53995_4549_1_80 (ec53995_4549_1_208 p) ec53995_4549_1_710 (ec53995_4549_1_1161 p)

private theorem ec53995_4549_1_1906 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 ec53995_4549_1_197 ec53995_4549_1_795 :=
  ec53995_4549_1_1249 ec53995_4549_1_197 ec53995_4549_1_66 ec53995_4549_1_795 ec53995_4549_1_1261

private theorem ec53995_4549_1_1939 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 ec53995_4549_1_97 ec53995_4549_1_904 :=
  ec53995_4549_1_1282 ec53995_4549_1_97 ec53995_4549_1_64 ec53995_4549_1_904 ec53995_4549_1_1299

private theorem ec53995_4549_1_1941 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 ec53995_4549_1_94 ec53995_4549_1_886 :=
  ec53995_4549_1_1306 ec53995_4549_1_94 ec53995_4549_1_67 ec53995_4549_1_886 ec53995_4549_1_1283

private theorem ec53995_4549_1_1955 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 ec53995_4549_1_31 ec53995_4549_1_404 :=
  ec53995_4549_1_954 ec53995_4549_1_31 ec53995_4549_1_68 ec53995_4549_1_404 ec53995_4549_1_1727

private theorem ec53995_4549_1_1962 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53995_4549_1_1426 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000) (ec53995_4549_1_937 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53995_4549_1_1426 p) (ec53995_4549_1_937 p) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53995_4549_1_586 (ec53995_4549_1_937 p) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000)))

private theorem ec53995_4549_1_1979 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) ec53995_4549_1_74 (ec53995_4549_1_955 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1398 p ec53995_4549_1_74 (ec53995_4549_1_169 p) (ec53995_4549_1_955 p) (ec53995_4549_1_1385 p)

private theorem ec53995_4549_1_2007 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) ec53995_4549_1_0 ec53995_4549_1_358 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1077 p ec53995_4549_1_0 (ec53995_4549_1_208 p) ec53995_4549_1_358 (ec53995_4549_1_1816 p)

private theorem ec53995_4549_1_2014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 ec53995_4549_1_0 ec53995_4549_1_358 :=
  ec53995_4549_1_1079 ec53995_4549_1_0 ec53995_4549_1_338 ec53995_4549_1_358 ec53995_4549_1_1818

private theorem ec53995_4549_1_2045 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) ec53995_4549_1_0 ec53995_4549_1_358 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1154 p ec53995_4549_1_0 ec53995_4549_1_338 ec53995_4549_1_358 (ec53995_4549_1_1855 p)

private theorem ec53995_4549_1_2082 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 ec53995_4549_1_82 ec53995_4549_1_610 :=
  ec53995_4549_1_1249 ec53995_4549_1_82 ec53995_4549_1_67 ec53995_4549_1_610 ec53995_4549_1_1906

private theorem ec53995_4549_1_2106 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 ec53995_4549_1_45 ec53995_4549_1_420 :=
  ec53995_4549_1_1282 ec53995_4549_1_45 ec53995_4549_1_620 ec53995_4549_1_420 ec53995_4549_1_1939

private theorem ec53995_4549_1_2107 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 ec53995_4549_1_26 ec53995_4549_1_393 :=
  ec53995_4549_1_1306 ec53995_4549_1_26 ec53995_4549_1_620 ec53995_4549_1_393 ec53995_4549_1_1941

private theorem ec53995_4549_1_2134 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) ec53995_4549_1_17 ec53995_4549_1_395 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1398 p ec53995_4549_1_17 (ec53995_4549_1_667 p) ec53995_4549_1_395 (ec53995_4549_1_1979 p)

private theorem ec53995_4549_1_2136 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) ec53995_4549_1_84 (ec53995_4549_1_1296 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1651 p ec53995_4549_1_84 (ec53995_4549_1_667 p) (ec53995_4549_1_1296 p) (ec53995_4549_1_1646 p)

private theorem ec53995_4549_1_2153 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 ec53995_4549_1_16 ec53995_4549_1_353 :=
  ec53995_4549_1_1249 ec53995_4549_1_16 ec53995_4549_1_68 ec53995_4549_1_353 ec53995_4549_1_2082

private theorem ec53995_4549_1_2160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) ec53995_4549_1_193 ec53995_4549_1_1206 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1757 p ec53995_4549_1_193 (ec53995_4549_1_965 p) ec53995_4549_1_1206 (ec53995_4549_1_1751 p)

private theorem ec53995_4549_1_2199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_326 (nat_lit 1)) :=
  ec53995_4549_1_1242 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53995_4549_1_2153

private theorem ec53995_4549_1_2233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) ec53995_4549_1_49 ec53995_4549_1_366 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1651 p ec53995_4549_1_49 (ec53995_4549_1_965 p) ec53995_4549_1_366 (ec53995_4549_1_2136 p)

private theorem ec53995_4549_1_2271 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) ec53995_4549_1_72 ec53995_4549_1_675 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1757 p ec53995_4549_1_72 ec53995_4549_1_620 ec53995_4549_1_675 (ec53995_4549_1_2160 p)

private theorem ec53995_4549_1_2337 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 97590564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 97590564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 97590564) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_824 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)

private theorem ec53995_4549_1_2338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 97590564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 97590564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 97590564) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)

private theorem ec53995_4549_1_2339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 97590564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 97590564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 97590564) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_824 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)

private theorem ec53995_4549_1_2341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_824 (ec53995_4549_1_2321 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)

private theorem ec53995_4549_1_2342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_2340 p)

private theorem ec53995_4549_1_2343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4549_1_2340 p)

private theorem ec53995_4549_1_2344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_2340 p)

private theorem ec53995_4549_1_2345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_2340 p)

private theorem ec53995_4549_1_2346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_2340 p)

private theorem ec53995_4549_1_2347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_2340 p)

private theorem ec53995_4549_1_2348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4549_1_2340 p)

private theorem ec53995_4549_1_2349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_2340 p)

private theorem ec53995_4549_1_2350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_2340 p)

private theorem ec53995_4549_1_2364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) ec53995_4549_1_30 ec53995_4549_1_390 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1757 p ec53995_4549_1_30 ec53995_4549_1_222 ec53995_4549_1_390 (ec53995_4549_1_2271 p)

private theorem ec53995_4549_1_2372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) ec53995_4549_1_620 ec53995_4549_1_935 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4549_1_620) (Nat.mul n ec53995_4549_1_935) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2350 p ec53995_4549_1_620 ec53995_4549_1_935

private theorem ec53995_4549_1_2373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_169 p)) ec53995_4549_1_1421 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec53995_4549_1_169 p))) (Nat.mul n ec53995_4549_1_1421) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2346 p (ec53995_4549_1_169 p) ec53995_4549_1_1421

private theorem ec53995_4549_1_2391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1418 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_576 p C f (ec53995_4549_1_1426 p) (ec53995_4549_1_966 p) (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1418 p C f) (ec53995_4549_1_1596 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec53995_4549_1_555 p C f) (nat_lit 10000) (ec53995_4549_1_937 p) (ec53995_4549_1_1393 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4549_1_1393 p C f))) (ec53995_4549_1_1962 p)

private theorem ec53995_4549_1_2394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)) ec53995_4549_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_262 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1752 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3687960)) (ec53995_4549_1_2364 p)

private theorem ec53995_4549_1_2411 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_214 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 (Nat.add ec53995_4549_1_428 ec53995_4549_1_587) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_214 (nat_lit 0) (ec53995_4549_1_129 ec53995_4549_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_4549_1_787) (ec53995_4549_1_788 ec53995_4549_1_51 ec53995_4549_1_214 ec53995_4549_1_377 ec53995_4549_1_781) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_787 ec53995_4549_1_428 ec53995_4549_1_587 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_787 ec53995_4549_1_311 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_787 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_4549_1_787) (ec53995_4549_1_798 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4549_1_1561) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_787 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_4549_1_146) ec53995_4549_1_214 ec53995_4549_1_300 ec53995_4549_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_787 ec53995_4549_1_146 ec53995_4549_1_207 (nat_lit 1000000) (ec53995_4549_1_788 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4549_1_1561)) (ec53995_4549_1_798 ec53995_4549_1_51 ec53995_4549_1_214 ec53995_4549_1_377 ec53995_4549_1_781) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_4549_1_214 ec53995_4549_1_146 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_4549_1_128)))

private theorem ec53995_4549_1_2418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_4549_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_100 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_4549_1_214 (ec53995_4549_1_100 p) (ec53995_4549_1_343 p) ec53995_4549_1_2411

private theorem ec53995_4549_1_2419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_100 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_214 (ec53995_4549_1_100 p) ec53995_4549_1_2411 (ec53995_4549_1_343 p)

private theorem ec53995_4549_1_2423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_100 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_4549_1_100 p) (ec53995_4549_1_112 p) (ec53995_4549_1_225 p) (ec53995_4549_1_2419 p)

private theorem ec53995_4549_1_2424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_112 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_100 p) (ec53995_4549_1_112 p) (ec53995_4549_1_2419 p) (ec53995_4549_1_225 p)

private theorem ec53995_4549_1_2431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_812 p).1 ((ec53995_4549_1_534 p).1 (ec53995_4549_1_2424 p))

private theorem ec53995_4549_1_2468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_635 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_637 p) (ec53995_4549_1_635 p) ((ec53995_4549_1_532 p).1 (ec53995_4549_1_2424 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4549_1_635 p) (ec53995_4549_1_637 p) (ec53995_4549_1_235 p))

private theorem ec53995_4549_1_2472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1782 p C f) (ec53995_4549_1_1854 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_576 p C f (ec53995_4549_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_634 p) (ec53995_4549_1_1426 p)) (ec53995_4549_1_1782 p C f) (ec53995_4549_1_1854 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4549_1_1782 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec53995_4549_1_555 p C f) (ec53995_4549_1_634 p) (ec53995_4549_1_1426 p) (ec53995_4549_1_1067 p C f) (ec53995_4549_1_1583 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4549_1_1067 p C f)) (ec53995_4549_1_1596 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53995_4549_1_634 p) (ec53995_4549_1_1426 p))

private theorem ec53995_4549_1_2475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_90 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_635 p) (ec53995_4549_1_90 p) (ec53995_4549_1_2468 p) (ec53995_4549_1_707 p)

private theorem ec53995_4549_1_2476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_635 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_4549_1_635 p) (ec53995_4549_1_90 p) (ec53995_4549_1_707 p) (ec53995_4549_1_2468 p)

private theorem ec53995_4549_1_2479 :
    @LT.lt Real Real.instLT ec53995_4549_1_643 ec53995_4549_1_242 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905 (Nat.add ec53995_4549_1_399 ec53995_4549_1_278) ec53995_4549_1_643 ec53995_4549_1_242 (Nat.mul (nat_lit 10) ec53995_4549_1_303) (Nat.mul (nat_lit 7) ec53995_4549_1_194) (ec53995_4549_1_1050 ec53995_4549_1_620 ec53995_4549_1_303 (nat_lit 10) (ec53995_4549_1_1030 ec53995_4549_1_60 ec53995_4549_1_620 ec53995_4549_1_398 ec53995_4549_1_1036)) (ec53995_4549_1_1052 ec53995_4549_1_146 ec53995_4549_1_194 (nat_lit 7) (ec53995_4549_1_1029 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53995_4549_1_1800)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_1038 ec53995_4549_1_654 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53995_4549_1_146) ec53995_4549_1_399 ec53995_4549_1_278 (ec53995_4549_1_1052 ec53995_4549_1_620 ec53995_4549_1_333 (nat_lit 100) (ec53995_4549_1_1029 ec53995_4549_1_60 ec53995_4549_1_620 ec53995_4549_1_398 ec53995_4549_1_1036)) (ec53995_4549_1_1050 ec53995_4549_1_146 ec53995_4549_1_201 (nat_lit 70) (ec53995_4549_1_1030 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53995_4549_1_1800)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec53995_4549_1_2548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_784 (ec53995_4549_1_2290 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_784 (ec53995_4549_1_169 p) (ec53995_4549_1_2290 p) (ec53995_4549_1_2341 p)

private theorem ec53995_4549_1_2549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (ec53995_4549_1_169 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_824 ec53995_4549_1_784) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2339 p ec53995_4549_1_784 (ec53995_4549_1_169 p) (ec53995_4549_1_2290 p) (ec53995_4549_1_2341 p)

private theorem ec53995_4549_1_2550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_169 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_824 ec53995_4549_1_784) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2337 p ec53995_4549_1_784 (ec53995_4549_1_169 p) (ec53995_4549_1_2290 p) (ec53995_4549_1_2341 p)

private theorem ec53995_4549_1_2556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)

private theorem ec53995_4549_1_2558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)

private theorem ec53995_4549_1_2560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)

private theorem ec53995_4549_1_2562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)

private theorem ec53995_4549_1_2569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2572 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2578 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2579 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_750 p).1 (ec53995_4549_1_2475 p) ((ec53995_4549_1_533 p).1 (ec53995_4549_1_2424 p))

private theorem ec53995_4549_1_2581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_632 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_750 p).2.2.2.2.2.2.2.2.2.2.1 (ec53995_4549_1_2580 p)

private theorem ec53995_4549_1_2595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_746 (ec53995_4549_1_2253 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_746 (ec53995_4549_1_671 p) (ec53995_4549_1_2253 p) (ec53995_4549_1_2548 p)

private theorem ec53995_4549_1_2612 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_730 (ec53995_4549_1_2209 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_730 (ec53995_4549_1_665 p) (ec53995_4549_1_2209 p) (ec53995_4549_1_2595 p)

private theorem ec53995_4549_1_2618 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_684 (ec53995_4549_1_2170 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_684 (ec53995_4549_1_667 p) (ec53995_4549_1_2170 p) (ec53995_4549_1_2612 p)

private theorem ec53995_4549_1_2632 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_649 (ec53995_4549_1_2152 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_649 (ec53995_4549_1_208 p) (ec53995_4549_1_2152 p) (ec53995_4549_1_2618 p)

private theorem ec53995_4549_1_2635 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_881 (ec53995_4549_1_2551 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_881 (ec53995_4549_1_638 p) (ec53995_4549_1_2551 p η C f) (ec53995_4549_1_2556 p η C f)

private theorem ec53995_4549_1_2641 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_616 (ec53995_4549_1_2128 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_616 ec53995_4549_1_338 (ec53995_4549_1_2128 p) (ec53995_4549_1_2632 p)

private theorem ec53995_4549_1_2649 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_593 (ec53995_4549_1_2049 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_593 (ec53995_4549_1_965 p) (ec53995_4549_1_2049 p) (ec53995_4549_1_2641 p)

private theorem ec53995_4549_1_2657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_565 (ec53995_4549_1_2001 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_565 ec53995_4549_1_64 (ec53995_4549_1_2001 p) (ec53995_4549_1_2649 p)

private theorem ec53995_4549_1_2666 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_506 (ec53995_4549_1_1954 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_506 ec53995_4549_1_67 (ec53995_4549_1_1954 p) (ec53995_4549_1_2657 p)

private theorem ec53995_4549_1_2672 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_485 (ec53995_4549_1_1898 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_485 ec53995_4549_1_68 (ec53995_4549_1_1898 p) (ec53995_4549_1_2666 p)

private theorem ec53995_4549_1_2673 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_873 (ec53995_4549_1_2546 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_873 (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2546 p η C f) (ec53995_4549_1_2635 p η C f)

private theorem ec53995_4549_1_2687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_68) ec53995_4549_1_1090 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4549_1_138 ec53995_4549_1_68)) (Nat.add ec53995_4549_1_1173 ec53995_4549_1_1090) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2343 p ec53995_4549_1_138 ec53995_4549_1_68 ec53995_4549_1_1173 ec53995_4549_1_1090 (ec53995_4549_1_2346 p ec53995_4549_1_67 ec53995_4549_1_1152 (nat_lit 6) (ec53995_4549_1_2337 p ec53995_4549_1_506 ec53995_4549_1_67 (ec53995_4549_1_1954 p) (ec53995_4549_1_2657 p)))

private theorem ec53995_4549_1_2688 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 (Nat.add ec53995_4549_1_839 ec53995_4549_1_1570) (Bool.or Bool.true Bool.true) :=
  ec53995_4549_1_1280 ec53995_4549_1_839 ec53995_4549_1_1570 Bool.true Bool.true (ec53995_4549_1_1273 ec53995_4549_1_785 Bool.true (nat_lit 38399) (ec53995_4549_1_1274 ec53995_4549_1_217 ec53995_4549_1_141 ec53995_4549_1_448 ec53995_4549_1_551 (ec53995_4549_1_1492 (nat_lit 69) ec53995_4549_1_2199) (ec53995_4549_1_1275 ec53995_4549_1_67 ec53995_4549_1_526 (nat_lit 100) (ec53995_4549_1_1271 ec53995_4549_1_82 ec53995_4549_1_67 ec53995_4549_1_610 ec53995_4549_1_1906)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 (Nat.add ec53995_4549_1_692 ec53995_4549_1_740) ec53995_4549_1_217 ec53995_4549_1_141 (Nat.mul (nat_lit 69) ec53995_4549_1_294) (Nat.mul (nat_lit 100) ec53995_4549_1_463) (ec53995_4549_1_1320 ec53995_4549_1_146 ec53995_4549_1_294 (nat_lit 69) (ec53995_4549_1_1311 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53995_4549_1_2107)) (ec53995_4549_1_1317 ec53995_4549_1_67 ec53995_4549_1_463 (nat_lit 100) (ec53995_4549_1_1307 ec53995_4549_1_94 ec53995_4549_1_67 ec53995_4549_1_886 ec53995_4549_1_1283)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_1291 ec53995_4549_1_692 ec53995_4549_1_740 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_1291 ec53995_4549_1_217 ec53995_4549_1_654 ec53995_4549_1_402 ec53995_4549_1_447 (ec53995_4549_1_1317 ec53995_4549_1_146 ec53995_4549_1_328 (nat_lit 69) (ec53995_4549_1_1307 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53995_4549_1_2107)) (ec53995_4549_1_1320 ec53995_4549_1_620 ec53995_4549_1_403 (nat_lit 100) (ec53995_4549_1_1311 ec53995_4549_1_26 ec53995_4549_1_620 ec53995_4549_1_393 ec53995_4549_1_1941)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_1291 ec53995_4549_1_679 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_1291 ec53995_4549_1_620 ec53995_4549_1_67 ec53995_4549_1_425 ec53995_4549_1_444 (ec53995_4549_1_1307 ec53995_4549_1_26 ec53995_4549_1_620 ec53995_4549_1_393 ec53995_4549_1_1941) (ec53995_4549_1_1311 ec53995_4549_1_94 ec53995_4549_1_67 ec53995_4549_1_886 ec53995_4549_1_1283) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53995_4549_1_1280 ec53995_4549_1_807 ec53995_4549_1_1203 Bool.true Bool.false (ec53995_4549_1_1273 ec53995_4549_1_759 Bool.true (nat_lit 99) (ec53995_4549_1_1274 ec53995_4549_1_244 ec53995_4549_1_145 ec53995_4549_1_450 ec53995_4549_1_523 (ec53995_4549_1_1492 (nat_lit 61479) ec53995_4549_1_2199) (ec53995_4549_1_1275 ec53995_4549_1_68 ec53995_4549_1_469 (nat_lit 6400) (ec53995_4549_1_1271 ec53995_4549_1_16 ec53995_4549_1_68 ec53995_4549_1_353 ec53995_4549_1_2082)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 (Nat.add ec53995_4549_1_770 ec53995_4549_1_763) ec53995_4549_1_244 ec53995_4549_1_145 (Nat.mul (nat_lit 61479) ec53995_4549_1_279) (Nat.mul (nat_lit 6400) ec53995_4549_1_354) (ec53995_4549_1_964 ec53995_4549_1_146 ec53995_4549_1_279 (nat_lit 61479) (ec53995_4549_1_960 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53995_4549_1_1955)) (ec53995_4549_1_972 ec53995_4549_1_68 ec53995_4549_1_354 (nat_lit 6400) (ec53995_4549_1_957 ec53995_4549_1_31 ec53995_4549_1_68 ec53995_4549_1_404 ec53995_4549_1_1727)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_945 ec53995_4549_1_770 ec53995_4549_1_763 Bool.true Bool.false (ec53995_4549_1_961 ec53995_4549_1_716 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_945 ec53995_4549_1_231 ec53995_4549_1_136 ec53995_4549_1_408 ec53995_4549_1_503 (ec53995_4549_1_972 ec53995_4549_1_146 ec53995_4549_1_254 (nat_lit 20493) (ec53995_4549_1_957 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53995_4549_1_1955)) (ec53995_4549_1_964 ec53995_4549_1_64 ec53995_4549_1_472 (nat_lit 12800) (ec53995_4549_1_960 ec53995_4549_1_73 ec53995_4549_1_64 ec53995_4549_1_609 ec53995_4549_1_948)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 (Nat.add ec53995_4549_1_738 ec53995_4549_1_801) ec53995_4549_1_231 ec53995_4549_1_136 (Nat.mul (nat_lit 20493) ec53995_4549_1_264) (Nat.mul (nat_lit 12800) ec53995_4549_1_489) (ec53995_4549_1_1315 ec53995_4549_1_146 ec53995_4549_1_264 (nat_lit 20493) (ec53995_4549_1_1305 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53995_4549_1_2106)) (ec53995_4549_1_1319 ec53995_4549_1_64 ec53995_4549_1_489 (nat_lit 12800) (ec53995_4549_1_1287 ec53995_4549_1_97 ec53995_4549_1_64 ec53995_4549_1_904 ec53995_4549_1_1299)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_1313 ec53995_4549_1_738 ec53995_4549_1_801 Bool.true Bool.false (ec53995_4549_1_1318 ec53995_4549_1_696 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_1313 ec53995_4549_1_217 ec53995_4549_1_654 ec53995_4549_1_375 ec53995_4549_1_476 (ec53995_4549_1_1319 ec53995_4549_1_146 ec53995_4549_1_276 (nat_lit 69) (ec53995_4549_1_1287 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53995_4549_1_2106)) (ec53995_4549_1_1315 ec53995_4549_1_620 ec53995_4549_1_418 (nat_lit 100) (ec53995_4549_1_1305 ec53995_4549_1_45 ec53995_4549_1_620 ec53995_4549_1_420 ec53995_4549_1_1939)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53995_4549_1_1318 ec53995_4549_1_749 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53995_4549_1_1313 ec53995_4549_1_647 ec53995_4549_1_139 ec53995_4549_1_458 ec53995_4549_1_507 (ec53995_4549_1_1319 ec53995_4549_1_620 ec53995_4549_1_356 (nat_lit 594) (ec53995_4549_1_1287 ec53995_4549_1_45 ec53995_4549_1_620 ec53995_4549_1_420 ec53995_4549_1_1939)) (ec53995_4549_1_1315 ec53995_4549_1_64 ec53995_4549_1_477 (nat_lit 256) (ec53995_4549_1_1305 ec53995_4549_1_97 ec53995_4549_1_64 ec53995_4549_1_904 ec53995_4549_1_1299)) ec53995_4549_1_442)))))) (ec53995_4549_1_961 ec53995_4549_1_729 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_945 ec53995_4549_1_137 ec53995_4549_1_68 ec53995_4549_1_516 ec53995_4549_1_376 (ec53995_4549_1_972 ec53995_4549_1_64 ec53995_4549_1_445 (nat_lit 6) (ec53995_4549_1_957 ec53995_4549_1_73 ec53995_4549_1_64 ec53995_4549_1_609 ec53995_4549_1_948)) (ec53995_4549_1_960 ec53995_4549_1_31 ec53995_4549_1_68 ec53995_4549_1_404 ec53995_4549_1_1727) ec53995_4549_1_218)))))) (ec53995_4549_1_1273 ec53995_4549_1_1132 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_1245 ec53995_4549_1_346 ec53995_4549_1_66 ec53995_4549_1_782 ec53995_4549_1_564 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53995_4549_1_1245 ec53995_4549_1_138 ec53995_4549_1_68 ec53995_4549_1_567 ec53995_4549_1_480 (ec53995_4549_1_1272 ec53995_4549_1_67 ec53995_4549_1_524 (nat_lit 6) (ec53995_4549_1_1242 ec53995_4549_1_82 ec53995_4549_1_67 ec53995_4549_1_610 ec53995_4549_1_1906)) (ec53995_4549_1_1242 ec53995_4549_1_16 ec53995_4549_1_68 ec53995_4549_1_353 ec53995_4549_1_2082)) (ec53995_4549_1_1271 ec53995_4549_1_197 ec53995_4549_1_66 ec53995_4549_1_795 ec53995_4549_1_1261) ec53995_4549_1_437)))

private theorem ec53995_4549_1_2696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) ec53995_4549_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_824 ec53995_4549_1_379) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2339 p ec53995_4549_1_379 ec53995_4549_1_66 (ec53995_4549_1_1829 p) (ec53995_4549_1_2672 p)

private theorem ec53995_4549_1_2697 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_379 (ec53995_4549_1_1829 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_379 ec53995_4549_1_66 (ec53995_4549_1_1829 p) (ec53995_4549_1_2672 p)

private theorem ec53995_4549_1_2698 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_824 ec53995_4549_1_379) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2337 p ec53995_4549_1_379 ec53995_4549_1_66 (ec53995_4549_1_1829 p) (ec53995_4549_1_2672 p)

private theorem ec53995_4549_1_2738 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) ec53995_4549_1_338 ec53995_4549_1_1255 → @Eq Real ec53995_4549_1_338 ec53995_4549_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1042 ec53995_4549_1_1255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2342 p ec53995_4549_1_66 ec53995_4549_1_338 ec53995_4549_1_1042 ec53995_4549_1_1255 (ec53995_4549_1_2698 p)

private theorem ec53995_4549_1_2740 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_676 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_824 ec53995_4549_1_313) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2337 p ec53995_4549_1_313 (ec53995_4549_1_676 p) (ec53995_4549_1_1634 p) (ec53995_4549_1_2697 p)

private theorem ec53995_4549_1_2741 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (ec53995_4549_1_676 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_824 ec53995_4549_1_313) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2339 p ec53995_4549_1_313 (ec53995_4549_1_676 p) (ec53995_4549_1_1634 p) (ec53995_4549_1_2697 p)

private theorem ec53995_4549_1_2742 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_313 (ec53995_4549_1_1634 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_313 (ec53995_4549_1_676 p) (ec53995_4549_1_1634 p) (ec53995_4549_1_2697 p)

private theorem ec53995_4549_1_2744 :
    @LT.lt Real Real.instLT ec53995_4549_1_236 ec53995_4549_1_148 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 (Nat.add ec53995_4549_1_839 ec53995_4549_1_1570) ec53995_4549_1_236 ec53995_4549_1_148 (Nat.mul (nat_lit 3519) ec53995_4549_1_345) (Nat.mul (nat_lit 256) ec53995_4549_1_560) (ec53995_4549_1_1275 ec53995_4549_1_146 ec53995_4549_1_345 (nat_lit 3519) (ec53995_4549_1_1271 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53995_4549_1_2153)) (ec53995_4549_1_1272 ec53995_4549_1_66 ec53995_4549_1_560 (nat_lit 256) (ec53995_4549_1_1242 ec53995_4549_1_197 ec53995_4549_1_66 ec53995_4549_1_795 ec53995_4549_1_1261)) (nat_lit 2499) ((by decide +kernel)) ec53995_4549_1_2688

private theorem ec53995_4549_1_2778 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1069 (Nat.add ec53995_4549_1_347 ec53995_4549_1_519) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_1069 ec53995_4549_1_236 ec53995_4549_1_148 ec53995_4549_1_347 ec53995_4549_1_519 (ec53995_4549_1_1086 ec53995_4549_1_146 ec53995_4549_1_293 (nat_lit 3519) (ec53995_4549_1_1073 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53995_4549_1_2014)) (ec53995_4549_1_1094 ec53995_4549_1_66 ec53995_4549_1_459 (nat_lit 256) (ec53995_4549_1_1064 ec53995_4549_1_80 ec53995_4549_1_66 ec53995_4549_1_710 ec53995_4549_1_1065)) ec53995_4549_1_2744

private theorem ec53995_4549_1_2779 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_877 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_824 ec53995_4549_1_173) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2337 p ec53995_4549_1_173 (ec53995_4549_1_877 p) (ec53995_4549_1_1197 p) (ec53995_4549_1_2742 p)

private theorem ec53995_4549_1_2780 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (ec53995_4549_1_877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_824 ec53995_4549_1_173) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2339 p ec53995_4549_1_173 (ec53995_4549_1_877 p) (ec53995_4549_1_1197 p) (ec53995_4549_1_2742 p)

private theorem ec53995_4549_1_2781 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_173 (ec53995_4549_1_1197 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_173 (ec53995_4549_1_877 p) (ec53995_4549_1_1197 p) (ec53995_4549_1_2742 p)

private theorem ec53995_4549_1_2786 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1069 ec53995_4549_1_741 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1069 (Nat.add ec53995_4549_1_721 ec53995_4549_1_741) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_1069 ec53995_4549_1_721 ec53995_4549_1_741 Bool.true Bool.false ec53995_4549_1_2778

private theorem ec53995_4549_1_2814 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1069 (Nat.add ec53995_4549_1_721 ec53995_4549_1_741) (Bool.or Bool.true Bool.false) :=
  ec53995_4549_1_2786 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_1069 ec53995_4549_1_702 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_1069 ec53995_4549_1_66 ec53995_4549_1_338 ec53995_4549_1_455 ec53995_4549_1_381 (ec53995_4549_1_1073 ec53995_4549_1_80 ec53995_4549_1_66 ec53995_4549_1_710 ec53995_4549_1_1065) (ec53995_4549_1_1064 ec53995_4549_1_0 ec53995_4549_1_338 ec53995_4549_1_358 ec53995_4549_1_1818) ec53995_4549_1_590))

private theorem ec53995_4549_1_2815 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_85 (ec53995_4549_1_648 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_85 ec53995_4549_1_620 (ec53995_4549_1_648 p) (ec53995_4549_1_2781 p)

private theorem ec53995_4549_1_2816 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) ec53995_4549_1_620 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_824 ec53995_4549_1_85) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2339 p ec53995_4549_1_85 ec53995_4549_1_620 (ec53995_4549_1_648 p) (ec53995_4549_1_2781 p)

private theorem ec53995_4549_1_2817 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_620) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_824 ec53995_4549_1_85) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2337 p ec53995_4549_1_85 ec53995_4549_1_620 (ec53995_4549_1_648 p) (ec53995_4549_1_2781 p)

private theorem ec53995_4549_1_2836 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec53995_4549_1_338 (ec53995_4549_1_208 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1265 ec53995_4549_1_1300) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2345 p ec53995_4549_1_338 (ec53995_4549_1_208 p) ec53995_4549_1_1265 ec53995_4549_1_1300 (ec53995_4549_1_2337 p ec53995_4549_1_616 ec53995_4549_1_338 (ec53995_4549_1_2128 p) (ec53995_4549_1_2632 p)) (ec53995_4549_1_2339 p ec53995_4549_1_649 (ec53995_4549_1_208 p) (ec53995_4549_1_2152 p) (ec53995_4549_1_2618 p))

private theorem ec53995_4549_1_2837 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_824 ec53995_4549_1_44) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2337 p ec53995_4549_1_44 (ec53995_4549_1_157 p) ec53995_4549_1_355 (ec53995_4549_1_2815 p)

private theorem ec53995_4549_1_2838 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (ec53995_4549_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_824 ec53995_4549_1_44) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2339 p ec53995_4549_1_44 (ec53995_4549_1_157 p) ec53995_4549_1_355 (ec53995_4549_1_2815 p)

private theorem ec53995_4549_1_2839 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) ec53995_4549_1_44 ec53995_4549_1_355 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2338 p ec53995_4549_1_44 (ec53995_4549_1_157 p) ec53995_4549_1_355 (ec53995_4549_1_2815 p)

private theorem ec53995_4549_1_2843 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 17) ec53995_4549_1_620) (Nat.mul (nat_lit 17) ec53995_4549_1_935) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2372 p (nat_lit 17) (ec53995_4549_1_2816 p)

private theorem ec53995_4549_1_2844 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53995_4549_1_620) (Nat.mul (nat_lit 100) ec53995_4549_1_935) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2372 p (nat_lit 100) (ec53995_4549_1_2816 p)

private theorem ec53995_4549_1_2845 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_4549_1_620)) (Nat.mul (nat_lit 594) ec53995_4549_1_940) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2346 p ec53995_4549_1_620 ec53995_4549_1_940 (nat_lit 594) (ec53995_4549_1_2817 p)

private theorem ec53995_4549_1_2847 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) ec53995_4549_1_67 ec53995_4549_1_1160 → @Eq Real ec53995_4549_1_67 ec53995_4549_1_620 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_940 ec53995_4549_1_1160) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2342 p ec53995_4549_1_620 ec53995_4549_1_67 ec53995_4549_1_940 ec53995_4549_1_1160 (ec53995_4549_1_2817 p)

private theorem ec53995_4549_1_2848 :
    @LT.lt Real Real.instLT ec53995_4549_1_236 ec53995_4549_1_433 :=
  ec53995_4549_1_301 ec53995_4549_1_899 (Nat.add ec53995_4549_1_721 ec53995_4549_1_741) ec53995_4549_1_236 ec53995_4549_1_433 ec53995_4549_1_409 (Nat.mul (nat_lit 256) ec53995_4549_1_352) (ec53995_4549_1_1094 ec53995_4549_1_146 ec53995_4549_1_331 (nat_lit 3519) (ec53995_4549_1_1064 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53995_4549_1_2014)) (ec53995_4549_1_1086 ec53995_4549_1_338 ec53995_4549_1_352 (nat_lit 256) (ec53995_4549_1_1073 ec53995_4549_1_0 ec53995_4549_1_338 ec53995_4549_1_358 ec53995_4549_1_1818)) (nat_lit 0) ((by decide +kernel)) ec53995_4549_1_2814

private theorem ec53995_4549_1_2859 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_831 (ec53995_4549_1_2542 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_831 (ec53995_4549_1_838 p) (ec53995_4549_1_2542 p η C f) (ec53995_4549_1_2673 p η C f)

private theorem ec53995_4549_1_2861 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_838 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_831) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_831 (ec53995_4549_1_838 p) (ec53995_4549_1_2542 p η C f) (ec53995_4549_1_2673 p η C f)

private theorem ec53995_4549_1_2878 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4549_1_965 p) (ec53995_4549_1_709 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1230 ec53995_4549_1_1354) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2348 p (ec53995_4549_1_965 p) (ec53995_4549_1_709 p) ec53995_4549_1_1230 ec53995_4549_1_1354 (ec53995_4549_1_2337 p ec53995_4549_1_593 (ec53995_4549_1_965 p) (ec53995_4549_1_2049 p) (ec53995_4549_1_2641 p)) (ec53995_4549_1_2350 p (ec53995_4549_1_667 p) ec53995_4549_1_1342 (nat_lit 2) (ec53995_4549_1_2339 p ec53995_4549_1_684 (ec53995_4549_1_667 p) (ec53995_4549_1_2170 p) (ec53995_4549_1_2612 p)))

private theorem ec53995_4549_1_2879 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_824 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2337 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 97590564)) (ec53995_4549_1_2839 p)

private theorem ec53995_4549_1_2880 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) ec53995_4549_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_824 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2339 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 97590564)) (ec53995_4549_1_2839 p)

private theorem ec53995_4549_1_2881 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1230 ec53995_4549_1_1354) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2878 p (ec53995_4549_1_836 p)

private theorem ec53995_4549_1_2883 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_676 p)) ec53995_4549_1_1005 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) (ec53995_4549_1_676 p))) (Nat.add ec53995_4549_1_895 ec53995_4549_1_1005) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2343 p (ec53995_4549_1_157 p) (ec53995_4549_1_676 p) ec53995_4549_1_895 ec53995_4549_1_1005 (ec53995_4549_1_2837 p)

private theorem ec53995_4549_1_2891 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) ec53995_4549_1_139 ec53995_4549_1_1218 → @LE.le Real Real.instLE ec53995_4549_1_647 ec53995_4549_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_979 ec53995_4549_1_1218) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2345 p ec53995_4549_1_647 ec53995_4549_1_139 ec53995_4549_1_979 ec53995_4549_1_1218 (ec53995_4549_1_2845 p)

private theorem ec53995_4549_1_2892 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1265 ec53995_4549_1_1300) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2836 p (ec53995_4549_1_2418 p)

private theorem ec53995_4549_1_2893 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1143 p) (Nat.add ec53995_4549_1_347 ec53995_4549_1_452) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1143 p) ec53995_4549_1_236 ec53995_4549_1_433 ec53995_4549_1_347 ec53995_4549_1_452 (ec53995_4549_1_1165 p ec53995_4549_1_146 ec53995_4549_1_293 (nat_lit 3519) (ec53995_4549_1_1162 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_4549_1_2045 p))) (ec53995_4549_1_1167 p ec53995_4549_1_338 ec53995_4549_1_381 (nat_lit 256) (ec53995_4549_1_1144 p ec53995_4549_1_0 ec53995_4549_1_338 ec53995_4549_1_358 (ec53995_4549_1_1855 p))) ec53995_4549_1_2848

private theorem ec53995_4549_1_2898 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1143 p) ec53995_4549_1_739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1143 p) (Nat.add ec53995_4549_1_703 ec53995_4549_1_739) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1143 p) ec53995_4549_1_703 ec53995_4549_1_739 Bool.true Bool.false (ec53995_4549_1_2893 p)

private theorem ec53995_4549_1_2902 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4549_1_676 p) (ec53995_4549_1_317 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1435 ec53995_4549_1_1016) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2342 p (ec53995_4549_1_317 p) (ec53995_4549_1_676 p) ec53995_4549_1_1435 ec53995_4549_1_1016 (ec53995_4549_1_2373 p (nat_lit 200) (ec53995_4549_1_2550 p)) (ec53995_4549_1_2741 p)

private theorem ec53995_4549_1_2903 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1435 ec53995_4549_1_1016) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2902 p (ec53995_4549_1_545 p)

private theorem ec53995_4549_1_2904 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53995_4549_1_146)) (Nat.mul (nat_lit 69) ec53995_4549_1_870) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2346 p ec53995_4549_1_146 ec53995_4549_1_870 (nat_lit 69) (ec53995_4549_1_2879 p)

private theorem ec53995_4549_1_2907 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ (nat_lit 799)) ec53995_4549_1_1769) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2344 p ec53995_4549_1_1769 Bool.false (nat_lit 799) (ec53995_4549_1_2881 p)

private theorem ec53995_4549_1_2916 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ (nat_lit 479999)) ec53995_4549_1_1753) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2344 p ec53995_4549_1_1753 Bool.false (nat_lit 479999) (ec53995_4549_1_2892 p)

private theorem ec53995_4549_1_2927 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add (nat_lit 0) ec53995_4549_1_868) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2349 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_868 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_2340 p)) (ec53995_4549_1_2880 p)

private theorem ec53995_4549_1_2928 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add (nat_lit 0) ec53995_4549_1_868) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2927 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53995_4549_1_2931 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ (nat_lit 799)) ec53995_4549_1_1739) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2344 p ec53995_4549_1_1739 Bool.false (nat_lit 799) (ec53995_4549_1_2903 p)

private theorem ec53995_4549_1_2932 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) ec53995_4549_1_654 ec53995_4549_1_983 → @LT.lt Real Real.instLT ec53995_4549_1_217 ec53995_4549_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_888 ec53995_4549_1_983) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2349 p ec53995_4549_1_217 ec53995_4549_1_654 ec53995_4549_1_888 ec53995_4549_1_983 (ec53995_4549_1_2904 p)

private theorem ec53995_4549_1_2945 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_1814 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1771 ec53995_4549_1_1814) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_1771 ec53995_4549_1_1814 Bool.false Bool.false (ec53995_4549_1_2916 p)

private theorem ec53995_4549_1_2946 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1143 p) (Nat.add ec53995_4549_1_703 ec53995_4549_1_739) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2898 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_1143 p) ec53995_4549_1_695 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_1143 p) ec53995_4549_1_338 (ec53995_4549_1_208 p) ec53995_4549_1_352 ec53995_4549_1_459 (ec53995_4549_1_1162 p ec53995_4549_1_0 ec53995_4549_1_338 ec53995_4549_1_358 (ec53995_4549_1_1855 p)) (ec53995_4549_1_1144 p ec53995_4549_1_80 (ec53995_4549_1_208 p) ec53995_4549_1_710 (ec53995_4549_1_1161 p)) (ec53995_4549_1_2418 p)))

private theorem ec53995_4549_1_2954 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ (nat_lit 6588740)) ec53995_4549_1_892) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2344 p ec53995_4549_1_892 Bool.true (nat_lit 6588740) (ec53995_4549_1_2928 p)

private theorem ec53995_4549_1_2957 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1821 ec53995_4549_1_1844) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_1821 ec53995_4549_1_1844 Bool.false Bool.false (ec53995_4549_1_2344 p ec53995_4549_1_1805 Bool.false (nat_lit 799) (ec53995_4549_1_2342 p (ec53995_4549_1_671 p) (ec53995_4549_1_665 p) ec53995_4549_1_1378 ec53995_4549_1_1359 (ec53995_4549_1_2337 p ec53995_4549_1_746 (ec53995_4549_1_671 p) (ec53995_4549_1_2253 p) (ec53995_4549_1_2548 p)) (ec53995_4549_1_2339 p ec53995_4549_1_730 (ec53995_4549_1_665 p) (ec53995_4549_1_2209 p) (ec53995_4549_1_2595 p)) (ec53995_4549_1_1238 p))) (ec53995_4549_1_2344 p ec53995_4549_1_1834 Bool.false (nat_lit 799) (ec53995_4549_1_2342 p (ec53995_4549_1_286 p) (ec53995_4549_1_671 p) ec53995_4549_1_1449 ec53995_4549_1_1395 (ec53995_4549_1_2373 p (nat_lit 500) (ec53995_4549_1_2550 p)) (ec53995_4549_1_2339 p ec53995_4549_1_746 (ec53995_4549_1_671 p) (ec53995_4549_1_2253 p) (ec53995_4549_1_2548 p)) (ec53995_4549_1_543 p)))

private theorem ec53995_4549_1_2959 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_1783 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1758 ec53995_4549_1_1783) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_1758 ec53995_4549_1_1783 Bool.false Bool.false (ec53995_4549_1_2931 p)

private theorem ec53995_4549_1_2965 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_236 (ec53995_4549_1_296 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_301 (ec53995_4549_1_946 p) ec53995_4549_1_1235 ec53995_4549_1_236 (ec53995_4549_1_296 p) ec53995_4549_1_409 ec53995_4549_1_531 (ec53995_4549_1_1167 p ec53995_4549_1_146 ec53995_4549_1_331 (nat_lit 3519) (ec53995_4549_1_1144 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_4549_1_2045 p))) (ec53995_4549_1_1165 p (ec53995_4549_1_208 p) ec53995_4549_1_455 (nat_lit 256) (ec53995_4549_1_1162 p ec53995_4549_1_80 (ec53995_4549_1_208 p) ec53995_4549_1_710 (ec53995_4549_1_1161 p))) (nat_lit 0) ((by decide +kernel)) (ec53995_4549_1_2946 p)

private theorem ec53995_4549_1_2967 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_1550 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_956 ec53995_4549_1_1550) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_956 ec53995_4549_1_1550 Bool.true Bool.true (ec53995_4549_1_2954 p)

private theorem ec53995_4549_1_2984 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1068 p) (Nat.add ec53995_4549_1_347 ec53995_4549_1_452) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1068 p) ec53995_4549_1_236 (ec53995_4549_1_296 p) ec53995_4549_1_347 ec53995_4549_1_452 (ec53995_4549_1_1098 p ec53995_4549_1_146 ec53995_4549_1_293 (nat_lit 3519) (ec53995_4549_1_1071 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_4549_1_2007 p))) (ec53995_4549_1_1097 p (ec53995_4549_1_208 p) ec53995_4549_1_381 (nat_lit 256) (ec53995_4549_1_1078 p ec53995_4549_1_0 (ec53995_4549_1_208 p) ec53995_4549_1_358 (ec53995_4549_1_1816 p))) (ec53995_4549_1_2965 p)

private theorem ec53995_4549_1_2988 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_779 (ec53995_4549_1_2532 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_779 (ec53995_4549_1_697 p η) (ec53995_4549_1_2532 p η C f) (ec53995_4549_1_2859 p η C f)

private theorem ec53995_4549_1_2993 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1068 p) ec53995_4549_1_739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1068 p) (Nat.add ec53995_4549_1_703 ec53995_4549_1_739) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1068 p) ec53995_4549_1_703 ec53995_4549_1_739 Bool.true Bool.false (ec53995_4549_1_2984 p)

private theorem ec53995_4549_1_3016 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec53995_4549_1_665 p) (ec53995_4549_1_157 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1355 ec53995_4549_1_884) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2345 p (ec53995_4549_1_665 p) (ec53995_4549_1_157 p) ec53995_4549_1_1355 ec53995_4549_1_884 (ec53995_4549_1_2337 p ec53995_4549_1_730 (ec53995_4549_1_665 p) (ec53995_4549_1_2209 p) (ec53995_4549_1_2595 p)) (ec53995_4549_1_2838 p)

private theorem ec53995_4549_1_3021 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_338 ec53995_4549_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1042 ec53995_4549_1_1255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2738 p (ec53995_4549_1_2339 p ec53995_4549_1_616 ec53995_4549_1_338 (ec53995_4549_1_2128 p) (ec53995_4549_1_2632 p))

private theorem ec53995_4549_1_3022 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1042 ec53995_4549_1_1255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3021 p ec53995_4549_1_590

private theorem ec53995_4549_1_3035 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1068 p) (Nat.add ec53995_4549_1_703 ec53995_4549_1_739) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2993 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_1068 p) ec53995_4549_1_695 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_1068 p) (ec53995_4549_1_208 p) (ec53995_4549_1_169 p) ec53995_4549_1_352 ec53995_4549_1_459 (ec53995_4549_1_1071 p ec53995_4549_1_0 (ec53995_4549_1_208 p) ec53995_4549_1_358 (ec53995_4549_1_1816 p)) (ec53995_4549_1_1078 p ec53995_4549_1_80 (ec53995_4549_1_169 p) (ec53995_4549_1_658 p) (ec53995_4549_1_1074 p)) (ec53995_4549_1_2423 p)))

private theorem ec53995_4549_1_3040 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ (nat_lit 479999)) ec53995_4549_1_1686) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2344 p ec53995_4549_1_1686 Bool.false (nat_lit 479999) (ec53995_4549_1_3022 p)

private theorem ec53995_4549_1_3047 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1355 ec53995_4549_1_884) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3016 p (ec53995_4549_1_2476 p)

private theorem ec53995_4549_1_3057 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_236 (ec53995_4549_1_307 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_301 (ec53995_4549_1_882 p) ec53995_4549_1_1235 ec53995_4549_1_236 (ec53995_4549_1_307 p) ec53995_4549_1_409 ec53995_4549_1_531 (ec53995_4549_1_1097 p ec53995_4549_1_146 ec53995_4549_1_331 (nat_lit 3519) (ec53995_4549_1_1078 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_4549_1_2007 p))) (ec53995_4549_1_1098 p (ec53995_4549_1_169 p) ec53995_4549_1_455 (nat_lit 256) (ec53995_4549_1_1071 p ec53995_4549_1_80 (ec53995_4549_1_169 p) (ec53995_4549_1_658 p) (ec53995_4549_1_1074 p))) (nat_lit 0) ((by decide +kernel)) (ec53995_4549_1_3035 p)

private theorem ec53995_4549_1_3066 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_68 ec53995_4549_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1209 ec53995_4549_1_1109) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2342 p ec53995_4549_1_137 ec53995_4549_1_68 ec53995_4549_1_1209 ec53995_4549_1_1109 (ec53995_4549_1_2346 p ec53995_4549_1_64 ec53995_4549_1_1198 (nat_lit 6) (ec53995_4549_1_2337 p ec53995_4549_1_565 ec53995_4549_1_64 (ec53995_4549_1_2001 p) (ec53995_4549_1_2649 p))) (ec53995_4549_1_2339 p ec53995_4549_1_485 ec53995_4549_1_68 (ec53995_4549_1_1898 p) (ec53995_4549_1_2666 p))

private theorem ec53995_4549_1_3067 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1209 ec53995_4549_1_1109) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3066 p ec53995_4549_1_218

private theorem ec53995_4549_1_3069 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ (nat_lit 799)) ec53995_4549_1_1666) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2344 p ec53995_4549_1_1666 Bool.false (nat_lit 799) (ec53995_4549_1_3047 p)

private theorem ec53995_4549_1_3075 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) (Nat.add ec53995_4549_1_414 ec53995_4549_1_508) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1394 p) ec53995_4549_1_236 (ec53995_4549_1_307 p) ec53995_4549_1_414 ec53995_4549_1_508 (ec53995_4549_1_1405 p ec53995_4549_1_146 ec53995_4549_1_318 (nat_lit 3519) (ec53995_4549_1_1387 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 756024)) (ec53995_4549_1_2134 p))) (ec53995_4549_1_1407 p (ec53995_4549_1_169 p) ec53995_4549_1_473 (nat_lit 256) (ec53995_4549_1_1402 p ec53995_4549_1_74 (ec53995_4549_1_169 p) (ec53995_4549_1_955 p) (ec53995_4549_1_1385 p))) (ec53995_4549_1_3057 p)

private theorem ec53995_4549_1_3080 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) (Nat.mul (Nat.succ (nat_lit 49)) ec53995_4549_1_732) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1410 p ec53995_4549_1_732 Bool.true (nat_lit 49) (ec53995_4549_1_3075 p)

private theorem ec53995_4549_1_3086 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ (nat_lit 479999)) ec53995_4549_1_1683) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2344 p ec53995_4549_1_1683 Bool.false (nat_lit 479999) (ec53995_4549_1_3067 p)

private theorem ec53995_4549_1_3087 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) ec53995_4549_1_772 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) (Nat.add ec53995_4549_1_765 ec53995_4549_1_772) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1394 p) ec53995_4549_1_765 ec53995_4549_1_772 Bool.true Bool.false (ec53995_4549_1_3080 p)

private theorem ec53995_4549_1_3089 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4549_1_138 ec53995_4549_1_68)) (Nat.add ec53995_4549_1_1173 ec53995_4549_1_1090) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2687 p (ec53995_4549_1_2337 p ec53995_4549_1_485 ec53995_4549_1_68 (ec53995_4549_1_1898 p) (ec53995_4549_1_2666 p))

private theorem ec53995_4549_1_3099 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_1811 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1694 ec53995_4549_1_1811) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_1694 ec53995_4549_1_1811 Bool.false Bool.false (ec53995_4549_1_3069 p)

private theorem ec53995_4549_1_3102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_756 (ec53995_4549_1_2531 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_756 (ec53995_4549_1_607 p η C f) (ec53995_4549_1_2531 p η C f) (ec53995_4549_1_2988 p η C f)

private theorem ec53995_4549_1_3121 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) (Nat.add ec53995_4549_1_765 ec53995_4549_1_772) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3087 p (ec53995_4549_1_1410 p ec53995_4549_1_734 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_1394 p) (ec53995_4549_1_272 p) (ec53995_4549_1_667 p) ec53995_4549_1_513 ec53995_4549_1_368 (ec53995_4549_1_1405 p (ec53995_4549_1_169 p) ec53995_4549_1_456 (nat_lit 50) (ec53995_4549_1_1387 p ec53995_4549_1_74 (ec53995_4549_1_169 p) (ec53995_4549_1_955 p) (ec53995_4549_1_1385 p))) (ec53995_4549_1_1402 p ec53995_4549_1_17 (ec53995_4549_1_667 p) ec53995_4549_1_395 (ec53995_4549_1_1979 p)) (ec53995_4549_1_544 p)))

private theorem ec53995_4549_1_3123 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) ec53995_4549_1_66 ec53995_4549_1_1049 → @Eq Real ec53995_4549_1_66 ec53995_4549_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1663 ec53995_4549_1_1049) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2342 p ec53995_4549_1_346 ec53995_4549_1_66 ec53995_4549_1_1663 ec53995_4549_1_1049 (ec53995_4549_1_3089 p)

private theorem ec53995_4549_1_3129 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_965 p) ec53995_4549_1_644) (Nat.add ec53995_4549_1_1208 ec53995_4549_1_970) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4549_1_2340 p) (ec53995_4549_1_965 p) ec53995_4549_1_644 ec53995_4549_1_1208 ec53995_4549_1_970 (ec53995_4549_1_2339 p ec53995_4549_1_593 (ec53995_4549_1_965 p) (ec53995_4549_1_2049 p) (ec53995_4549_1_2641 p)) (ec53995_4549_1_2843 p)

private theorem ec53995_4549_1_3144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_243 (ec53995_4549_1_713 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) (Nat.add ec53995_4549_1_765 ec53995_4549_1_772) ec53995_4549_1_243 (ec53995_4549_1_713 p) (Nat.mul (nat_lit 87975) ec53995_4549_1_304) (Nat.mul (nat_lit 128) ec53995_4549_1_405) (ec53995_4549_1_1407 p ec53995_4549_1_146 ec53995_4549_1_304 (nat_lit 87975) (ec53995_4549_1_1402 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 756024)) (ec53995_4549_1_2134 p))) (ec53995_4549_1_1405 p (ec53995_4549_1_667 p) ec53995_4549_1_405 (nat_lit 128) (ec53995_4549_1_1387 p ec53995_4549_1_17 (ec53995_4549_1_667 p) ec53995_4549_1_395 (ec53995_4549_1_1979 p))) (nat_lit 1) ((by decide +kernel)) (ec53995_4549_1_3121 p)

private theorem ec53995_4549_1_3156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_67 ec53995_4549_1_620 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_940 ec53995_4549_1_1160) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2847 p (ec53995_4549_1_2339 p ec53995_4549_1_506 ec53995_4549_1_67 (ec53995_4549_1_1954 p) (ec53995_4549_1_2657 p))

private theorem ec53995_4549_1_3157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_940 ec53995_4549_1_1160) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3156 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec53995_4549_1_3163 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec53995_4549_1_647 ec53995_4549_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_979 ec53995_4549_1_1218) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2891 p (ec53995_4549_1_2350 p ec53995_4549_1_64 ec53995_4549_1_1190 (nat_lit 256) (ec53995_4549_1_2339 p ec53995_4549_1_565 ec53995_4549_1_64 (ec53995_4549_1_2001 p) (ec53995_4549_1_2649 p)))

private theorem ec53995_4549_1_3164 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_979 ec53995_4549_1_1218) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3163 p ec53995_4549_1_442

private theorem ec53995_4549_1_3167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ (nat_lit 2879999)) ec53995_4549_1_1588) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2344 p ec53995_4549_1_1588 Bool.false (nat_lit 2879999) (ec53995_4549_1_3157 p)

private theorem ec53995_4549_1_3177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) (Nat.add ec53995_4549_1_417 ec53995_4549_1_515) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1645 p) ec53995_4549_1_243 (ec53995_4549_1_713 p) ec53995_4549_1_417 ec53995_4549_1_515 (ec53995_4549_1_1657 p ec53995_4549_1_146 ec53995_4549_1_256 (nat_lit 87975) (ec53995_4549_1_1650 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 705336)) (ec53995_4549_1_2233 p))) (ec53995_4549_1_1655 p (ec53995_4549_1_667 p) ec53995_4549_1_491 (nat_lit 128) (ec53995_4549_1_1653 p ec53995_4549_1_84 (ec53995_4549_1_667 p) (ec53995_4549_1_1296 p) (ec53995_4549_1_1646 p))) (ec53995_4549_1_3144 p)

private theorem ec53995_4549_1_3180 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) (Nat.mul (Nat.succ (nat_lit 1)) ec53995_4549_1_726) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1659 p ec53995_4549_1_726 Bool.true (nat_lit 1) (ec53995_4549_1_3177 p)

private theorem ec53995_4549_1_3187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) ec53995_4549_1_764 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) (Nat.add ec53995_4549_1_773 ec53995_4549_1_764) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1645 p) ec53995_4549_1_773 ec53995_4549_1_764 Bool.true Bool.false (ec53995_4549_1_3180 p)

private theorem ec53995_4549_1_3188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ (nat_lit 11249)) ec53995_4549_1_1628) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2344 p ec53995_4549_1_1628 Bool.false (nat_lit 11249) (ec53995_4549_1_3164 p)

private theorem ec53995_4549_1_3195 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1782 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_719) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_719 (ec53995_4549_1_1782 p C f) (ec53995_4549_1_2521 p η C f) (ec53995_4549_1_3102 p η C f)

private theorem ec53995_4549_1_3197 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_719 (ec53995_4549_1_2521 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_719 (ec53995_4549_1_1782 p C f) (ec53995_4549_1_2521 p η C f) (ec53995_4549_1_3102 p η C f)

private theorem ec53995_4549_1_3209 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_877 p)) (ec53995_4549_1_840 ec53995_4549_1_173) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 97590564) ec53995_4549_1_824 (Nat.add (Nat.add ec53995_4549_1_2410 ec53995_4549_1_2428) (Nat.mul (Nat.succ n) (Nat.add (ec53995_4549_1_840 ec53995_4549_1_173) (Nat.add ec53995_4549_1_1208 ec53995_4549_1_970))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (Nat.add ec53995_4549_1_2410 ec53995_4549_1_2428) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_1414 p) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p) (Nat.add ec53995_4549_1_2410 ec53995_4549_1_2428) (ec53995_4549_1_1414 p) (ec53995_4549_1_877 p) (Nat.add ec53995_4549_1_1208 ec53995_4549_1_970) (ec53995_4549_1_840 ec53995_4549_1_173) (ec53995_4549_1_3129 p)

private theorem ec53995_4549_1_3211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_1700 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1656 ec53995_4549_1_1700) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_1656 ec53995_4549_1_1700 Bool.false Bool.false (ec53995_4549_1_3188 p)

private theorem ec53995_4549_1_3227 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) (Nat.add ec53995_4549_1_773 ec53995_4549_1_764) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3187 p (ec53995_4549_1_1659 p ec53995_4549_1_720 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_1645 p) (ec53995_4549_1_709 p) (ec53995_4549_1_965 p) ec53995_4549_1_511 ec53995_4549_1_350 (ec53995_4549_1_1657 p (ec53995_4549_1_667 p) ec53995_4549_1_468 (nat_lit 2) (ec53995_4549_1_1650 p ec53995_4549_1_84 (ec53995_4549_1_667 p) (ec53995_4549_1_1296 p) (ec53995_4549_1_1646 p))) (ec53995_4549_1_1653 p ec53995_4549_1_49 (ec53995_4549_1_965 p) ec53995_4549_1_366 (ec53995_4549_1_2136 p)) (ec53995_4549_1_836 p)))

private theorem ec53995_4549_1_3229 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) (ec53995_4549_1_676 p))) (Nat.add ec53995_4549_1_895 ec53995_4549_1_1005) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2883 p (ec53995_4549_1_2740 p)

private theorem ec53995_4549_1_3232 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1771 ec53995_4549_1_1814) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2945 p (ec53995_4549_1_2344 p ec53995_4549_1_1798 Bool.false (nat_lit 479999) (ec53995_4549_1_2345 p (ec53995_4549_1_208 p) (ec53995_4549_1_169 p) ec53995_4549_1_1303 ec53995_4549_1_1425 (ec53995_4549_1_2337 p ec53995_4549_1_649 (ec53995_4549_1_208 p) (ec53995_4549_1_2152 p) (ec53995_4549_1_2618 p)) (ec53995_4549_1_2549 p) (ec53995_4549_1_2423 p)))

private theorem ec53995_4549_1_3249 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2340 p) (ec53995_4549_1_877 p) ec53995_4549_1_976 → @Eq Real (ec53995_4549_1_877 p) (ec53995_4549_1_803 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1545 ec53995_4549_1_976) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2342 p (ec53995_4549_1_803 p) (ec53995_4549_1_877 p) ec53995_4549_1_1545 ec53995_4549_1_976 (ec53995_4549_1_3229 p)

private theorem ec53995_4549_1_3255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_243 (ec53995_4549_1_1028 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) (Nat.add ec53995_4549_1_773 ec53995_4549_1_764) ec53995_4549_1_243 (ec53995_4549_1_1028 p) (Nat.mul (nat_lit 87975) ec53995_4549_1_290) (Nat.mul (nat_lit 64) ec53995_4549_1_371) (ec53995_4549_1_1655 p ec53995_4549_1_146 ec53995_4549_1_290 (nat_lit 87975) (ec53995_4549_1_1653 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 705336)) (ec53995_4549_1_2233 p))) (ec53995_4549_1_1657 p (ec53995_4549_1_965 p) ec53995_4549_1_371 (nat_lit 64) (ec53995_4549_1_1650 p ec53995_4549_1_49 (ec53995_4549_1_965 p) ec53995_4549_1_366 (ec53995_4549_1_2136 p))) (nat_lit 1) ((by decide +kernel)) (ec53995_4549_1_3227 p)

private theorem ec53995_4549_1_3256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_1854 p C f) ec53995_4549_1_1619 → @Eq Real (ec53995_4549_1_1782 p C f) (ec53995_4549_1_1854 p C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1438 ec53995_4549_1_1619) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2574 p η C f (ec53995_4549_1_1782 p C f) (ec53995_4549_1_1854 p C f) ec53995_4549_1_1438 ec53995_4549_1_1619 (ec53995_4549_1_3195 p η C f)

private theorem ec53995_4549_1_3258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_2071 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_2088 ec53995_4549_1_2071) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_2088 ec53995_4549_1_2071 Bool.false Bool.false (ec53995_4549_1_3232 p)

private theorem ec53995_4549_1_3275 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_937 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_693) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_693 (ec53995_4549_1_937 p) (ec53995_4549_1_2512 p η C f) (ec53995_4549_1_3197 p η C f)

private theorem ec53995_4549_1_3276 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_937 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_693) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_693 (ec53995_4549_1_937 p) (ec53995_4549_1_2512 p η C f) (ec53995_4549_1_3197 p η C f)

private theorem ec53995_4549_1_3279 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_693 (ec53995_4549_1_2512 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_693 (ec53995_4549_1_937 p) (ec53995_4549_1_2512 p η C f) (ec53995_4549_1_3197 p η C f)

private theorem ec53995_4549_1_3283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.add ec53995_4549_1_465 ec53995_4549_1_584) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1764 p ec53995_4549_1_243 (ec53995_4549_1_1028 p) ec53995_4549_1_465 ec53995_4549_1_584 (ec53995_4549_1_1761 p ec53995_4549_1_146 ec53995_4549_1_392 (nat_lit 87975) (ec53995_4549_1_1755 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3687960)) (ec53995_4549_1_2364 p))) (ec53995_4549_1_1765 p (ec53995_4549_1_965 p) ec53995_4549_1_563 (nat_lit 64) (ec53995_4549_1_1752 p ec53995_4549_1_193 (ec53995_4549_1_965 p) ec53995_4549_1_1206 (ec53995_4549_1_1751 p))) (ec53995_4549_1_3255 p)

private theorem ec53995_4549_1_3284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.mul (Nat.succ (nat_lit 9)) ec53995_4549_1_823) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1760 p ec53995_4549_1_823 Bool.true (nat_lit 9) (ec53995_4549_1_3283 p)

private theorem ec53995_4549_1_3286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) ec53995_4549_1_540 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.add ec53995_4549_1_878 ec53995_4549_1_540) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1759 p ec53995_4549_1_878 ec53995_4549_1_540 Bool.true Bool.true (ec53995_4549_1_3284 p)

private theorem ec53995_4549_1_3299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_217 ec53995_4549_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_888 ec53995_4549_1_983) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2932 p (ec53995_4549_1_2844 p)

private theorem ec53995_4549_1_3300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_888 ec53995_4549_1_983) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3299 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec53995_4549_1_3317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ (nat_lit 95488)) ec53995_4549_1_1533) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2344 p ec53995_4549_1_1533 Bool.true (nat_lit 95488) (ec53995_4549_1_3300 p)

private theorem ec53995_4549_1_3318 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 131072) (ec53995_4549_1_937 p))) (Nat.mul (nat_lit 131072) ec53995_4549_1_1428) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2578 p η C f (ec53995_4549_1_937 p) ec53995_4549_1_1428 (nat_lit 131072) (ec53995_4549_1_3275 p η C f)

private theorem ec53995_4549_1_3323 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.add ec53995_4549_1_878 ec53995_4549_1_540) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3286 p (ec53995_4549_1_1760 p ec53995_4549_1_454 Bool.true (nat_lit 851077) (ec53995_4549_1_1764 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_1756 p)) (ec53995_4549_1_2394 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53995_4549_1_3363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_645 (ec53995_4549_1_2416 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_645 (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2416 p η C f) (ec53995_4549_1_3279 p η C f)

private theorem ec53995_4549_1_3364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1758 ec53995_4549_1_1783) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2959 p (ec53995_4549_1_2907 p)

private theorem ec53995_4549_1_3394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_838 p) ec53995_4549_1_1494 → @LT.lt Real Real.instLT (ec53995_4549_1_981 p) (ec53995_4549_1_838 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1437 ec53995_4549_1_1494) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2579 p η C f (ec53995_4549_1_981 p) (ec53995_4549_1_838 p) ec53995_4549_1_1437 ec53995_4549_1_1494 (ec53995_4549_1_3318 p η C f)

private theorem ec53995_4549_1_3395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_2064 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_2078 ec53995_4549_1_2064) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_2078 ec53995_4549_1_2064 Bool.false Bool.false (ec53995_4549_1_3364 p)

private theorem ec53995_4549_1_3396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_66 ec53995_4549_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1663 ec53995_4549_1_1049) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3123 p (ec53995_4549_1_2696 p)

private theorem ec53995_4549_1_3397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1663 ec53995_4549_1_1049) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3396 p ec53995_4549_1_437

private theorem ec53995_4549_1_3427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ (nat_lit 479999)) ec53995_4549_1_1892) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2344 p ec53995_4549_1_1892 Bool.false (nat_lit 479999) (ec53995_4549_1_3397 p)

private theorem ec53995_4549_1_3431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1826 ec53995_4549_1_1612) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_1826 ec53995_4549_1_1612 Bool.false Bool.false (ec53995_4549_1_2344 p ec53995_4549_1_1819 Bool.false (nat_lit 1599) (ec53995_4549_1_2348 p (ec53995_4549_1_667 p) (ec53995_4549_1_272 p) ec53995_4549_1_1326 ec53995_4549_1_1442 (ec53995_4549_1_2337 p ec53995_4549_1_684 (ec53995_4549_1_667 p) (ec53995_4549_1_2170 p) (ec53995_4549_1_2612 p)) (ec53995_4549_1_2350 p (ec53995_4549_1_169 p) ec53995_4549_1_1425 (nat_lit 50) (ec53995_4549_1_2549 p)) (ec53995_4549_1_544 p))) (ec53995_4549_1_3167 p)

private theorem ec53995_4549_1_3467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_1702 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1900 ec53995_4549_1_1702) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_1900 ec53995_4549_1_1702 Bool.false Bool.false (ec53995_4549_1_3427 p)

private theorem ec53995_4549_1_3475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_623 (ec53995_4549_1_2400 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_623 (ec53995_4549_1_1433 p η) (ec53995_4549_1_2400 p η C f) (ec53995_4549_1_3363 p η C f)

private theorem ec53995_4549_1_3483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.add ec53995_4549_1_1215 ec53995_4549_1_1219) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1759 p ec53995_4549_1_1215 ec53995_4549_1_1219 Bool.true Bool.true (ec53995_4549_1_1759 p ec53995_4549_1_579 ec53995_4549_1_844 Bool.false Bool.true (ec53995_4549_1_1760 p ec53995_4549_1_505 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_1756 p) ec53995_4549_1_222 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_449 (nat_lit 0) (ec53995_4549_1_1755 p ec53995_4549_1_30 ec53995_4549_1_222 ec53995_4549_1_390 (ec53995_4549_1_2271 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4549_1_1756 p)) ec53995_4549_1_432)) (ec53995_4549_1_1760 p ec53995_4549_1_780 Bool.true (nat_lit 4095) (ec53995_4549_1_1764 p ec53995_4549_1_643 ec53995_4549_1_242 ec53995_4549_1_553 ec53995_4549_1_488 (ec53995_4549_1_1761 p ec53995_4549_1_620 ec53995_4549_1_512 (nat_lit 10) (ec53995_4549_1_1755 p ec53995_4549_1_72 ec53995_4549_1_620 ec53995_4549_1_675 (ec53995_4549_1_2160 p))) (ec53995_4549_1_1765 p ec53995_4549_1_146 ec53995_4549_1_378 (nat_lit 7) (ec53995_4549_1_2394 p)) ec53995_4549_1_2479))) (ec53995_4549_1_3323 p)

private theorem ec53995_4549_1_3539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_811 (ec53995_4549_1_965 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) (Nat.add ec53995_4549_1_1215 ec53995_4549_1_1219) ec53995_4549_1_811 (ec53995_4549_1_965 p) (Nat.add ec53995_4549_1_460 ec53995_4549_1_548) (ec53995_4549_1_342 ec53995_4549_1_193) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4549_1_1756 p) ec53995_4549_1_222 ec53995_4549_1_639 ec53995_4549_1_460 ec53995_4549_1_548 (ec53995_4549_1_1752 p ec53995_4549_1_30 ec53995_4549_1_222 ec53995_4549_1_390 (ec53995_4549_1_2271 p)) (ec53995_4549_1_1765 p ec53995_4549_1_620 ec53995_4549_1_518 (nat_lit 64) (ec53995_4549_1_1752 p ec53995_4549_1_72 ec53995_4549_1_620 ec53995_4549_1_675 (ec53995_4549_1_2160 p)))) (ec53995_4549_1_1755 p ec53995_4549_1_193 (ec53995_4549_1_965 p) ec53995_4549_1_1206 (ec53995_4549_1_1751 p)) (nat_lit 639) ((by decide +kernel)) (ec53995_4549_1_3483 p)

private theorem ec53995_4549_1_3545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_588 (ec53995_4549_1_2366 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_588 (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_2366 p η C f) (ec53995_4549_1_3475 p η C f)

private theorem ec53995_4549_1_3550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 97590564) ec53995_4549_1_824 (Nat.add (Nat.add ec53995_4549_1_2410 ec53995_4549_1_2428) (Nat.mul (Nat.succ n) (Nat.add (ec53995_4549_1_840 ec53995_4549_1_173) (Nat.add ec53995_4549_1_1208 ec53995_4549_1_970))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (Nat.add ec53995_4549_1_2410 ec53995_4549_1_2428) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_1414 p) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3209 p (ec53995_4549_1_2779 p)

private theorem ec53995_4549_1_3551 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 97590564) ec53995_4549_1_824 (Nat.add (Nat.add ec53995_4549_1_2410 ec53995_4549_1_2428) (Nat.mul (Nat.succ (nat_lit 799)) (Nat.add (ec53995_4549_1_840 ec53995_4549_1_173) (Nat.add ec53995_4549_1_1208 ec53995_4549_1_970))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (Nat.add ec53995_4549_1_2410 ec53995_4549_1_2428) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_1414 p) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3550 p (nat_lit 799)

private theorem ec53995_4549_1_3552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 97590564) ec53995_4549_1_824 (ec53995_4549_1_2321 p)) (Nat.add ec53995_4549_1_2410 ec53995_4549_1_2428) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_1414 p) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3551 p ((by decide +kernel))

private theorem ec53995_4549_1_3568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_4549_1_937 p) ec53995_4549_1_223 → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_4549_1_937 p) ec53995_4549_1_223) (ec53995_4549_1_965 p) ec53995_4549_1_811 (ec53995_4549_1_77 (nat_lit 64) (ec53995_4549_1_937 p) ec53995_4549_1_146 (ec53995_4549_1_2431 p)) (ec53995_4549_1_3539 p)

private theorem ec53995_4549_1_3569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_223 (ec53995_4549_1_937 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_4549_1_937 p) ec53995_4549_1_223 (ec53995_4549_1_3568 p)

private theorem ec53995_4549_1_3587 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4549_1_877 p) (ec53995_4549_1_803 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1545 ec53995_4549_1_976) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3249 p (ec53995_4549_1_2780 p)

private theorem ec53995_4549_1_3598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_552 (ec53995_4549_1_2355 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_552 (ec53995_4549_1_383 p C f) (ec53995_4549_1_2355 p η C f) (ec53995_4549_1_3545 p η C f)

private theorem ec53995_4549_1_3627 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1545 ec53995_4549_1_976) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3587 p (ec53995_4549_1_2581 p)

private theorem ec53995_4549_1_3636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.mul (Nat.succ (nat_lit 799)) ec53995_4549_1_1797) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2344 p ec53995_4549_1_1797 Bool.false (nat_lit 799) (ec53995_4549_1_3627 p)

private theorem ec53995_4549_1_3652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_510 (ec53995_4549_1_2311 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_510 (ec53995_4549_1_1426 p) (ec53995_4549_1_2311 p η C f) (ec53995_4549_1_3598 p η C f)

private theorem ec53995_4549_1_3676 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1656 ec53995_4549_1_1700) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3211 p (ec53995_4549_1_3040 p)

private theorem ec53995_4549_1_3690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_470 (ec53995_4549_1_2169 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_470 (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_2169 p C f) (ec53995_4549_1_3652 p η C f)

private theorem ec53995_4549_1_3701 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_2110 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_2036 ec53995_4549_1_2110) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_2036 ec53995_4549_1_2110 Bool.false Bool.false (ec53995_4549_1_3676 p)

private theorem ec53995_4549_1_3710 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT (ec53995_4549_1_981 p) (ec53995_4549_1_838 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1437 ec53995_4549_1_1494) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3394 p η C f (ec53995_4549_1_2861 p η C f)

private theorem ec53995_4549_1_3718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_956 ec53995_4549_1_1550) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2967 p (ec53995_4549_1_3317 p)

private theorem ec53995_4549_1_3727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_396 (ec53995_4549_1_2094 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_396 (ec53995_4549_1_1519 p) (ec53995_4549_1_2094 p C f) (ec53995_4549_1_3690 p η C f)

private theorem ec53995_4549_1_3731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_2117 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1796 ec53995_4549_1_2117) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_1796 ec53995_4549_1_2117 Bool.true Bool.false (ec53995_4549_1_3718 p)

private theorem ec53995_4549_1_3743 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_1393 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_315) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_315 (ec53995_4549_1_1393 p C f) (ec53995_4549_1_1965 p C f) (ec53995_4549_1_3727 p η C f)

private theorem ec53995_4549_1_3745 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_315 (ec53995_4549_1_1965 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_315 (ec53995_4549_1_1393 p C f) (ec53995_4549_1_1965 p C f) (ec53995_4549_1_3727 p η C f)

private theorem ec53995_4549_1_3755 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec53995_4549_1_1393 p C f)) (Nat.mul (nat_lit 10000) ec53995_4549_1_1139) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2577 p η C f (ec53995_4549_1_1393 p C f) ec53995_4549_1_1139 (nat_lit 10000) (ec53995_4549_1_3743 p η C f)

private theorem ec53995_4549_1_3761 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_1583 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_179) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_179 (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1497 p C f) (ec53995_4549_1_3745 p η C f)

private theorem ec53995_4549_1_3763 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_179 (ec53995_4549_1_1497 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_179 (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1497 p C f) (ec53995_4549_1_3745 p η C f)

private theorem ec53995_4549_1_3764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1583 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_179) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_179 (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1497 p C f) (ec53995_4549_1_3745 p η C f)

private theorem ec53995_4549_1_3778 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_79 (ec53995_4549_1_613 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_79 (ec53995_4549_1_1067 p C f) (ec53995_4549_1_613 p) (ec53995_4549_1_3763 p η C f)

private theorem ec53995_4549_1_3781 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_1067 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_79) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_79 (ec53995_4549_1_1067 p C f) (ec53995_4549_1_613 p) (ec53995_4549_1_3763 p η C f)

private theorem ec53995_4549_1_3787 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_1418 p C f) ec53995_4549_1_1200 → @Eq Real (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1418 p C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1089 ec53995_4549_1_1200) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2574 p η C f (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1418 p C f) ec53995_4549_1_1089 ec53995_4549_1_1200 (ec53995_4549_1_3764 p η C f)

private theorem ec53995_4549_1_3794 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1900 ec53995_4549_1_1702) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3467 p (ec53995_4549_1_3086 p)

private theorem ec53995_4549_1_3817 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_6 ec53995_4549_1_397 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_6 (ec53995_4549_1_112 p) ec53995_4549_1_397 (ec53995_4549_1_3778 p η C f)

private theorem ec53995_4549_1_3823 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_1583 p C f) ec53995_4549_1_1088 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1067 p C f) (ec53995_4549_1_1583 p C f)) (Nat.add ec53995_4549_1_1051 ec53995_4549_1_1088) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2572 p η C f (ec53995_4549_1_1067 p C f) (ec53995_4549_1_1583 p C f) ec53995_4549_1_1051 ec53995_4549_1_1088 (ec53995_4549_1_3781 p η C f)

private theorem ec53995_4549_1_3850 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27524823060985877052395094016)) (ec53995_4549_1_3817 p η C f)

private theorem ec53995_4549_1_3871 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53995_4549_1_146)) (Nat.mul (nat_lit 18446744073709551616) ec53995_4549_1_978) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2578 p η C f ec53995_4549_1_146 ec53995_4549_1_978 (nat_lit 18446744073709551616) (ec53995_4549_1_3850 p η C f)

private theorem ec53995_4549_1_3880 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_937 p) ec53995_4549_1_1420 → @LT.lt Real Real.instLT ec53995_4549_1_223 (ec53995_4549_1_937 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1013 ec53995_4549_1_1420) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2579 p η C f ec53995_4549_1_223 (ec53995_4549_1_937 p) ec53995_4549_1_1013 ec53995_4549_1_1420 (ec53995_4549_1_3871 p η C f)

private theorem ec53995_4549_1_3881 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1694 ec53995_4549_1_1811) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3099 p (ec53995_4549_1_3636 p)

private theorem ec53995_4549_1_3885 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_1796 ec53995_4549_1_2117) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3731 p (ec53995_4549_1_2957 p)

private theorem ec53995_4549_1_3889 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_2261 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_2208 ec53995_4549_1_2261) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_2208 ec53995_4549_1_2261 Bool.true Bool.false (ec53995_4549_1_3885 p)

private theorem ec53995_4549_1_3894 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_2078 ec53995_4549_1_2064) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3395 p (ec53995_4549_1_3431 p)

private theorem ec53995_4549_1_4049 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_2088 ec53995_4549_1_2071) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3258 p (ec53995_4549_1_3881 p)

private theorem ec53995_4549_1_4055 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT ec53995_4549_1_223 (ec53995_4549_1_937 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1013 ec53995_4549_1_1420) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3880 p η C f (ec53995_4549_1_3276 p η C f)

private theorem ec53995_4549_1_4086 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_2036 ec53995_4549_1_2110) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3701 p (ec53995_4549_1_3794 p)

private theorem ec53995_4549_1_4091 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_2269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_2260 ec53995_4549_1_2269) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_2260 ec53995_4549_1_2269 Bool.false Bool.false (ec53995_4549_1_4086 p)

private theorem ec53995_4549_1_4100 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1418 p C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1089 ec53995_4549_1_1200) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3787 p η C f (ec53995_4549_1_3755 p η C f)

private theorem ec53995_4549_1_4105 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1089 ec53995_4549_1_1200) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4100 p η C f (ec53995_4549_1_2391 p C f)

private theorem ec53995_4549_1_4113 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1067 p C f) (ec53995_4549_1_1583 p C f)) (Nat.add ec53995_4549_1_1051 ec53995_4549_1_1088) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3823 p η C f (ec53995_4549_1_3761 p η C f)

private theorem ec53995_4549_1_4115 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1665) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_1665 Bool.false (nat_lit 8191) (ec53995_4549_1_4105 p η C f)

private theorem ec53995_4549_1_4137 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1013 ec53995_4549_1_1420) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4055 p η C f (ec53995_4549_1_3569 p)

private theorem ec53995_4549_1_4144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 373030911)) ec53995_4549_1_1730) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_1730 Bool.true (nat_lit 373030911) (ec53995_4549_1_4137 p η C f)

private theorem ec53995_4549_1_4145 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_2208 ec53995_4549_1_2261) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3889 p (ec53995_4549_1_3894 p)

private theorem ec53995_4549_1_4149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) ec53995_4549_1_1885 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1744 ec53995_4549_1_1885) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2575 p η C f ec53995_4549_1_1744 ec53995_4549_1_1885 Bool.true Bool.true (ec53995_4549_1_4144 p η C f)

private theorem ec53995_4549_1_4151 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) ec53995_4549_1_2428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_2410 ec53995_4549_1_2428) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2347 p ec53995_4549_1_2410 ec53995_4549_1_2428 Bool.true Bool.false (ec53995_4549_1_4145 p)

private theorem ec53995_4549_1_4153 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1782 p C f) (ec53995_4549_1_1854 p C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1438 ec53995_4549_1_1619) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3256 p η C f (ec53995_4549_1_4113 p η C f)

private theorem ec53995_4549_1_4156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1438 ec53995_4549_1_1619) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4153 p η C f (ec53995_4549_1_2472 p C f)

private theorem ec53995_4549_1_4160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1945) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_1945 Bool.false (nat_lit 8191) (ec53995_4549_1_4156 p η C f)

private theorem ec53995_4549_1_4163 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) ec53995_4549_1_1696 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1951 ec53995_4549_1_1696) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2575 p η C f ec53995_4549_1_1951 ec53995_4549_1_1696 Bool.false Bool.false (ec53995_4549_1_4160 p η C f)

private theorem ec53995_4549_1_4193 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_2260 ec53995_4549_1_2269) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_4091 p (ec53995_4549_1_4049 p)

private theorem ec53995_4549_1_4211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1951 ec53995_4549_1_1696) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4163 p η C f (ec53995_4549_1_4115 p η C f)

private theorem ec53995_4549_1_4214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) ec53995_4549_1_2115 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_2118 ec53995_4549_1_2115) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2575 p η C f ec53995_4549_1_2118 ec53995_4549_1_2115 Bool.false Bool.true (ec53995_4549_1_4211 p η C f)

private theorem ec53995_4549_1_4277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2340 p) (Nat.add ec53995_4549_1_2410 ec53995_4549_1_2428) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_4151 p (ec53995_4549_1_4193 p)

private theorem ec53995_4549_1_4281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_4549_1_1414 p) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3552 p (ec53995_4549_1_4277 p)

private theorem ec53995_4549_1_4282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), ec53995_4549_1_845 p (ec53995_4549_1_981 p) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec53995_4549_1_845 p (ec53995_4549_1_981 p)) (ec53995_4549_1_877 p) (ec53995_4549_1_1414 p) (ec53995_4549_1_950 p (ec53995_4549_1_937 p) (ec53995_4549_1_2580 p)) (ec53995_4549_1_4281 p)

private theorem ec53995_4549_1_4283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_4549_1_981 p) (ec53995_4549_1_838 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_861 p (ec53995_4549_1_981 p) (ec53995_4549_1_4282 p)

private theorem ec53995_4549_1_4284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1437 ec53995_4549_1_1494) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3710 p η C f (ec53995_4549_1_4283 p)

private theorem ec53995_4549_1_4287 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 4494)) ec53995_4549_1_1872) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_1872 Bool.true (nat_lit 4494) (ec53995_4549_1_4284 p η C f)

private theorem ec53995_4549_1_4296 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1744 ec53995_4549_1_1885) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4149 p η C f (ec53995_4549_1_4287 p η C f)

private theorem ec53995_4549_1_4309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_2118 ec53995_4549_1_2115) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4214 p η C f (ec53995_4549_1_4296 p η C f)

private theorem ec53995_4549_1_4310_q846_oai :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) ec53995_4549_1_2383 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_2316 ec53995_4549_1_2383) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2575 p η C f ec53995_4549_1_2316 ec53995_4549_1_2383 Bool.true Bool.true (ec53995_4549_1_4309 p η C f)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4310_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4310_q846_oai
