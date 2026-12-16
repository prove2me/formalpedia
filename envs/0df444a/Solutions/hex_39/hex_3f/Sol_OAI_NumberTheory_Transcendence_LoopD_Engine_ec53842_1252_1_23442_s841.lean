-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23442_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:48:00.408764+00:00
-- url     : https://prove2.me/submissions/30a3ec44-31e6-4ae0-8d5f-15646367593a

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
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_49.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_2d.hex_64.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_20120_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

private theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x +ₗ K b n d) ∧
    (x < 0 → L b z = L b x +ₗ K b n d) := by
  unfold Scale at h
  rw [h, Lsign, RealTerm.add, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

end Scale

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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem rfl' (x : ℝ) : x = x := rfl
theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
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

private theorem ec53842_1252_1_910 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_1252_1_576 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec53842_1252_1_576

private theorem ec53842_1252_1_976 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → @LE.le Real Real.instLE ec53842_1252_1_576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576

private theorem ec53842_1252_1_1335 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_1252_1_886

private theorem ec53842_1252_1_2904 :
    @Eq Real ec53842_1252_1_2813 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec53842_1252_1_2813

private theorem ec53842_1252_1_2906 :
    ∀ (y a b c : Real), @Eq Real ec53842_1252_1_2813 a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y) c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge ec53842_1252_1_2813

private theorem ec53842_1252_1_2907 :
    ∀ (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec53842_1252_1_2813

private theorem ec53842_1252_1_2921 :
    ∀ (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y) b → @Eq Real x y → @Eq Real a b :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist ec53842_1252_1_2813

private theorem ec53842_1252_1_3593 :
    ∀ (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_576 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 ec53842_1252_1_576) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec53842_1252_1_2813 ec53842_1252_1_576

private theorem ec53842_1252_1_11749 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_1252_1_379)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_1252_1_379) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_1252_1_379

private theorem ec53842_1252_1_11919 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11935 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_1335 (ec53842_1252_1_11744 s)).2

private theorem ec53842_1252_1_11983 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11923 s)

private theorem ec53842_1252_1_12020 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_11908 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_11908 s)

private theorem ec53842_1252_1_12053 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).2

private theorem ec53842_1252_1_12059 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).1

private theorem ec53842_1252_1_12065 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11935 s).2.1

private theorem ec53842_1252_1_12293 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11970 s)

private theorem ec53842_1252_1_12470 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_379 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12571 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12470 s).2.1

private theorem ec53842_1252_1_13540 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_13420 ι ec_h0 C c d) ec53842_1252_1_354)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_13420 ι ec_h0 C c d)) ec53842_1252_1_354) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_13420 ι ec_h0 C c d) ec53842_1252_1_354

private theorem ec53842_1252_1_13795 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13535 ι ec_h0 C c d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13535 ι ec_h0 C c d) → @LE.le Real Real.instLE (ec53842_1252_1_13535 ι ec_h0 C c d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_13837 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (ec53842_1252_1_13795 ι ec_h0 C c d).2.1

private theorem ec53842_1252_1_14813 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13580 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13613 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_13580 ι ec_h0 C c d) (ec53842_1252_1_13613 ι ec_h0 C c d) (ec53842_1252_1_13540 ι ec_h0 C c d)

private theorem ec53842_1252_1_15419 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12128 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11944 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_12128 s) (ec53842_1252_1_11944 s) (ec53842_1252_1_2921 (ec53842_1252_1_11908 s) (ec53842_1252_1_11825 s) (ec53842_1252_1_12128 s) (ec53842_1252_1_11944 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_3572 (ec53842_1252_1_11908 s)) (ec53842_1252_1_12128 s) (ec53842_1252_1_12258 s) (ec53842_1252_1_2906 (ec53842_1252_1_11908 s) ec53842_1252_1_4156 (ec53842_1252_1_12074 s) (ec53842_1252_1_12258 s) ec53842_1252_1_2904 (ec53842_1252_1_12020 s) (ec53842_1252_1_3593 (ec53842_1252_1_12074 s) (ec53842_1252_1_12074 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12074 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_11908 s) ec53842_1252_1_2813 (ec53842_1252_1_12074 s) ec53842_1252_1_4156 (ec53842_1252_1_12258 s) (ec53842_1252_1_12020 s) ec53842_1252_1_2904 (ec53842_1252_1_2907 (ec53842_1252_1_12074 s) ec53842_1252_1_576 (ec53842_1252_1_12074 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12074 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_11944 s)) (ec53842_1252_1_11749 s))

private theorem ec53842_1252_1_19684 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12293 s B

private theorem ec53842_1252_1_19766 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_910 B hB OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_19786 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_976 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_1252_1_19881 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13837 ι ec_h0 C c d

private theorem ec53842_1252_1_20044 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).1 (ec53842_1252_1_12059 s) (ec53842_1252_1_19786 B hB)

private theorem ec53842_1252_1_20051 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_888 (ec53842_1252_1_19703 s B)) (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_1252_1_888 (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_20537 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19775 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53842_1252_1_19775 s B) (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) (ec53842_1252_1_20051 s B) (@Eq.refl Bool Bool.true)).1 (ec53842_1252_1_20044 s B hB)

private theorem ec53842_1252_1_20912 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20917 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20919 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20920 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5649 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20921 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20922 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20923 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20924 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20928 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20929 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20930 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20931 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20932 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20933 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20941 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) ec53842_1252_1_576 ec53842_1252_1_6010 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_6010) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20921 ι ec_h0 C c k d s B ec53842_1252_1_576 ec53842_1252_1_6010

private theorem ec53842_1252_1_21381 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_5512 (ec53842_1252_1_20892 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_5512 ec53842_1252_1_3009 (ec53842_1252_1_20892 ι ec_h0 C c k d s B) (ec53842_1252_1_20919 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21454 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_5443 (ec53842_1252_1_20875 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_5443 (ec53842_1252_1_12466 s) (ec53842_1252_1_20875 ι ec_h0 C c k d s B) (ec53842_1252_1_21381 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21489 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_5309 (ec53842_1252_1_20858 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_5309 (ec53842_1252_1_12128 s) (ec53842_1252_1_20858 ι ec_h0 C c k d s B) (ec53842_1252_1_21454 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21490 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) (ec53842_1252_1_12128 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649 ec53842_1252_1_5309) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_5309 (ec53842_1252_1_12128 s) (ec53842_1252_1_20858 ι ec_h0 C c k d s B) (ec53842_1252_1_21454 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21517 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_5163 (ec53842_1252_1_20822 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_5163 (ec53842_1252_1_12121 s) (ec53842_1252_1_20822 ι ec_h0 C c k d s B) (ec53842_1252_1_21489 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21548 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4889 (ec53842_1252_1_20779 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_4889 (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_20779 ι ec_h0 C c k d s B) (ec53842_1252_1_21517 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21565 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) (ec53842_1252_1_11878 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649 ec53842_1252_1_4850) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_4850 (ec53842_1252_1_11878 s) (ec53842_1252_1_20744 ι ec_h0 C c k d s B) (ec53842_1252_1_21548 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21566 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4850 (ec53842_1252_1_20744 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_4850 (ec53842_1252_1_11878 s) (ec53842_1252_1_20744 ι ec_h0 C c k d s B) (ec53842_1252_1_21548 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21584 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4643 (ec53842_1252_1_20704 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_4643 (ec53842_1252_1_11923 s) (ec53842_1252_1_20704 ι ec_h0 C c k d s B) (ec53842_1252_1_21566 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21603 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4398 (ec53842_1252_1_20671 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_4398 (ec53842_1252_1_19836 ι ec_h0 d s) (ec53842_1252_1_20671 ι ec_h0 C c k d s B) (ec53842_1252_1_21584 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21622 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4223 (ec53842_1252_1_20624 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_4223 (ec53842_1252_1_19818 ι ec_h0 d s) (ec53842_1252_1_20624 ι ec_h0 C c k d s B) (ec53842_1252_1_21603 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21635 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4032 (ec53842_1252_1_20583 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_4032 (ec53842_1252_1_19880 s B) (ec53842_1252_1_20583 ι ec_h0 C c k d s B) (ec53842_1252_1_21622 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21656 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_3861 (ec53842_1252_1_20510 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_3861 (ec53842_1252_1_19893 ι ec_h0 C c d) (ec53842_1252_1_20510 ι ec_h0 C c k d s B) (ec53842_1252_1_21635 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21676 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_3719 (ec53842_1252_1_20430 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_3719 (ec53842_1252_1_19754 B) (ec53842_1252_1_20430 ι ec_h0 C c k d s B) (ec53842_1252_1_21656 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21693 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_3542 (ec53842_1252_1_20373 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_3542 ec53842_1252_1_327 (ec53842_1252_1_20373 ι ec_h0 C c k d s B) (ec53842_1252_1_21676 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21705 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_3324 (ec53842_1252_1_20270 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_3324 (ec53842_1252_1_12272 s) (ec53842_1252_1_20270 ι ec_h0 C c k d s B) (ec53842_1252_1_21693 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21718 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_2993 (ec53842_1252_1_19954 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_2993 (ec53842_1252_1_19811 s B) (ec53842_1252_1_19954 ι ec_h0 C c k d s) (ec53842_1252_1_21705 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21726 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_2769 (ec53842_1252_1_19951 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_2769 (ec53842_1252_1_19868 ι ec_h0 d s) (ec53842_1252_1_19951 ι ec_h0 C c k d s) (ec53842_1252_1_21718 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21736 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_2715 (ec53842_1252_1_20007 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_2715 (ec53842_1252_1_19888 ι ec_h0 C c d) (ec53842_1252_1_20007 ι ec_h0 C c k d s) (ec53842_1252_1_21726 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21747 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_2515 (ec53842_1252_1_19955 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_2515 (ec53842_1252_1_19851 ι ec_h0 d s) (ec53842_1252_1_19955 ι ec_h0 C c k d s) (ec53842_1252_1_21736 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21759 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_2147 (ec53842_1252_1_19727 k s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_2147 (ec53842_1252_1_19887 ι ec_h0 C c d) (ec53842_1252_1_19727 k s) (ec53842_1252_1_21747 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21766 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_1889 (ec53842_1252_1_19749 k s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_1889 (ec53842_1252_1_12169 k) (ec53842_1252_1_19749 k s) (ec53842_1252_1_21759 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21775 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_1645 (ec53842_1252_1_13957 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_1645 (ec53842_1252_1_11895 k) (ec53842_1252_1_13957 s) (ec53842_1252_1_21766 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21781 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_1227 (ec53842_1252_1_13574 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_1227 (ec53842_1252_1_12247 s) (ec53842_1252_1_13574 s) (ec53842_1252_1_21775 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21789 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2813) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5649 ec53842_1252_1_674) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_674 ec53842_1252_1_2813 (ec53842_1252_1_13390 s) (ec53842_1252_1_21781 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21790 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_674 (ec53842_1252_1_13390 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_674 ec53842_1252_1_2813 (ec53842_1252_1_13390 s) (ec53842_1252_1_21781 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21800 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5649 ec53842_1252_1_347) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_347 ec53842_1252_1_984 (ec53842_1252_1_13159 s) (ec53842_1252_1_21790 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21801 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_347 (ec53842_1252_1_13159 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_347 ec53842_1252_1_984 (ec53842_1252_1_13159 s) (ec53842_1252_1_21790 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21809 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649 ec53842_1252_1_204) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_204 ec53842_1252_1_576 (ec53842_1252_1_12778 s) (ec53842_1252_1_21801 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21810 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_204 (ec53842_1252_1_12778 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_204 ec53842_1252_1_576 (ec53842_1252_1_12778 s) (ec53842_1252_1_21801 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22064 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_9369 ec53842_1252_1_9826) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_9369 ec53842_1252_1_9826 Bool.false Bool.false (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_9314 Bool.false (nat_lit 9) (ec53842_1252_1_20923 ι ec_h0 C c k d s B (ec53842_1252_1_19902 ι ec_h0 C c d) (ec53842_1252_1_19887 ι ec_h0 C c d) ec53842_1252_1_7028 ec53842_1252_1_6749 (ec53842_1252_1_20932 ι ec_h0 C c k d s B (ec53842_1252_1_19888 ι ec_h0 C c d) ec53842_1252_1_6975 (nat_lit 10) (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_2715 (ec53842_1252_1_19888 ι ec_h0 C c d) (ec53842_1252_1_20007 ι ec_h0 C c k d s) (ec53842_1252_1_21726 ι ec_h0 C c k d s B))) (ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_2147 (ec53842_1252_1_19887 ι ec_h0 C c d) (ec53842_1252_1_19727 k s) (ec53842_1252_1_21747 ι ec_h0 C c k d s B)) (ec53842_1252_1_19881 ι ec_h0 C c d))) (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_9773 Bool.false (nat_lit 99) (ec53842_1252_1_20923 ι ec_h0 C c k d s B (ec53842_1252_1_11923 s) (ec53842_1252_1_12272 s) ec53842_1252_1_7911 ec53842_1252_1_7294 (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_4643 (ec53842_1252_1_11923 s) (ec53842_1252_1_20704 ι ec_h0 C c k d s B) (ec53842_1252_1_21566 ι ec_h0 C c k d s B)) (ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_3324 (ec53842_1252_1_12272 s) (ec53842_1252_1_20270 ι ec_h0 C c k d s B) (ec53842_1252_1_21693 ι ec_h0 C c k d s B)) (ec53842_1252_1_12053 s)))

private theorem ec53842_1252_1_22231 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10182 ec53842_1252_1_10935) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_10182 ec53842_1252_1_10935 Bool.false Bool.false (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_10138 Bool.false (nat_lit 99) (ec53842_1252_1_20924 ι ec_h0 C c k d s B (ec53842_1252_1_12121 s) (ec53842_1252_1_12128 s) ec53842_1252_1_8163 ec53842_1252_1_8187 (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_5163 (ec53842_1252_1_12121 s) (ec53842_1252_1_20822 ι ec_h0 C c k d s B) (ec53842_1252_1_21489 ι ec_h0 C c k d s B)) (ec53842_1252_1_21490 ι ec_h0 C c k d s B) (ec53842_1252_1_12065 s))) (ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_9483 ec53842_1252_1_9731 Bool.false Bool.false (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_9426 Bool.false (nat_lit 19660799) (ec53842_1252_1_20923 ι ec_h0 C c k d s B (ec53842_1252_1_12150 s) (ec53842_1252_1_12207 s) ec53842_1252_1_8071 ec53842_1252_1_5797 (ec53842_1252_1_20932 ι ec_h0 C c k d s B (ec53842_1252_1_11878 s) ec53842_1252_1_8001 (nat_lit 10000) (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_4850 (ec53842_1252_1_11878 s) (ec53842_1252_1_20744 ι ec_h0 C c k d s B) (ec53842_1252_1_21548 ι ec_h0 C c k d s B))) (ec53842_1252_1_20917 ι ec_h0 C c k d s B (nat_lit 1) (ec53842_1252_1_12207 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 950737949639244690543631748020317560)) (ec53842_1252_1_21810 ι ec_h0 C c k d s B)) (ec53842_1252_1_12571 s))) (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_9681 Bool.false (nat_lit 19660799) (ec53842_1252_1_20923 ι ec_h0 C c k d s B (ec53842_1252_1_12247 s) (ec53842_1252_1_12466 s) ec53842_1252_1_6343 ec53842_1252_1_8251 (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_1227 (ec53842_1252_1_12247 s) (ec53842_1252_1_13574 s) (ec53842_1252_1_21775 ι ec_h0 C c k d s B)) (ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_5443 (ec53842_1252_1_12466 s) (ec53842_1252_1_20875 ι ec_h0 C c k d s B) (ec53842_1252_1_21381 ι ec_h0 C c k d s B)) (ec53842_1252_1_15419 s))))

private theorem ec53842_1252_1_22241 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_6423 ec53842_1252_1_8948) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_6423 ec53842_1252_1_8948 Bool.false Bool.true (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_6265 Bool.false (nat_lit 19660899) (ec53842_1252_1_20923 ι ec_h0 C c k d s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 (nat_lit 0) ec53842_1252_1_6074 (ec53842_1252_1_20930 ι ec_h0 C c k d s B) (ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_347 ec53842_1252_1_984 (ec53842_1252_1_13159 s) (ec53842_1252_1_21790 ι ec_h0 C c k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false))) (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_8881 Bool.true (nat_lit 196618) (ec53842_1252_1_20933 ι ec_h0 C c k d s B ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_6344 ec53842_1252_1_6045 (ec53842_1252_1_20932 ι ec_h0 C c k d s B ec53842_1252_1_2813 ec53842_1252_1_6236 (nat_lit 100) (ec53842_1252_1_21789 ι ec_h0 C c k d s B)) (ec53842_1252_1_20941 ι ec_h0 C c k d s B (nat_lit 70) (ec53842_1252_1_21809 ι ec_h0 C c k d s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))

private theorem ec53842_1252_1_22243 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) ec53842_1252_1_11433 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11291 ec53842_1252_1_11433) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_11291 ec53842_1252_1_11433 Bool.false Bool.false (ec53842_1252_1_22231 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22290 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10557 ec53842_1252_1_9607) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_10557 ec53842_1252_1_9607 Bool.false Bool.false (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_10541 Bool.false (nat_lit 99) (ec53842_1252_1_20923 ι ec_h0 C c k d s B (ec53842_1252_1_19936 s B) (ec53842_1252_1_19880 s B) ec53842_1252_1_9522 ec53842_1252_1_7668 (ec53842_1252_1_20931 ι ec_h0 C c k d s B (ec53842_1252_1_19811 s B) ec53842_1252_1_327 ec53842_1252_1_7196 ec53842_1252_1_7371 (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_2993 (ec53842_1252_1_19811 s B) (ec53842_1252_1_19954 ι ec_h0 C c k d s) (ec53842_1252_1_21705 ι ec_h0 C c k d s B)) (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_3542 ec53842_1252_1_327 (ec53842_1252_1_20373 ι ec_h0 C c k d s B) (ec53842_1252_1_21676 ι ec_h0 C c k d s B))) (ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_4032 (ec53842_1252_1_19880 s B) (ec53842_1252_1_20583 ι ec_h0 C c k d s B) (ec53842_1252_1_21622 ι ec_h0 C c k d s B)) (ec53842_1252_1_20537 s B hB))) (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_9565 Bool.false (nat_lit 196607999889) (ec53842_1252_1_20922 ι ec_h0 C c k d s B (ec53842_1252_1_11895 k) (ec53842_1252_1_11878 s) ec53842_1252_1_6504 ec53842_1252_1_7958 (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_1645 (ec53842_1252_1_11895 k) (ec53842_1252_1_13957 s) (ec53842_1252_1_21766 ι ec_h0 C c k d s B)) (ec53842_1252_1_21565 ι ec_h0 C c k d s B) (ec53842_1252_1_20120_s841 ι ec_h0 C c S k genericMarker d s hs)))

private theorem ec53842_1252_1_22301 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_9342 ec53842_1252_1_9338) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_9342 ec53842_1252_1_9338 Bool.false Bool.false (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_9293 Bool.false (nat_lit 99) (ec53842_1252_1_20923 ι ec_h0 C c k d s B ec53842_1252_1_2813 ec53842_1252_1_327 ec53842_1252_1_6236 ec53842_1252_1_7356 (ec53842_1252_1_21789 ι ec_h0 C c k d s B) (ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_3542 ec53842_1252_1_327 (ec53842_1252_1_20373 ι ec_h0 C c k d s B) (ec53842_1252_1_21676 ι ec_h0 C c k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_9282 Bool.false (nat_lit 99) (ec53842_1252_1_20922 ι ec_h0 C c k d s B ec53842_1252_1_984 (ec53842_1252_1_19754 B) ec53842_1252_1_6071 ec53842_1252_1_7472 (ec53842_1252_1_21800 ι ec_h0 C c k d s B) (ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_3719 (ec53842_1252_1_19754 B) (ec53842_1252_1_20430 ι ec_h0 C c k d s B) (ec53842_1252_1_21656 ι ec_h0 C c k d s B)) (ec53842_1252_1_19766 B hB)))

private theorem ec53842_1252_1_22317 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) ec53842_1252_1_11143 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10801 ec53842_1252_1_11143) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_10801 ec53842_1252_1_11143 Bool.false Bool.false (ec53842_1252_1_22301 ι ec_h0 C c k d s B hB)

private theorem ec53842_1252_1_22675 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_6283 ec53842_1252_1_10009) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_6283 ec53842_1252_1_10009 Bool.true Bool.true (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_6084 Bool.true (nat_lit 237684487409811172416864211369327869) (ec53842_1252_1_20933 ι ec_h0 C c k d s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_6010 (ec53842_1252_1_20930 ι ec_h0 C c k d s B) (ec53842_1252_1_21809 ι ec_h0 C c k d s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_1252_1_22241 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22678 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_9498 ec53842_1252_1_10924) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_9498 ec53842_1252_1_10924 Bool.false Bool.false (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_9461 Bool.false (nat_lit 9) (ec53842_1252_1_20923 ι ec_h0 C c k d s B (ec53842_1252_1_19887 ι ec_h0 C c d) (ec53842_1252_1_19893 ι ec_h0 C c d) ec53842_1252_1_6685 ec53842_1252_1_7559 (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_2147 (ec53842_1252_1_19887 ι ec_h0 C c d) (ec53842_1252_1_19727 k s) (ec53842_1252_1_21747 ι ec_h0 C c k d s B)) (ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_3861 (ec53842_1252_1_19893 ι ec_h0 C c d) (ec53842_1252_1_20510 ι ec_h0 C c k d s B) (ec53842_1252_1_21635 ι ec_h0 C c k d s B)) (ec53842_1252_1_14813 ι ec_h0 C c d))) (ec53842_1252_1_22064 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22688 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) ec53842_1252_1_11238 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10578 ec53842_1252_1_11238) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_10578 ec53842_1252_1_11238 Bool.true Bool.false (ec53842_1252_1_22675 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23111 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10801 ec53842_1252_1_11143) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22317 ι ec_h0 C c k d s B hB (ec53842_1252_1_22290 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23228 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10578 ec53842_1252_1_11238) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22688 ι ec_h0 C c k d s B (ec53842_1252_1_22678 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23230 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) ec53842_1252_1_11567 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11444 ec53842_1252_1_11567) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_11444 ec53842_1252_1_11567 Bool.true Bool.false (ec53842_1252_1_23228 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23280 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11291 ec53842_1252_1_11433) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22243 ι ec_h0 C c k d s B (ec53842_1252_1_23111 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23440 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11444 ec53842_1252_1_11567) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23230 ι ec_h0 C c k d s B (ec53842_1252_1_23280 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23442_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) ec53842_1252_1_11672 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11643 ec53842_1252_1_11672) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_11643 ec53842_1252_1_11672 Bool.true Bool.true (ec53842_1252_1_23440 ι ec_h0 C c S k genericMarker d s hs B hB)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23442_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23442_s841_oai
