-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:06:15.489698+00:00
-- url     : https://prove2.me/submissions/c15f903d-7f77-4637-a283-a0f49095c388

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.Data.Nat.Choose.Basic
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
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_65.hex_3c.Def_OAIQ841OZ019
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_7c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s841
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
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_fb.hex_53.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s841
import Theorems.hex_c1.hex_c2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_86.hex_c2.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bit_size_s841
import Theorems.hex_67.hex_66.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_8828_1_2064_s841
import Theorems.hex_a6.hex_f3.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_8828_1_2065_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

section
variable (e : Env)

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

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

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem one : Scale 1 1 false 1 1 := by simp [Scale, sgn]

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]
theorem right (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale y 1 s n d) :
    Scale (x * y) x s n d := by rw [mul_comm]; exact left _ _ _ _ _ h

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

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

private theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = k ⋆ₗ K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

theorem Kproduct (b : Bool) (n k u v : Nat) (e : n.beq (u ^ k * v) = true)
    (p : ((1 : Nat).ble u && (1 : Nat).ble v) = true) :
    K b n 1 = (k ⋆ₗ K b u 1) +ₗ K b v 1 := by
  have hu : 0 < ((u ^ k : Nat):ℝ) := by rw [Nat.cast_pow]; exact pow_pos (pos p).1 _
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Nat.cast_mul, L_mul hu.ne' (pos p).2.ne', Kpow]
  simp [K, RealTerm.add]

theorem enclose (b : Bool) (n d l u : Nat) (p : (1 : Nat).ble n = true)
    (h : (((1 : ℕ) <<< l).ble (n ^ d) && (n ^ d).ble (1 <<< u)) = true) :
    l ⋆ₗ L b 2 ≤ d ⋆ₗ K b n 1 ∧
    d ⋆ₗ K b n 1 ≤ u ⋆ₗ L b 2 := by
  rw [← K2, ← Kpow, ← Kpow, ← Kpow]
  simp only [Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  have hn : 0 < n := Nat.le_of_ble_eq_true p
  exact ⟨L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hl)),
    L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hu))⟩

end Scale

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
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

theorem notLt (a b : ℝ) (h : a < b → False) : b ≤ a := le_of_not_gt h

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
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
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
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
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

section
variable (P : Prop) (a b : ℝ)

theorem revLt (f : P → a < b) (x : b ≤ a) (p : P) : False := (f p).not_ge x
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Cuts
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cut generation for `scl`

Consider the linear relaxation, which has logarithm variables as well
as the original ones, with some interactions (e.g., for an input
inequality we might have the corresponding log inequality; also, products
lead to linear relations among logs).

Imagine that our problem is unsatisfiable *because* of some dominance
situation: a quantity wins by order of magnitude (as seen looking at logs),
but it's required to be no more than some combination of losers. If the LP
has a feasible assignment, look for cuts to move it towards recognizing
such a conflict.

Basic rule, for positive p:
`0 < x → p*x ≤ y → L x + L p ≤ L y`
and variants for strict inequalities and signs. Choices of p (the "grid"):
powers of two, and coefficients from the diagram (helps with precision,
especially near equality).

Where the cuts come from:

* Take a known linear constraint. Consider each losing-side vs winning-side
  comparison that it suggests (using the model to handle signs), say
  `a x ≤ ∑ bᵢ yᵢ` with all positive. Allocate the budget a among
  the payers: try to choose pᵢ on the grid with
  `∑ bᵢ pᵢ ≤ a` such that
  `L yᵢ < L x + L pᵢ` in the model for all i.
  In a genuine solution that would give a contradiction by strict
  monotonicity of log (`yᵢ < pᵢ x`). In the model, at least one
  pair must violate a log comparison rule. Add candidate cuts for such
  comparisons.
* We don't do this exactly as described. E.g., allowing non-strict
  comparison, missing logs, setting some budget aside in case of sign
  changes. We try a uniform allocation first and favor cuts for clear-cut
  dominance situations.
* Cancellation is important. E.g., maybe one doesn't see the dominance
  situation until some other, even larger, terms cancel out. Consider
  not just raw constraints: work in sparse normal form modulo equalities
  (`Span`); also do some sparse Fourier–Motzkin.
* Earlier (`eager`) we also try deriving some log inequalities without
  waiting for a conflict: synchronize intervals (comparing to the unit);
  and look for simple situations involving sums where one can lift a
  comparison losing (say) a factor of two. Useful because in a nested
  situation, such liftings themselves lead to interesting linear constraints
  and we might want to take logs yet again.
* Other ideas include global search for severe discrepancies, and cuts from
  linear algebra on families of products (`Project`).

All heuristic, no expectation of completeness.
-/


/-!
# Perspective cuts

Suppose diagram terms include x and d*x, for a family of x's and
a common d > 0. These two lists should be on the same ray, so any
linear comparison between the x's should hold also between the d*x's
and conversely.

We generate candidates from known linear constraints. To increase
coverage, use linear algebra to test if their normalized forms (mod
known equalities) live in the relevant span.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLt (p : 0 < d) (h : x < y) : a < b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

lemma bScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ ∧
    0 < Fintype.card e.B ∧ Fintype.card e.B ≤ e.s :=
  ⟨e.large_s841, e.valid.k_ge, e.ellScale_s841.2.2, e.valid.b_pos, e.valid.b_le⟩

omit [Big e] in
lemma mem_card :
    Fintype.card e.Memory = 2 * Fintype.card e.B := by
  rw [Fintype.card_sum, two_mul]

omit [Big e] in
lemma joint_card :
    Fintype.card e.JointIdx = 3 * Fintype.card e.B := by
  rw [Fintype.card_sum, mem_card]; omega

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma quota_pos : 0 < e.quota := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))).1 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) h))))))) ((by decide +kernel))))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_8828_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_8828_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_6 e ec_h0).2

private theorem ec99905_8828_1_30 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_6 e ec_h0).1

private theorem ec99905_8828_1_32 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_29 e ec_h0).2

private theorem ec99905_8828_1_33 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_29 e ec_h0).1

private theorem ec99905_8828_1_40 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_32 e ec_h0).2

private theorem ec99905_8828_1_41 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_32 e ec_h0).1

private theorem ec99905_8828_1_55 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_8828_1_111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_8828_1_72 e)

private theorem ec99905_8828_1_114 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_8828_1_105 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_8828_1_105 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_8828_1_105

private theorem ec99905_8828_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_8828_1_50 (ec99905_8828_1_54 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec99905_8828_1_50) (@Nat.cast Real Real.instNatCast (ec99905_8828_1_54 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_8828_1_50 (ec99905_8828_1_54 e)

private theorem ec99905_8828_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_8828_1_54 e)) (@Nat.cast Real Real.instNatCast (ec99905_8828_1_1 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_8828_1_54 e) (ec99905_8828_1_1 e) (ec99905_8828_1_40 e ec_h0).2

private theorem ec99905_8828_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_111 e ec99905_8828_1_50 ((by decide +kernel))

private theorem ec99905_8828_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (ec99905_8828_1_13 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_8828_1_41 e ec_h0)

private theorem ec99905_8828_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_8828_1_61 (ec99905_8828_1_13 e) (ec99905_8828_1_41 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_8828_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_66 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_66 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_66 e) → @LE.le Real Real.instLE (ec99905_8828_1_66 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_8828_1_66 e) ec99905_8828_1_48 ((by decide +kernel))).2

private theorem ec99905_8828_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_190 e).2

private theorem ec99905_8828_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_66 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_197 e).2.1

private theorem ec99905_8828_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_198 e).2.1

private theorem ec99905_8828_1_228 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8828_1_222)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_8828_1_222)) ec99905_8828_1_222) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_8828_1_222

private theorem ec99905_8828_1_233 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8828_1_222) :=
  ec99905_8828_1_228.1

private theorem ec99905_8828_1_236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_190 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_8828_1_9 e)).1

private theorem ec99905_8828_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_13 e) (ec99905_8828_1_194 e ec_h0)

private theorem ec99905_8828_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_255 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_8828_1_255 e)

private theorem ec99905_8828_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8828_1_252 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8828_1_252 e))) (ec99905_8828_1_252 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_8828_1_252 e)

private theorem ec99905_8828_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8828_1_252 e))) (ec99905_8828_1_252 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_271 e).2

private theorem ec99905_8828_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8828_1_252 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_271 e).1

private theorem ec99905_8828_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)

private theorem ec99905_8828_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LT.lt Real Real.instLT (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)

private theorem ec99905_8828_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_303 e).2.2.2.2

private theorem ec99905_8828_1_326 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_8828_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec99905_8828_1_61)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_8828_1_216 ec99905_8828_1_61 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec99905_8828_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_8828_1_325 e) ec99905_8828_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_325 e) ec99905_8828_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_8828_1_325 e) ec99905_8828_1_96

private theorem ec99905_8828_1_385 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356

private theorem ec99905_8828_1_386 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 ec99905_8828_1_57 ec99905_8828_1_356 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356

private theorem ec99905_8828_1_388 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356

private theorem ec99905_8828_1_395 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8828_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8828_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_8828_1_387

private theorem ec99905_8828_1_396 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8828_1_387 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8828_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_8828_1_387

private theorem ec99905_8828_1_443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8828_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) (ec99905_8828_1_66 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_8828_1_235 e) (ec99905_8828_1_66 e) Bool.false (nat_lit 5) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_8828_1_104 (ec99905_8828_1_66 e) Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 5)))

private theorem ec99905_8828_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_267 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_8828_1_267 e) (ec99905_8828_1_72 e) (ec99905_8828_1_33 e ec_h0) (ec99905_8828_1_273 e)

private theorem ec99905_8828_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_72 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_267 e) (ec99905_8828_1_72 e) (ec99905_8828_1_273 e) (ec99905_8828_1_33 e ec_h0)

private theorem ec99905_8828_1_522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8828_1_250 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) (ec99905_8828_1_99 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_8828_1_250 e) (ec99905_8828_1_99 e) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_8828_1_100 (ec99905_8828_1_99 e) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_8828_1_50))

private theorem ec99905_8828_1_540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) ec99905_8828_1_75 (ec99905_8828_1_476 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

private theorem ec99905_8828_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_75 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

private theorem ec99905_8828_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_75 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

private theorem ec99905_8828_1_553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

private theorem ec99905_8828_1_554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8828_1_552 e)

private theorem ec99905_8828_1_606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_198 e).1 (ec99905_8828_1_512 e ec_h0)

private theorem ec99905_8828_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8828_1_331 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec99905_8828_1_229 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_8828_1_331 e) (ec99905_8828_1_229 e) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_8828_1_229 e) ec99905_8828_1_61 Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec99905_8828_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)

private theorem ec99905_8828_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) ec99905_8828_1_124 (ec99905_8828_1_641 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

private theorem ec99905_8828_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

private theorem ec99905_8828_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

private theorem ec99905_8828_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

private theorem ec99905_8828_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_303 e).1 (ec99905_8828_1_606 e ec_h0) (ec99905_8828_1_194 e ec_h0)

private theorem ec99905_8828_1_755 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 ec99905_8828_1_27 ec99905_8828_1_138 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138 ec99905_8828_1_386

private theorem ec99905_8828_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_8828_1_695 e) (ec99905_8828_1_331 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_695 e) (ec99905_8828_1_331 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_8828_1_695 e) (ec99905_8828_1_331 e)

private theorem ec99905_8828_1_838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_315 e).2.2.2.2.2.2.1 (ec99905_8828_1_750 e ec_h0)

private theorem ec99905_8828_1_857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8828_1_502 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec99905_8828_1_402 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_8828_1_402 e) ec99905_8828_1_61 Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec99905_8828_1_891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) ec99905_8828_1_56 (ec99905_8828_1_370 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_553 e ec99905_8828_1_56 (ec99905_8828_1_93 e) (ec99905_8828_1_370 e) (ec99905_8828_1_540 e)

private theorem ec99905_8828_1_917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_187 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)

private theorem ec99905_8828_1_918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_187 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)

private theorem ec99905_8828_1_919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)

private theorem ec99905_8828_1_920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_187 (ec99905_8828_1_901 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)

private theorem ec99905_8828_1_921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8828_1_916 e)

private theorem ec99905_8828_1_922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8828_1_916 e)

private theorem ec99905_8828_1_923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8828_1_916 e)

private theorem ec99905_8828_1_924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8828_1_916 e)

private theorem ec99905_8828_1_925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_916 e)

private theorem ec99905_8828_1_927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8828_1_916 e)

private theorem ec99905_8828_1_972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) ec99905_8828_1_85 ec99905_8828_1_446 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_680 e ec99905_8828_1_85 (ec99905_8828_1_286 e) ec99905_8828_1_446 (ec99905_8828_1_679 e)

private theorem ec99905_8828_1_978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) ec99905_8828_1_22 ec99905_8828_1_151 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_553 e ec99905_8828_1_22 (ec99905_8828_1_286 e) ec99905_8828_1_151 (ec99905_8828_1_891 e)

private theorem ec99905_8828_1_1017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) ec99905_8828_1_52 ec99905_8828_1_270 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_680 e ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270 (ec99905_8828_1_972 e)

private theorem ec99905_8828_1_1043 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) ec99905_8828_1_28 ec99905_8828_1_155 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_680 e ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155 (ec99905_8828_1_1017 e)

private theorem ec99905_8828_1_1048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_168 (ec99905_8828_1_831 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_919 e ec99905_8828_1_168 (ec99905_8828_1_290 e) (ec99905_8828_1_831 e) (ec99905_8828_1_920 e)

private theorem ec99905_8828_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)) ec99905_8828_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_124 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_682 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_8828_1_1043 e)

private theorem ec99905_8828_1_1087 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_152 (ec99905_8828_1_791 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_919 e ec99905_8828_1_152 (ec99905_8828_1_47 e) (ec99905_8828_1_791 e) (ec99905_8828_1_1048 e)

private theorem ec99905_8828_1_1100 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)

private theorem ec99905_8828_1_1101 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)

private theorem ec99905_8828_1_1102 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_371 (ec99905_8828_1_1096 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)

private theorem ec99905_8828_1_1103 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)

private theorem ec99905_8828_1_1105 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1106 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1108 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1110 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1113 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1116 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) ec99905_8828_1_61 ec99905_8828_1_394 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_61) (Nat.mul n ec99905_8828_1_394) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1108 e ec99905_8828_1_61 ec99905_8828_1_394

private theorem ec99905_8828_1_1121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)

private theorem ec99905_8828_1_1123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)

private theorem ec99905_8828_1_1124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_390 (ec99905_8828_1_1118 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)

private theorem ec99905_8828_1_1125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)

private theorem ec99905_8828_1_1126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1130 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1133 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1135 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_337 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1127 e (ec99905_8828_1_337 e)

private theorem ec99905_8828_1_1140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) ec99905_8828_1_61 ec99905_8828_1_421 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_61) (Nat.mul n ec99905_8828_1_421) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1126 e ec99905_8828_1_61 ec99905_8828_1_421

private theorem ec99905_8828_1_1141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_119 (ec99905_8828_1_694 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_919 e ec99905_8828_1_119 (ec99905_8828_1_280 e) (ec99905_8828_1_694 e) (ec99905_8828_1_1087 e)

private theorem ec99905_8828_1_1189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_74 (ec99905_8828_1_462 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_919 e ec99905_8828_1_74 (ec99905_8828_1_346 e) (ec99905_8828_1_462 e) (ec99905_8828_1_1141 e)

private theorem ec99905_8828_1_1194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_45 (ec99905_8828_1_374 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_919 e ec99905_8828_1_45 ec99905_8828_1_61 (ec99905_8828_1_374 e) (ec99905_8828_1_1189 e)

private theorem ec99905_8828_1_1197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_18 (ec99905_8828_1_166 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_919 e ec99905_8828_1_18 (ec99905_8828_1_252 e) (ec99905_8828_1_166 e) (ec99905_8828_1_1194 e)

private theorem ec99905_8828_1_1200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_365 (ec99905_8828_1_1092 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_365 (ec99905_8828_1_331 e) (ec99905_8828_1_1092 e) (ec99905_8828_1_1102 e)

private theorem ec99905_8828_1_1201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_384 (ec99905_8828_1_1098 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_384 (ec99905_8828_1_331 e) (ec99905_8828_1_1098 e) (ec99905_8828_1_1124 e)

private theorem ec99905_8828_1_1204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_357 (ec99905_8828_1_1079 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_357 (ec99905_8828_1_695 e) (ec99905_8828_1_1079 e) (ec99905_8828_1_1200 e)

private theorem ec99905_8828_1_1205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_373 (ec99905_8828_1_1089 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_373 (ec99905_8828_1_695 e) (ec99905_8828_1_1089 e) (ec99905_8828_1_1201 e)

private theorem ec99905_8828_1_1208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_345 (ec99905_8828_1_1065 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_345 (ec99905_8828_1_804 e) (ec99905_8828_1_1065 e) (ec99905_8828_1_1204 e)

private theorem ec99905_8828_1_1209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_804 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_345 (ec99905_8828_1_804 e) (ec99905_8828_1_1065 e) (ec99905_8828_1_1204 e)

private theorem ec99905_8828_1_1212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_364 (ec99905_8828_1_1085 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_364 (ec99905_8828_1_47 e) (ec99905_8828_1_1085 e) (ec99905_8828_1_1205 e)

private theorem ec99905_8828_1_1213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_334 (ec99905_8828_1_1053 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_334 (ec99905_8828_1_252 e) (ec99905_8828_1_1053 e) (ec99905_8828_1_1208 e)

private theorem ec99905_8828_1_1215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_695 e) (ec99905_8828_1_331 e)) (Nat.add ec99905_8828_1_617 ec99905_8828_1_619) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1105 e (ec99905_8828_1_695 e) (ec99905_8828_1_331 e) ec99905_8828_1_617 ec99905_8828_1_619 (ec99905_8828_1_1100 e ec99905_8828_1_357 (ec99905_8828_1_695 e) (ec99905_8828_1_1079 e) (ec99905_8828_1_1200 e)) (ec99905_8828_1_1100 e ec99905_8828_1_365 (ec99905_8828_1_331 e) (ec99905_8828_1_1092 e) (ec99905_8828_1_1102 e))

private theorem ec99905_8828_1_1218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_804 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_358 (ec99905_8828_1_804 e) (ec99905_8828_1_1069 e) (ec99905_8828_1_1212 e)

private theorem ec99905_8828_1_1219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_358 (ec99905_8828_1_1069 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_358 (ec99905_8828_1_804 e) (ec99905_8828_1_1069 e) (ec99905_8828_1_1212 e)

private theorem ec99905_8828_1_1220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_804 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_358 (ec99905_8828_1_804 e) (ec99905_8828_1_1069 e) (ec99905_8828_1_1212 e)

private theorem ec99905_8828_1_1224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_290 e) ec99905_8828_1_587 → @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_591 ec99905_8828_1_587) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1107 e (ec99905_8828_1_252 e) (ec99905_8828_1_290 e) ec99905_8828_1_591 ec99905_8828_1_587 (ec99905_8828_1_1103 e ec99905_8828_1_334 (ec99905_8828_1_252 e) (ec99905_8828_1_1053 e) (ec99905_8828_1_1208 e))

private theorem ec99905_8828_1_1225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8828_1_328 (ec99905_8828_1_286 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (Nat.add ec99905_8828_1_450 ec99905_8828_1_436) ec99905_8828_1_328 (ec99905_8828_1_286 e) (Nat.add ec99905_8828_1_170 ec99905_8828_1_200) (ec99905_8828_1_136 ec99905_8828_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8828_1_678 e) ec99905_8828_1_110 ec99905_8828_1_256 ec99905_8828_1_170 ec99905_8828_1_200 (ec99905_8828_1_682 e ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155 (ec99905_8828_1_1017 e)) (ec99905_8828_1_688 e ec99905_8828_1_238 ec99905_8828_1_186 (nat_lit 64) (ec99905_8828_1_682 e ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270 (ec99905_8828_1_972 e)))) (ec99905_8828_1_685 e ec99905_8828_1_85 (ec99905_8828_1_286 e) ec99905_8828_1_446 (ec99905_8828_1_679 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_8828_1_691 e ec99905_8828_1_450 ec99905_8828_1_436 Bool.true Bool.true (ec99905_8828_1_691 e ec99905_8828_1_213 ec99905_8828_1_343 Bool.false Bool.true (ec99905_8828_1_692 e ec99905_8828_1_184 Bool.false (nat_lit 9) (ec99905_8828_1_689 e ec99905_8828_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_171 (nat_lit 0) (ec99905_8828_1_685 e ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155 (ec99905_8828_1_1017 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_8828_1_678 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_8828_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_8828_1_692 e ec99905_8828_1_323 Bool.true (nat_lit 63) (ec99905_8828_1_690 e ec99905_8828_1_253 ec99905_8828_1_90 ec99905_8828_1_205 ec99905_8828_1_177 (ec99905_8828_1_687 e ec99905_8828_1_238 ec99905_8828_1_182 (nat_lit 10) (ec99905_8828_1_685 e ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270 (ec99905_8828_1_972 e))) (ec99905_8828_1_688 e ec99905_8828_1_61 ec99905_8828_1_142 (nat_lit 7) (ec99905_8828_1_1055 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 (Nat.add ec99905_8828_1_148 ec99905_8828_1_120) ec99905_8828_1_253 ec99905_8828_1_90 (Nat.mul (nat_lit 10) ec99905_8828_1_117) (Nat.mul (nat_lit 7) ec99905_8828_1_88) (ec99905_8828_1_396 ec99905_8828_1_238 ec99905_8828_1_117 (nat_lit 10) (ec99905_8828_1_388 ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138 ec99905_8828_1_386)) (ec99905_8828_1_395 ec99905_8828_1_61 ec99905_8828_1_88 (nat_lit 7) (ec99905_8828_1_385 (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8828_1_755)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_8828_1_387 ec99905_8828_1_259 ec99905_8828_1_103 ec99905_8828_1_148 ec99905_8828_1_120 (ec99905_8828_1_395 ec99905_8828_1_238 ec99905_8828_1_121 (nat_lit 100) (ec99905_8828_1_385 ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138 ec99905_8828_1_386)) (ec99905_8828_1_396 ec99905_8828_1_61 ec99905_8828_1_87 (nat_lit 70) (ec99905_8828_1_388 (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8828_1_755)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec99905_8828_1_691 e ec99905_8828_1_342 ec99905_8828_1_193 Bool.false Bool.true (ec99905_8828_1_692 e ec99905_8828_1_317 Bool.false (nat_lit 9) (ec99905_8828_1_689 e ec99905_8828_1_107 (ec99905_8828_1_286 e) ec99905_8828_1_169 ec99905_8828_1_203 (ec99905_8828_1_687 e ec99905_8828_1_61 ec99905_8828_1_157 (nat_lit 100000) (ec99905_8828_1_685 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_8828_1_1043 e))) (ec99905_8828_1_682 e ec99905_8828_1_85 (ec99905_8828_1_286 e) ec99905_8828_1_446 (ec99905_8828_1_679 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (Nat.add ec99905_8828_1_301 ec99905_8828_1_299) ec99905_8828_1_107 (ec99905_8828_1_286 e) (Nat.mul (nat_lit 100000) ec99905_8828_1_116) (ec99905_8828_1_97 ec99905_8828_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8828_1_552 e) ec99905_8828_1_61 ec99905_8828_1_116 (nat_lit 100000) (ec99905_8828_1_547 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_8828_1_978 e))) (ec99905_8828_1_549 e ec99905_8828_1_22 (ec99905_8828_1_286 e) ec99905_8828_1_151 (ec99905_8828_1_891 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_552 e) ec99905_8828_1_301 ec99905_8828_1_299 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8828_1_552 e) ec99905_8828_1_287 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8828_1_552 e) ec99905_8828_1_105 (ec99905_8828_1_93 e) ec99905_8828_1_146 ec99905_8828_1_167 (ec99905_8828_1_554 e ec99905_8828_1_61 ec99905_8828_1_113 (nat_lit 100) (ec99905_8828_1_549 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_8828_1_978 e))) (ec99905_8828_1_547 e ec99905_8828_1_56 (ec99905_8828_1_93 e) (ec99905_8828_1_370 e) (ec99905_8828_1_540 e)) (ec99905_8828_1_114 ec99905_8828_1_245 (ec99905_8828_1_93 e) (ec99905_8828_1_114 ec99905_8828_1_222 ec99905_8828_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_8828_1_222 ec99905_8828_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_8828_1_222 ec99905_8828_1_61 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_8828_1_245 ec99905_8828_1_222 ec99905_8828_1_228.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_8828_1_232 (ec99905_8828_1_66 e) (ec99905_8828_1_30 e ec_h0) ec99905_8828_1_233)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8828_1_552 e) (ec99905_8828_1_134 e) (ec99905_8828_1_286 e) ec99905_8828_1_183 ec99905_8828_1_150 (ec99905_8828_1_554 e (ec99905_8828_1_93 e) ec99905_8828_1_173 (nat_lit 1000) (ec99905_8828_1_549 e ec99905_8828_1_56 (ec99905_8828_1_93 e) (ec99905_8828_1_370 e) (ec99905_8828_1_540 e))) (ec99905_8828_1_547 e ec99905_8828_1_22 (ec99905_8828_1_286 e) ec99905_8828_1_151 (ec99905_8828_1_891 e)) (ec99905_8828_1_209 e)))))) (ec99905_8828_1_692 e ec99905_8828_1_172 Bool.true (nat_lit 999551) (ec99905_8828_1_690 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8828_1_678 e)) (ec99905_8828_1_1055 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_8828_1_1227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_320) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_320 (ec99905_8828_1_290 e) (ec99905_8828_1_1047 e) (ec99905_8828_1_1213 e)

private theorem ec99905_8828_1_1228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_320 (ec99905_8828_1_1047 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_320 (ec99905_8828_1_290 e) (ec99905_8828_1_1047 e) (ec99905_8828_1_1213 e)

private theorem ec99905_8828_1_1229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_320) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_320 (ec99905_8828_1_290 e) (ec99905_8828_1_1047 e) (ec99905_8828_1_1213 e)

private theorem ec99905_8828_1_1231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8828_1_252 e) ec99905_8828_1_101 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8828_1_252 e) ec99905_8828_1_101) (ec99905_8828_1_286 e) ec99905_8828_1_328 (ec99905_8828_1_55 (nat_lit 64) (ec99905_8828_1_252 e) ec99905_8828_1_61 ((ec99905_8828_1_197 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_232 (ec99905_8828_1_66 e) ec99905_8828_1_233 (ec99905_8828_1_30 e ec_h0)))) (ec99905_8828_1_1225 e ec_h0)

private theorem ec99905_8828_1_1232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_8828_1_252 e) ec99905_8828_1_101 (ec99905_8828_1_1231 e ec_h0)

private theorem ec99905_8828_1_1233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_695 e) (ec99905_8828_1_331 e)) (Nat.add ec99905_8828_1_644 ec99905_8828_1_655) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1127 e (ec99905_8828_1_695 e) (ec99905_8828_1_331 e) ec99905_8828_1_644 ec99905_8828_1_655 (ec99905_8828_1_1121 e ec99905_8828_1_373 (ec99905_8828_1_695 e) (ec99905_8828_1_1089 e) (ec99905_8828_1_1201 e)) (ec99905_8828_1_1121 e ec99905_8828_1_384 (ec99905_8828_1_331 e) (ec99905_8828_1_1098 e) (ec99905_8828_1_1124 e))

private theorem ec99905_8828_1_1235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_785 e) ec99905_8828_1_876 → @Eq Real (ec99905_8828_1_804 e) (ec99905_8828_1_785 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_629 ec99905_8828_1_876) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_804 e) (ec99905_8828_1_785 e) ec99905_8828_1_629 ec99905_8828_1_876 (ec99905_8828_1_1218 e)

private theorem ec99905_8828_1_1236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_109 e) ec99905_8828_1_379 → @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_583 ec99905_8828_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1113 e (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) ec99905_8828_1_583 ec99905_8828_1_379 (ec99905_8828_1_1227 e)

private theorem ec99905_8828_1_1237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_348 (ec99905_8828_1_1064 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_348 (ec99905_8828_1_252 e) (ec99905_8828_1_1064 e) (ec99905_8828_1_1219 e)

private theorem ec99905_8828_1_1238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_252 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_348) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_348 (ec99905_8828_1_252 e) (ec99905_8828_1_1064 e) (ec99905_8828_1_1219 e)

private theorem ec99905_8828_1_1239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_252 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_348) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_348 (ec99905_8828_1_252 e) (ec99905_8828_1_1064 e) (ec99905_8828_1_1219 e)

private theorem ec99905_8828_1_1244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_310) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_310 (ec99905_8828_1_235 e) (ec99905_8828_1_1041 e) (ec99905_8828_1_1228 e)

private theorem ec99905_8828_1_1245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_310 (ec99905_8828_1_1041 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_310 (ec99905_8828_1_235 e) (ec99905_8828_1_1041 e) (ec99905_8828_1_1228 e)

private theorem ec99905_8828_1_1246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_310) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_310 (ec99905_8828_1_235 e) (ec99905_8828_1_1041 e) (ec99905_8828_1_1228 e)

private theorem ec99905_8828_1_1250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_290 e) ec99905_8828_1_615 → @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_620 ec99905_8828_1_615) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1129 e (ec99905_8828_1_252 e) (ec99905_8828_1_290 e) ec99905_8828_1_620 ec99905_8828_1_615 (ec99905_8828_1_1239 e)

private theorem ec99905_8828_1_1251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_91 e) ec99905_8828_1_459 → @Eq Real (ec99905_8828_1_235 e) (ec99905_8828_1_91 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_581 ec99905_8828_1_459) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_235 e) (ec99905_8828_1_91 e) ec99905_8828_1_581 ec99905_8828_1_459 (ec99905_8828_1_1244 e)

private theorem ec99905_8828_1_1254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_333) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_333 (ec99905_8828_1_290 e) (ec99905_8828_1_1052 e) (ec99905_8828_1_1237 e)

private theorem ec99905_8828_1_1255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_333 (ec99905_8828_1_1052 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_333 (ec99905_8828_1_290 e) (ec99905_8828_1_1052 e) (ec99905_8828_1_1237 e)

private theorem ec99905_8828_1_1256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_333) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_333 (ec99905_8828_1_290 e) (ec99905_8828_1_1052 e) (ec99905_8828_1_1237 e)

private theorem ec99905_8828_1_1257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_292 (ec99905_8828_1_1029 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_292 (ec99905_8828_1_325 e) (ec99905_8828_1_1029 e) (ec99905_8828_1_1245 e)

private theorem ec99905_8828_1_1258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_325 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_292) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_292 (ec99905_8828_1_325 e) (ec99905_8828_1_1029 e) (ec99905_8828_1_1245 e)

private theorem ec99905_8828_1_1259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_325 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_292) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_292 (ec99905_8828_1_325 e) (ec99905_8828_1_1029 e) (ec99905_8828_1_1245 e)

private theorem ec99905_8828_1_1267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) ec99905_8828_1_216 ec99905_8828_1_410 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_325 e) ec99905_8828_1_216) (Nat.add ec99905_8828_1_572 ec99905_8828_1_410) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1105 e (ec99905_8828_1_325 e) ec99905_8828_1_216 ec99905_8828_1_572 ec99905_8828_1_410 (ec99905_8828_1_1259 e)

private theorem ec99905_8828_1_1268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add ec99905_8828_1_248 ec99905_8828_1_224) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_921 e ec99905_8828_1_101 (ec99905_8828_1_252 e) ec99905_8828_1_248 ec99905_8828_1_224 (ec99905_8828_1_924 e ec99905_8828_1_61 ec99905_8828_1_242 (nat_lit 18446744073709551616) (ec99905_8828_1_917 e ec99905_8828_1_45 ec99905_8828_1_61 (ec99905_8828_1_374 e) (ec99905_8828_1_1189 e))) (ec99905_8828_1_918 e ec99905_8828_1_18 (ec99905_8828_1_252 e) (ec99905_8828_1_166 e) (ec99905_8828_1_1194 e)) (ec99905_8828_1_1232 e ec_h0)

private theorem ec99905_8828_1_1269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_109 e) ec99905_8828_1_408 → @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_614 ec99905_8828_1_408) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1133 e (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) ec99905_8828_1_614 ec99905_8828_1_408 (ec99905_8828_1_1256 e)

private theorem ec99905_8828_1_1270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_274 e) ec99905_8828_1_779 → @Eq Real (ec99905_8828_1_325 e) (ec99905_8828_1_274 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_569 ec99905_8828_1_779) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_325 e) (ec99905_8828_1_274 e) ec99905_8828_1_569 ec99905_8828_1_779 (ec99905_8828_1_1258 e)

private theorem ec99905_8828_1_1271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.mul (Nat.succ (nat_lit 2)) ec99905_8828_1_381) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_923 e ec99905_8828_1_381 Bool.true (nat_lit 2) (ec99905_8828_1_1268 e ec_h0)

private theorem ec99905_8828_1_1272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_276 (ec99905_8828_1_1019 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_276 (ec99905_8828_1_250 e) (ec99905_8828_1_1019 e) (ec99905_8828_1_1257 e)

private theorem ec99905_8828_1_1273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_250 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_276) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_276 (ec99905_8828_1_250 e) (ec99905_8828_1_1019 e) (ec99905_8828_1_1257 e)

private theorem ec99905_8828_1_1274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_250 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_276) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_276 (ec99905_8828_1_250 e) (ec99905_8828_1_1019 e) (ec99905_8828_1_1257 e)

private theorem ec99905_8828_1_1275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_321) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_321 (ec99905_8828_1_235 e) (ec99905_8828_1_1046 e) (ec99905_8828_1_1255 e)

private theorem ec99905_8828_1_1276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_321 (ec99905_8828_1_1046 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_321 (ec99905_8828_1_235 e) (ec99905_8828_1_1046 e) (ec99905_8828_1_1255 e)

private theorem ec99905_8828_1_1277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_321) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_321 (ec99905_8828_1_235 e) (ec99905_8828_1_1046 e) (ec99905_8828_1_1255 e)

private theorem ec99905_8828_1_1282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_132 e) ec99905_8828_1_544 → @Eq Real (ec99905_8828_1_250 e) (ec99905_8828_1_132 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_564 ec99905_8828_1_544) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_250 e) (ec99905_8828_1_132 e) ec99905_8828_1_564 ec99905_8828_1_544 (ec99905_8828_1_1273 e)

private theorem ec99905_8828_1_1283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_402 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_254 (ec99905_8828_1_402 e) (ec99905_8828_1_1002 e) (ec99905_8828_1_1272 e)

private theorem ec99905_8828_1_1284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_254 (ec99905_8828_1_1002 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_254 (ec99905_8828_1_402 e) (ec99905_8828_1_1002 e) (ec99905_8828_1_1272 e)

private theorem ec99905_8828_1_1285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_402 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_254 (ec99905_8828_1_402 e) (ec99905_8828_1_1002 e) (ec99905_8828_1_1272 e)

private theorem ec99905_8828_1_1286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_91 e) ec99905_8828_1_505 → @Eq Real (ec99905_8828_1_235 e) (ec99905_8828_1_91 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_600 ec99905_8828_1_505) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_235 e) (ec99905_8828_1_91 e) ec99905_8828_1_600 ec99905_8828_1_505 (ec99905_8828_1_1275 e)

private theorem ec99905_8828_1_1290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_305 (ec99905_8828_1_1038 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_305 (ec99905_8828_1_325 e) (ec99905_8828_1_1038 e) (ec99905_8828_1_1276 e)

private theorem ec99905_8828_1_1291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_325 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_305) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_305 (ec99905_8828_1_325 e) (ec99905_8828_1_1038 e) (ec99905_8828_1_1276 e)

private theorem ec99905_8828_1_1292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_325 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_305) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_305 (ec99905_8828_1_325 e) (ec99905_8828_1_1038 e) (ec99905_8828_1_1276 e)

private theorem ec99905_8828_1_1294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_430 e) ec99905_8828_1_734 → @Eq Real (ec99905_8828_1_402 e) (ec99905_8828_1_430 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_541 ec99905_8828_1_734) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_402 e) (ec99905_8828_1_430 e) ec99905_8828_1_541 ec99905_8828_1_734 (ec99905_8828_1_1285 e)

private theorem ec99905_8828_1_1295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_99 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_234) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_234 (ec99905_8828_1_99 e) (ec99905_8828_1_992 e) (ec99905_8828_1_1284 e)

private theorem ec99905_8828_1_1296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_99 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_234) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_234 (ec99905_8828_1_99 e) (ec99905_8828_1_992 e) (ec99905_8828_1_1284 e)

private theorem ec99905_8828_1_1297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_234 (ec99905_8828_1_992 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_234 (ec99905_8828_1_99 e) (ec99905_8828_1_992 e) (ec99905_8828_1_1284 e)

private theorem ec99905_8828_1_1301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_804 e) (ec99905_8828_1_785 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_599 ec99905_8828_1_846) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_804 e) (ec99905_8828_1_785 e) ec99905_8828_1_599 ec99905_8828_1_846 (ec99905_8828_1_1103 e ec99905_8828_1_345 (ec99905_8828_1_804 e) (ec99905_8828_1_1065 e) (ec99905_8828_1_1204 e)) (ec99905_8828_1_1215 e)

private theorem ec99905_8828_1_1302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_599 ec99905_8828_1_846) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1301 e (ec99905_8828_1_788 e)

private theorem ec99905_8828_1_1303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) ec99905_8828_1_216 ec99905_8828_1_448 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_325 e) ec99905_8828_1_216) (Nat.add ec99905_8828_1_592 ec99905_8828_1_448) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1127 e (ec99905_8828_1_325 e) ec99905_8828_1_216 ec99905_8828_1_592 ec99905_8828_1_448 (ec99905_8828_1_1291 e)

private theorem ec99905_8828_1_1305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_274 e) ec99905_8828_1_813 → @Eq Real (ec99905_8828_1_325 e) (ec99905_8828_1_274 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_596 ec99905_8828_1_813) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_325 e) (ec99905_8828_1_274 e) ec99905_8828_1_596 ec99905_8828_1_813 (ec99905_8828_1_1292 e)

private theorem ec99905_8828_1_1306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_295 (ec99905_8828_1_1027 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_295 (ec99905_8828_1_250 e) (ec99905_8828_1_1027 e) (ec99905_8828_1_1290 e)

private theorem ec99905_8828_1_1307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_250 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_295) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_295 (ec99905_8828_1_250 e) (ec99905_8828_1_1027 e) (ec99905_8828_1_1290 e)

private theorem ec99905_8828_1_1308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_250 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_295) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_295 (ec99905_8828_1_250 e) (ec99905_8828_1_1027 e) (ec99905_8828_1_1290 e)

private theorem ec99905_8828_1_1309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_99 e)) (Nat.mul (nat_lit 3) ec99905_8828_1_532) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1108 e (ec99905_8828_1_99 e) ec99905_8828_1_532 (nat_lit 3) (ec99905_8828_1_1296 e)

private theorem ec99905_8828_1_1313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_66 e) ec99905_8828_1_439 → @LE.le Real Real.instLE (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_537 ec99905_8828_1_439) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1113 e (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) ec99905_8828_1_537 ec99905_8828_1_439 (ec99905_8828_1_1295 e)

private theorem ec99905_8828_1_1314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_280 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_225) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_225 (ec99905_8828_1_280 e) (ec99905_8828_1_973 e) (ec99905_8828_1_1297 e)

private theorem ec99905_8828_1_1315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_225) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_225 (ec99905_8828_1_280 e) (ec99905_8828_1_973 e) (ec99905_8828_1_1297 e)

private theorem ec99905_8828_1_1316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_225 (ec99905_8828_1_973 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_225 (ec99905_8828_1_280 e) (ec99905_8828_1_973 e) (ec99905_8828_1_1297 e)

private theorem ec99905_8828_1_1317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_949) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_949 Bool.false (nat_lit 3) (ec99905_8828_1_1302 e)

private theorem ec99905_8828_1_1318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add ec99905_8828_1_605 ec99905_8828_1_400) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_925 e ec99905_8828_1_605 ec99905_8828_1_400 Bool.false Bool.true (ec99905_8828_1_927 e (ec99905_8828_1_316 e) (ec99905_8828_1_346 e) ec99905_8828_1_457 ec99905_8828_1_260 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_8828_1_916 e) (ec99905_8828_1_280 e) (ec99905_8828_1_47 e) ec99905_8828_1_278 ec99905_8828_1_293 (ec99905_8828_1_917 e ec99905_8828_1_119 (ec99905_8828_1_280 e) (ec99905_8828_1_694 e) (ec99905_8828_1_1087 e)) (ec99905_8828_1_917 e ec99905_8828_1_152 (ec99905_8828_1_47 e) (ec99905_8828_1_791 e) (ec99905_8828_1_1048 e))) (ec99905_8828_1_918 e ec99905_8828_1_74 (ec99905_8828_1_346 e) (ec99905_8828_1_462 e) (ec99905_8828_1_1141 e)) (ec99905_8828_1_838 e ec_h0)) (ec99905_8828_1_1271 e ec_h0)

private theorem ec99905_8828_1_1320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_132 e) ec99905_8828_1_574 → @Eq Real (ec99905_8828_1_250 e) (ec99905_8828_1_132 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_588 ec99905_8828_1_574) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_250 e) (ec99905_8828_1_132 e) ec99905_8828_1_588 ec99905_8828_1_574 (ec99905_8828_1_1308 e)

private theorem ec99905_8828_1_1321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_402 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_284) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_284 (ec99905_8828_1_402 e) (ec99905_8828_1_1014 e) (ec99905_8828_1_1306 e)

private theorem ec99905_8828_1_1322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_402 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_284) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_284 (ec99905_8828_1_402 e) (ec99905_8828_1_1014 e) (ec99905_8828_1_1306 e)

private theorem ec99905_8828_1_1323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_284 (ec99905_8828_1_1014 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_284 (ec99905_8828_1_402 e) (ec99905_8828_1_1014 e) (ec99905_8828_1_1306 e)

private theorem ec99905_8828_1_1324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_591 ec99905_8828_1_587) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1224 e (ec99905_8828_1_1229 e)

private theorem ec99905_8828_1_1325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_591 ec99905_8828_1_587) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1324 e (ec99905_8828_1_272 e)

private theorem ec99905_8828_1_1326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_280 e))) (Nat.mul (nat_lit 65536) ec99905_8828_1_514) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1112 e (ec99905_8828_1_280 e) ec99905_8828_1_514 (nat_lit 65536) (ec99905_8828_1_1315 e)

private theorem ec99905_8828_1_1330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_13 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_199) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_199 (ec99905_8828_1_13 e) (ec99905_8828_1_958 e) (ec99905_8828_1_1316 e)

private theorem ec99905_8828_1_1331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_199 (ec99905_8828_1_958 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_199 (ec99905_8828_1_13 e) (ec99905_8828_1_958 e) (ec99905_8828_1_1316 e)

private theorem ec99905_8828_1_1332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_13 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_199) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_199 (ec99905_8828_1_13 e) (ec99905_8828_1_958 e) (ec99905_8828_1_1316 e)

private theorem ec99905_8828_1_1337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 56623103)) ec99905_8828_1_825) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_825 Bool.false (nat_lit 56623103) (ec99905_8828_1_1325 e)

private theorem ec99905_8828_1_1338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_255 e) ec99905_8828_1_92) ec99905_8828_1_713 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_255 e) ec99905_8828_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_531 ec99905_8828_1_713) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1111 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_255 e) ec99905_8828_1_92) ec99905_8828_1_531 ec99905_8828_1_713 (ec99905_8828_1_1326 e)

private theorem ec99905_8828_1_1339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_430 e) ec99905_8828_1_770 → @Eq Real (ec99905_8828_1_402 e) (ec99905_8828_1_430 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_580 ec99905_8828_1_770) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_402 e) (ec99905_8828_1_430 e) ec99905_8828_1_580 ec99905_8828_1_770 (ec99905_8828_1_1321 e)

private theorem ec99905_8828_1_1340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_235 e) ec99905_8828_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)) (Nat.add ec99905_8828_1_499 ec99905_8828_1_576) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1105 e (ec99905_8828_1_13 e) (ec99905_8828_1_235 e) ec99905_8828_1_499 ec99905_8828_1_576 (ec99905_8828_1_1330 e)

private theorem ec99905_8828_1_1341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_258 (ec99905_8828_1_1006 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_258 (ec99905_8828_1_99 e) (ec99905_8828_1_1006 e) (ec99905_8828_1_1323 e)

private theorem ec99905_8828_1_1342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_99 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_258 (ec99905_8828_1_99 e) (ec99905_8828_1_1006 e) (ec99905_8828_1_1323 e)

private theorem ec99905_8828_1_1343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_99 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_258 (ec99905_8828_1_99 e) (ec99905_8828_1_1006 e) (ec99905_8828_1_1323 e)

private theorem ec99905_8828_1_1344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_189) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_189 (ec99905_8828_1_255 e) (ec99905_8828_1_931 e) (ec99905_8828_1_1331 e)

private theorem ec99905_8828_1_1345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_189) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_189 (ec99905_8828_1_255 e) (ec99905_8828_1_931 e) (ec99905_8828_1_1331 e)

private theorem ec99905_8828_1_1346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_189 (ec99905_8828_1_931 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_189 (ec99905_8828_1_255 e) (ec99905_8828_1_931 e) (ec99905_8828_1_1331 e)

private theorem ec99905_8828_1_1347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_804 e) (ec99905_8828_1_785 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_629 ec99905_8828_1_876) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1235 e (ec99905_8828_1_1233 e)

private theorem ec99905_8828_1_1350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_629 ec99905_8828_1_876) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1347 e (ec99905_8828_1_788 e)

private theorem ec99905_8828_1_1357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18) (ec99905_8828_1_255 e))) (Nat.mul (nat_lit 18) ec99905_8828_1_492) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1112 e (ec99905_8828_1_255 e) ec99905_8828_1_492 (nat_lit 18) (ec99905_8828_1_1344 e)

private theorem ec99905_8828_1_1358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_99 e)) (Nat.mul (nat_lit 3) ec99905_8828_1_566) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1126 e (ec99905_8828_1_99 e) ec99905_8828_1_566 (nat_lit 3) (ec99905_8828_1_1343 e)

private theorem ec99905_8828_1_1359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_951 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_832 ec99905_8828_1_951) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_832 ec99905_8828_1_951 Bool.false Bool.false (ec99905_8828_1_1337 e)

private theorem ec99905_8828_1_1360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) ec99905_8828_1_92 ec99905_8828_1_404 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_255 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_491 ec99905_8828_1_404) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1105 e (ec99905_8828_1_255 e) ec99905_8828_1_92 ec99905_8828_1_491 ec99905_8828_1_404 (ec99905_8828_1_1345 e)

private theorem ec99905_8828_1_1361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_66 e) ec99905_8828_1_480 → @LE.le Real Real.instLE (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_570 ec99905_8828_1_480) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1133 e (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) ec99905_8828_1_570 ec99905_8828_1_480 (ec99905_8828_1_1342 e)

private theorem ec99905_8828_1_1362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_165 (ec99905_8828_1_885 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_165 (ec99905_8828_1_229 e) (ec99905_8828_1_885 e) (ec99905_8828_1_1346 e)

private theorem ec99905_8828_1_1363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_229 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_165) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_165 (ec99905_8828_1_229 e) (ec99905_8828_1_885 e) (ec99905_8828_1_1346 e)

private theorem ec99905_8828_1_1364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_229 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_165) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_165 (ec99905_8828_1_229 e) (ec99905_8828_1_885 e) (ec99905_8828_1_1346 e)

private theorem ec99905_8828_1_1365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_280 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_240) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_240 (ec99905_8828_1_280 e) (ec99905_8828_1_990 e) (ec99905_8828_1_1341 e)

private theorem ec99905_8828_1_1366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_240) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_240 (ec99905_8828_1_280 e) (ec99905_8828_1_990 e) (ec99905_8828_1_1341 e)

private theorem ec99905_8828_1_1367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_240 (ec99905_8828_1_990 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_240 (ec99905_8828_1_280 e) (ec99905_8828_1_990 e) (ec99905_8828_1_1341 e)

private theorem ec99905_8828_1_1371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_963) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_963 Bool.false (nat_lit 3) (ec99905_8828_1_1350 e)

private theorem ec99905_8828_1_1372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_337 e) ec99905_8828_1_418 → @LT.lt Real Real.instLT (ec99905_8828_1_283 e) (ec99905_8828_1_337 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_506 ec99905_8828_1_418) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1111 e (ec99905_8828_1_283 e) (ec99905_8828_1_337 e) ec99905_8828_1_506 ec99905_8828_1_418 (ec99905_8828_1_1357 e)

private theorem ec99905_8828_1_1374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_250 e) ec99905_8828_1_555 → @Eq Real (ec99905_8828_1_229 e) (ec99905_8828_1_250 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_465 ec99905_8828_1_555) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_229 e) (ec99905_8828_1_250 e) ec99905_8828_1_465 ec99905_8828_1_555 (ec99905_8828_1_1363 e)

private theorem ec99905_8828_1_1376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_502 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_154) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_154 (ec99905_8828_1_502 e) (ec99905_8828_1_720 e) (ec99905_8828_1_1362 e)

private theorem ec99905_8828_1_1377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_502 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_154) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_154 (ec99905_8828_1_502 e) (ec99905_8828_1_720 e) (ec99905_8828_1_1362 e)

private theorem ec99905_8828_1_1378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_154 (ec99905_8828_1_720 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_154 (ec99905_8828_1_502 e) (ec99905_8828_1_720 e) (ec99905_8828_1_1362 e)

private theorem ec99905_8828_1_1379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_47 e)) ec99905_8828_1_637 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_280 e) (ec99905_8828_1_47 e))) (Nat.add ec99905_8828_1_558 ec99905_8828_1_637) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_8828_1_1122 e) (ec99905_8828_1_280 e) (ec99905_8828_1_47 e) ec99905_8828_1_558 ec99905_8828_1_637 (ec99905_8828_1_1366 e)

private theorem ec99905_8828_1_1383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_346 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_214) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_214 (ec99905_8828_1_346 e) (ec99905_8828_1_964 e) (ec99905_8828_1_1367 e)

private theorem ec99905_8828_1_1384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_346 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_214) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_214 (ec99905_8828_1_346 e) (ec99905_8828_1_964 e) (ec99905_8828_1_1367 e)

private theorem ec99905_8828_1_1385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_214 (ec99905_8828_1_964 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_214 (ec99905_8828_1_346 e) (ec99905_8828_1_964 e) (ec99905_8828_1_1367 e)

private theorem ec99905_8828_1_1387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1005 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_965 ec99905_8828_1_1005) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_965 ec99905_8828_1_1005 Bool.false Bool.false (ec99905_8828_1_1371 e)

private theorem ec99905_8828_1_1391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_127 (ec99905_8828_1_664 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_127 (ec99905_8828_1_66 e) (ec99905_8828_1_664 e) (ec99905_8828_1_1378 e)

private theorem ec99905_8828_1_1392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_66 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_127) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_127 (ec99905_8828_1_66 e) (ec99905_8828_1_664 e) (ec99905_8828_1_1378 e)

private theorem ec99905_8828_1_1393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_66 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_127) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_127 (ec99905_8828_1_66 e) (ec99905_8828_1_664 e) (ec99905_8828_1_1378 e)

private theorem ec99905_8828_1_1394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_402 e) ec99905_8828_1_550 → @Eq Real (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_456 ec99905_8828_1_550) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) ec99905_8828_1_456 ec99905_8828_1_550 (ec99905_8828_1_1377 e)

private theorem ec99905_8828_1_1398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_346 e))) (Nat.mul (nat_lit 65536) ec99905_8828_1_551) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1131 e (ec99905_8828_1_346 e) ec99905_8828_1_551 (nat_lit 65536) (ec99905_8828_1_1384 e)

private theorem ec99905_8828_1_1399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_13 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_202) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_202 (ec99905_8828_1_13 e) (ec99905_8828_1_950 e) (ec99905_8828_1_1385 e)

private theorem ec99905_8828_1_1400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_202 (ec99905_8828_1_950 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_202 (ec99905_8828_1_13 e) (ec99905_8828_1_950 e) (ec99905_8828_1_1385 e)

private theorem ec99905_8828_1_1401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_13 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_202) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_202 (ec99905_8828_1_13 e) (ec99905_8828_1_950 e) (ec99905_8828_1_1385 e)

private theorem ec99905_8828_1_1405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_620 ec99905_8828_1_615) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1250 e (ec99905_8828_1_1254 e)

private theorem ec99905_8828_1_1406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_620 ec99905_8828_1_615) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1405 e (ec99905_8828_1_272 e)

private theorem ec99905_8828_1_1407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_8828_1_66 e)) (Nat.mul (nat_lit 5) ec99905_8828_1_439) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1108 e (ec99905_8828_1_66 e) ec99905_8828_1_439 (nat_lit 5) (ec99905_8828_1_1392 e)

private theorem ec99905_8828_1_1408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec99905_8828_1_66 e))) (Nat.mul (nat_lit 32) ec99905_8828_1_431) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1112 e (ec99905_8828_1_66 e) ec99905_8828_1_431 (nat_lit 32) (ec99905_8828_1_1393 e)

private theorem ec99905_8828_1_1409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_337 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_80 (ec99905_8828_1_337 e) (ec99905_8828_1_427 e) (ec99905_8828_1_1391 e)

private theorem ec99905_8828_1_1410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_80 (ec99905_8828_1_427 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_80 (ec99905_8828_1_337 e) (ec99905_8828_1_427 e) (ec99905_8828_1_1391 e)

private theorem ec99905_8828_1_1411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_80 (ec99905_8828_1_337 e) (ec99905_8828_1_427 e) (ec99905_8828_1_1391 e)

private theorem ec99905_8828_1_1414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_341 e ec99905_8828_1_92) ec99905_8828_1_716 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_346 e)) (ec99905_8828_1_341 e ec99905_8828_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_561 ec99905_8828_1_716) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1132 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_346 e)) (ec99905_8828_1_341 e ec99905_8828_1_92) ec99905_8828_1_561 ec99905_8828_1_716 (ec99905_8828_1_1398 e)

private theorem ec99905_8828_1_1415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_235 e) ec99905_8828_1_602 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)) (Nat.add ec99905_8828_1_536 ec99905_8828_1_602) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1127 e (ec99905_8828_1_13 e) (ec99905_8828_1_235 e) ec99905_8828_1_536 ec99905_8828_1_602 (ec99905_8828_1_1399 e)

private theorem ec99905_8828_1_1416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_331 e) (ec99905_8828_1_229 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_618 ec99905_8828_1_475) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_331 e) (ec99905_8828_1_229 e) ec99905_8828_1_618 ec99905_8828_1_475 (ec99905_8828_1_1103 e ec99905_8828_1_365 (ec99905_8828_1_331 e) (ec99905_8828_1_1092 e) (ec99905_8828_1_1102 e)) (ec99905_8828_1_1364 e)

private theorem ec99905_8828_1_1417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_185 (ec99905_8828_1_912 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_185 (ec99905_8828_1_229 e) (ec99905_8828_1_912 e) (ec99905_8828_1_1400 e)

private theorem ec99905_8828_1_1418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_229 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_185) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_185 (ec99905_8828_1_229 e) (ec99905_8828_1_912 e) (ec99905_8828_1_1400 e)

private theorem ec99905_8828_1_1419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_229 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_185) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_185 (ec99905_8828_1_229 e) (ec99905_8828_1_912 e) (ec99905_8828_1_1400 e)

private theorem ec99905_8828_1_1420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_618 ec99905_8828_1_475) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1416 e (ec99905_8828_1_649 e)

private theorem ec99905_8828_1_1421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add ec99905_8828_1_676 ec99905_8828_1_757) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_925 e ec99905_8828_1_676 ec99905_8828_1_757 Bool.false Bool.true (ec99905_8828_1_925 e ec99905_8828_1_392 ec99905_8828_1_426 Bool.false Bool.false (ec99905_8828_1_927 e (ec99905_8828_1_133 e) (ec99905_8828_1_280 e) ec99905_8828_1_226 ec99905_8828_1_285 (ec99905_8828_1_924 e (ec99905_8828_1_109 e) ec99905_8828_1_208 (nat_lit 3) (ec99905_8828_1_917 e (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619440)) (ec99905_8828_1_1197 e))) (ec99905_8828_1_918 e ec99905_8828_1_119 (ec99905_8828_1_280 e) (ec99905_8828_1_694 e) (ec99905_8828_1_1087 e)) (ec99905_8828_1_210 e)) (ec99905_8828_1_923 e ec99905_8828_1_405 Bool.false (nat_lit 2) (ec99905_8828_1_922 e (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) ec99905_8828_1_308 ec99905_8828_1_206 (ec99905_8828_1_917 e ec99905_8828_1_168 (ec99905_8828_1_290 e) (ec99905_8828_1_831 e) (ec99905_8828_1_920 e)) (ec99905_8828_1_918 e (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619440)) (ec99905_8828_1_1197 e)) (ec99905_8828_1_511 e ec_h0)))) (ec99905_8828_1_1318 e ec_h0)

private theorem ec99905_8828_1_1425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_58 ec99905_8828_1_216 (ec99905_8828_1_266 e) (ec99905_8828_1_1410 e)

private theorem ec99905_8828_1_1426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) ec99905_8828_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_58 ec99905_8828_1_216 (ec99905_8828_1_266 e) (ec99905_8828_1_1410 e)

private theorem ec99905_8828_1_1427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_58 (ec99905_8828_1_266 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_58 ec99905_8828_1_216 (ec99905_8828_1_266 e) (ec99905_8828_1_1410 e)

private theorem ec99905_8828_1_1428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8828_1_337 e))) (Nat.mul (nat_lit 8) ec99905_8828_1_423) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1112 e (ec99905_8828_1_337 e) ec99905_8828_1_423 (nat_lit 8) (ec99905_8828_1_1411 e)

private theorem ec99905_8828_1_1429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3932159)) ec99905_8828_1_845) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_845 Bool.false (nat_lit 3932159) (ec99905_8828_1_1406 e)

private theorem ec99905_8828_1_1430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_502 e) ec99905_8828_1_458 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)) (Nat.add ec99905_8828_1_418 ec99905_8828_1_458) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1105 e (ec99905_8828_1_337 e) (ec99905_8828_1_502 e) ec99905_8828_1_418 ec99905_8828_1_458 (ec99905_8828_1_1409 e)

private theorem ec99905_8828_1_1434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_804 e) ec99905_8828_1_597 → @LT.lt Real Real.instLT (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_453 ec99905_8828_1_597) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1111 e (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) ec99905_8828_1_453 ec99905_8828_1_597 (ec99905_8828_1_1408 e)

private theorem ec99905_8828_1_1437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_802) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_802 Bool.false (nat_lit 3) (ec99905_8828_1_1420 e)

private theorem ec99905_8828_1_1438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) ec99905_8828_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_11 ec99905_8828_1_61 (ec99905_8828_1_175 e) (ec99905_8828_1_1427 e)

private theorem ec99905_8828_1_1439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_11 ec99905_8828_1_61 (ec99905_8828_1_175 e) (ec99905_8828_1_1427 e)

private theorem ec99905_8828_1_1440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_11 (ec99905_8828_1_175 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_11 ec99905_8828_1_61 (ec99905_8828_1_175 e) (ec99905_8828_1_1427 e)

private theorem ec99905_8828_1_1441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_250 e) ec99905_8828_1_590 → @Eq Real (ec99905_8828_1_229 e) (ec99905_8828_1_250 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_515 ec99905_8828_1_590) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_229 e) (ec99905_8828_1_250 e) ec99905_8828_1_515 ec99905_8828_1_590 (ec99905_8828_1_1418 e)

private theorem ec99905_8828_1_1442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_502 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_164) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_164 (ec99905_8828_1_502 e) (ec99905_8828_1_774 e) (ec99905_8828_1_1417 e)

private theorem ec99905_8828_1_1443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_502 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_164) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_164 (ec99905_8828_1_502 e) (ec99905_8828_1_774 e) (ec99905_8828_1_1417 e)

private theorem ec99905_8828_1_1444 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_164 (ec99905_8828_1_774 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_164 (ec99905_8828_1_502 e) (ec99905_8828_1_774 e) (ec99905_8828_1_1417 e)

private theorem ec99905_8828_1_1445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) ec99905_8828_1_106 ec99905_8828_1_407 → @Eq Real ec99905_8828_1_216 ec99905_8828_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_406 ec99905_8828_1_407) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e ec99905_8828_1_216 ec99905_8828_1_106 ec99905_8828_1_406 ec99905_8828_1_407 (ec99905_8828_1_1425 e)

private theorem ec99905_8828_1_1446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_804 e) ec99905_8828_1_597 → @LT.lt Real Real.instLT (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_437 ec99905_8828_1_597) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1111 e (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) ec99905_8828_1_437 ec99905_8828_1_597 (ec99905_8828_1_1428 e)

private theorem ec99905_8828_1_1451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_109 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4178047632588158428539520576)) (ec99905_8828_1_1440 e)

private theorem ec99905_8828_1_1452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_109 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4178047632588158428539520576)) (ec99905_8828_1_1440 e)

private theorem ec99905_8828_1_1453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8828_1_61) (Nat.mul (nat_lit 1048576) ec99905_8828_1_394) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1116 e (nat_lit 1048576) (ec99905_8828_1_1438 e)

private theorem ec99905_8828_1_1454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8828_1_61)) (Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_393) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1112 e ec99905_8828_1_61 ec99905_8828_1_393 (nat_lit 18446744073709551616) (ec99905_8828_1_1439 e)

private theorem ec99905_8828_1_1455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8828_1_61) (Nat.mul (nat_lit 2) ec99905_8828_1_394) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1116 e (nat_lit 2) (ec99905_8828_1_1438 e)

private theorem ec99905_8828_1_1462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_66 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_143 (ec99905_8828_1_66 e) (ec99905_8828_1_723 e) (ec99905_8828_1_1444 e)

private theorem ec99905_8828_1_1463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_66 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_143 (ec99905_8828_1_66 e) (ec99905_8828_1_723 e) (ec99905_8828_1_1444 e)

private theorem ec99905_8828_1_1464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_143 (ec99905_8828_1_723 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_143 (ec99905_8828_1_66 e) (ec99905_8828_1_723 e) (ec99905_8828_1_1444 e)

private theorem ec99905_8828_1_1465 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_402 e) ec99905_8828_1_577 → @Eq Real (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_496 ec99905_8828_1_577) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) ec99905_8828_1_496 ec99905_8828_1_577 (ec99905_8828_1_1442 e)

private theorem ec99905_8828_1_1467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_13 e)) (ec99905_8828_1_378 ec99905_8828_1_199) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (Nat.add (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_378 ec99905_8828_1_199) ec99905_8828_1_418)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) s → @LE.le Real Real.instLE (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) ec99905_8828_1_418 (ec99905_8828_1_378 ec99905_8828_1_199) (ec99905_8828_1_1409 e)

private theorem ec99905_8828_1_1469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add (nat_lit 0) ec99905_8828_1_394) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1111 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8828_1_1104 e)) (ec99905_8828_1_1438 e)

private theorem ec99905_8828_1_1470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add (nat_lit 0) ec99905_8828_1_394) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1469 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_8828_1_1471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_109 e))) (Nat.mul (nat_lit 3) ec99905_8828_1_380) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1112 e (ec99905_8828_1_109 e) ec99905_8828_1_380 (nat_lit 3) (ec99905_8828_1_1451 e)

private theorem ec99905_8828_1_1472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_252 e) ec99905_8828_1_595 → @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_403 ec99905_8828_1_595) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1111 e ec99905_8828_1_101 (ec99905_8828_1_252 e) ec99905_8828_1_403 ec99905_8828_1_595 (ec99905_8828_1_1454 e)

private theorem ec99905_8828_1_1473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_8828_1_66 e)) (Nat.mul (nat_lit 5) ec99905_8828_1_480) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1126 e (ec99905_8828_1_66 e) ec99905_8828_1_480 (nat_lit 5) (ec99905_8828_1_1463 e)

private theorem ec99905_8828_1_1474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec99905_8828_1_66 e))) (Nat.mul (nat_lit 32) ec99905_8828_1_493) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1131 e (ec99905_8828_1_66 e) ec99905_8828_1_493 (nat_lit 32) (ec99905_8828_1_1462 e)

private theorem ec99905_8828_1_1476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_129 (ec99905_8828_1_560 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_129 (ec99905_8828_1_337 e) (ec99905_8828_1_560 e) (ec99905_8828_1_1464 e)

private theorem ec99905_8828_1_1477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_129 (ec99905_8828_1_337 e) (ec99905_8828_1_560 e) (ec99905_8828_1_1464 e)

private theorem ec99905_8828_1_1478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_337 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_129 (ec99905_8828_1_337 e) (ec99905_8828_1_560 e) (ec99905_8828_1_1464 e)

private theorem ec99905_8828_1_1483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 1044511908147039606644146167)) ec99905_8828_1_413) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_413 Bool.true (nat_lit 1044511908147039606644146167) (ec99905_8828_1_1470 e)

private theorem ec99905_8828_1_1484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_280 e) ec99905_8828_1_517 → @Eq Real (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_397 ec99905_8828_1_517) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1107 e (ec99905_8828_1_133 e) (ec99905_8828_1_280 e) ec99905_8828_1_397 ec99905_8828_1_517 (ec99905_8828_1_1471 e)

private theorem ec99905_8828_1_1488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_331 e) (ec99905_8828_1_229 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_652 ec99905_8828_1_513) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_331 e) (ec99905_8828_1_229 e) ec99905_8828_1_652 ec99905_8828_1_513 (ec99905_8828_1_1123 e ec99905_8828_1_384 (ec99905_8828_1_331 e) (ec99905_8828_1_1098 e) (ec99905_8828_1_1124 e)) (ec99905_8828_1_1419 e)

private theorem ec99905_8828_1_1489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_280 e) (ec99905_8828_1_47 e))) (Nat.add ec99905_8828_1_558 ec99905_8828_1_637) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1379 e (ec99905_8828_1_1123 e ec99905_8828_1_364 (ec99905_8828_1_47 e) (ec99905_8828_1_1085 e) (ec99905_8828_1_1205 e))

private theorem ec99905_8828_1_1490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_652 ec99905_8828_1_513) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1488 e (ec99905_8828_1_649 e)

private theorem ec99905_8828_1_1491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_89 (ec99905_8828_1_366 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_89 ec99905_8828_1_216 (ec99905_8828_1_366 e) (ec99905_8828_1_1476 e)

private theorem ec99905_8828_1_1492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_89) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_89 ec99905_8828_1_216 (ec99905_8828_1_366 e) (ec99905_8828_1_1476 e)

private theorem ec99905_8828_1_1493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) ec99905_8828_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_89) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_89 ec99905_8828_1_216 (ec99905_8828_1_366 e) (ec99905_8828_1_1476 e)

private theorem ec99905_8828_1_1494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8828_1_337 e))) (Nat.mul (nat_lit 8) ec99905_8828_1_464) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1131 e (ec99905_8828_1_337 e) ec99905_8828_1_464 (nat_lit 8) (ec99905_8828_1_1477 e)

private theorem ec99905_8828_1_1495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) ec99905_8828_1_92 ec99905_8828_1_433 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_468 ec99905_8828_1_433) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1137 e ec99905_8828_1_92 ec99905_8828_1_468 ec99905_8828_1_433 (ec99905_8828_1_1478 e)

private theorem ec99905_8828_1_1496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_502 e) ec99905_8828_1_495 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)) (Nat.add ec99905_8828_1_468 ec99905_8828_1_495) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1137 e (ec99905_8828_1_502 e) ec99905_8828_1_468 ec99905_8828_1_495 (ec99905_8828_1_1478 e)

private theorem ec99905_8828_1_1497 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_804 e) ec99905_8828_1_630 → @LT.lt Real Real.instLT (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_500 ec99905_8828_1_630) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1132 e (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) ec99905_8828_1_500 ec99905_8828_1_630 (ec99905_8828_1_1474 e)

private theorem ec99905_8828_1_1500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_830) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_830 Bool.false (nat_lit 3) (ec99905_8828_1_1490 e)

private theorem ec99905_8828_1_1501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)) (Nat.add ec99905_8828_1_499 ec99905_8828_1_576) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1340 e (ec99905_8828_1_1246 e)

private theorem ec99905_8828_1_1502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_346 e) ec99905_8828_1_546 → @Eq Real (ec99905_8828_1_346 e) (ec99905_8828_1_316 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_833 ec99905_8828_1_546) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1129 e (ec99905_8828_1_316 e) (ec99905_8828_1_346 e) ec99905_8828_1_833 ec99905_8828_1_546 (ec99905_8828_1_1489 e)

private theorem ec99905_8828_1_1503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) ec99905_8828_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_42 ec99905_8828_1_110 (ec99905_8828_1_268 e) (ec99905_8828_1_1491 e)

private theorem ec99905_8828_1_1504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_42 (ec99905_8828_1_268 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_42 ec99905_8828_1_110 (ec99905_8828_1_268 e) (ec99905_8828_1_1491 e)

private theorem ec99905_8828_1_1505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_42 ec99905_8828_1_110 (ec99905_8828_1_268 e) (ec99905_8828_1_1491 e)

private theorem ec99905_8828_1_1507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) ec99905_8828_1_106 ec99905_8828_1_440 → @Eq Real ec99905_8828_1_216 ec99905_8828_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_455 ec99905_8828_1_440) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e ec99905_8828_1_216 ec99905_8828_1_106 ec99905_8828_1_455 ec99905_8828_1_440 (ec99905_8828_1_1492 e)

private theorem ec99905_8828_1_1511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_804 e) ec99905_8828_1_630 → @LT.lt Real Real.instLT (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_479 ec99905_8828_1_630) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1132 e (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) ec99905_8828_1_479 ec99905_8828_1_630 (ec99905_8828_1_1494 e)

private theorem ec99905_8828_1_1515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_453 ec99905_8828_1_597) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1434 e (ec99905_8828_1_1209 e)

private theorem ec99905_8828_1_1516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_16 ec99905_8828_1_61 (ec99905_8828_1_176 e) (ec99905_8828_1_1504 e)

private theorem ec99905_8828_1_1517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) ec99905_8828_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_16 ec99905_8828_1_61 (ec99905_8828_1_176 e) (ec99905_8828_1_1504 e)

private theorem ec99905_8828_1_1518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_16 (ec99905_8828_1_176 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_16 ec99905_8828_1_61 (ec99905_8828_1_176 e) (ec99905_8828_1_1504 e)

private theorem ec99905_8828_1_1520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_47 e) ec99905_8828_1_635 → @LE.le Real Real.instLE ec99905_8828_1_110 (ec99905_8828_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_435 ec99905_8828_1_635) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1133 e ec99905_8828_1_110 (ec99905_8828_1_47 e) ec99905_8828_1_435 ec99905_8828_1_635 (ec99905_8828_1_1505 e)

private theorem ec99905_8828_1_1521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_250 e) (ec99905_8828_1_132 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_564 ec99905_8828_1_544) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1282 e (ec99905_8828_1_1309 e)

private theorem ec99905_8828_1_1522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_564 ec99905_8828_1_544) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1521 e (ec99905_8828_1_522 e)

private theorem ec99905_8828_1_1527 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_437 ec99905_8828_1_597) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1446 e (ec99905_8828_1_1209 e)

private theorem ec99905_8828_1_1528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_109 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290142196707511001997640128)) (ec99905_8828_1_1518 e)

private theorem ec99905_8828_1_1529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_109 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290142196707511001997640128)) (ec99905_8828_1_1518 e)

private theorem ec99905_8828_1_1530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add (nat_lit 0) ec99905_8828_1_429) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1129 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_110 (nat_lit 0) ec99905_8828_1_429 (ec99905_8828_1_1130 e) (ec99905_8828_1_1503 e)

private theorem ec99905_8828_1_1531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add (nat_lit 0) ec99905_8828_1_429) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1530 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec99905_8828_1_1532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8828_1_61)) (Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_420) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1131 e ec99905_8828_1_61 ec99905_8828_1_420 (nat_lit 18446744073709551616) (ec99905_8828_1_1516 e)

private theorem ec99905_8828_1_1533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8828_1_61) (Nat.mul (nat_lit 2) ec99905_8828_1_421) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1140 e (nat_lit 2) (ec99905_8828_1_1517 e)

private theorem ec99905_8828_1_1534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8828_1_61) (Nat.mul (nat_lit 1048576) ec99905_8828_1_421) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1140 e (nat_lit 1048576) (ec99905_8828_1_1517 e)

private theorem ec99905_8828_1_1535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18) ec99905_8828_1_61) (Nat.mul (nat_lit 18) ec99905_8828_1_421) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1140 e (nat_lit 18) (ec99905_8828_1_1517 e)

private theorem ec99905_8828_1_1536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_786) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_786 Bool.false (nat_lit 3) (ec99905_8828_1_1522 e)

private theorem ec99905_8828_1_1543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add (nat_lit 0) ec99905_8828_1_421) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1132 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_421 (ec99905_8828_1_1130 e) (ec99905_8828_1_1517 e)

private theorem ec99905_8828_1_1544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add (nat_lit 0) ec99905_8828_1_421) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1543 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_8828_1_1545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_109 e))) (Nat.mul (nat_lit 3) ec99905_8828_1_409) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1131 e (ec99905_8828_1_109 e) ec99905_8828_1_409 (nat_lit 3) (ec99905_8828_1_1528 e)

private theorem ec99905_8828_1_1546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 1310719)) ec99905_8828_1_454) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_454 Bool.false (nat_lit 1310719) (ec99905_8828_1_1531 e)

private theorem ec99905_8828_1_1548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_252 e) ec99905_8828_1_625 → @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_442 ec99905_8828_1_625) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1132 e ec99905_8828_1_101 (ec99905_8828_1_252 e) ec99905_8828_1_442 ec99905_8828_1_625 (ec99905_8828_1_1532 e)

private theorem ec99905_8828_1_1555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 72535549176877750461398959)) ec99905_8828_1_434) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_434 Bool.true (nat_lit 72535549176877750461398959) (ec99905_8828_1_1544 e)

private theorem ec99905_8828_1_1560 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_280 e) ec99905_8828_1_556 → @Eq Real (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_425 ec99905_8828_1_556) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1129 e (ec99905_8828_1_133 e) (ec99905_8828_1_280 e) ec99905_8828_1_425 ec99905_8828_1_556 (ec99905_8828_1_1545 e)

private theorem ec99905_8828_1_1561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_968 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_478 ec99905_8828_1_968) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_478 ec99905_8828_1_968 Bool.false Bool.false (ec99905_8828_1_1546 e)

private theorem ec99905_8828_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_229 e) (ec99905_8828_1_250 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_465 ec99905_8828_1_555) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1374 e (ec99905_8828_1_1274 e)

private theorem ec99905_8828_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_465 ec99905_8828_1_555) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1565 e (ec99905_8828_1_140 e)

private theorem ec99905_8828_1_1570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_235 e) (ec99905_8828_1_91 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_581 ec99905_8828_1_459) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1251 e (ec99905_8828_1_1407 e)

private theorem ec99905_8828_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_581 ec99905_8828_1_459) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1570 e (ec99905_8828_1_443 e)

private theorem ec99905_8828_1_1572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_403 ec99905_8828_1_595) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1472 e (ec99905_8828_1_1100 e ec99905_8828_1_334 (ec99905_8828_1_252 e) (ec99905_8828_1_1053 e) (ec99905_8828_1_1208 e))

private theorem ec99905_8828_1_1575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_756) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_756 Bool.false (nat_lit 3) (ec99905_8828_1_1566 e)

private theorem ec99905_8828_1_1576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_13 e)) (ec99905_8828_1_401 ec99905_8828_1_202) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (Nat.add (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_401 ec99905_8828_1_202) (Nat.mul (nat_lit 18) ec99905_8828_1_421))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) Bool.true → @LT.lt Real Real.instLT ec99905_8828_1_94 (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) ec99905_8828_1_94 (ec99905_8828_1_13 e) (Nat.mul (nat_lit 18) ec99905_8828_1_421) (ec99905_8828_1_401 ec99905_8828_1_202) (ec99905_8828_1_1535 e)

private theorem ec99905_8828_1_1585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_761) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_761 Bool.false (nat_lit 3) (ec99905_8828_1_1571 e)

private theorem ec99905_8828_1_1587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_583 ec99905_8828_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1236 e (ec99905_8828_1_1452 e)

private theorem ec99905_8828_1_1588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_583 ec99905_8828_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1587 e (ec99905_8828_1_511 e ec_h0)

private theorem ec99905_8828_1_1590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_722 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_764 ec99905_8828_1_722) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_764 ec99905_8828_1_722 Bool.false Bool.false (ec99905_8828_1_1575 e)

private theorem ec99905_8828_1_1592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_456 ec99905_8828_1_550) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1394 e (ec99905_8828_1_1283 e)

private theorem ec99905_8828_1_1595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_456 ec99905_8828_1_550) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1592 e (ec99905_8828_1_857 e)

private theorem ec99905_8828_1_1596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_768 ec99905_8828_1_740) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_768 ec99905_8828_1_740 Bool.false Bool.false (ec99905_8828_1_1585 e)

private theorem ec99905_8828_1_1600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_325 e) ec99905_8828_1_216) (Nat.add ec99905_8828_1_572 ec99905_8828_1_410) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1267 e (ec99905_8828_1_1426 e)

private theorem ec99905_8828_1_1601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_832 ec99905_8828_1_951) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1359 e (ec99905_8828_1_1317 e)

private theorem ec99905_8828_1_1602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_500 ec99905_8828_1_630) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1497 e (ec99905_8828_1_1220 e)

private theorem ec99905_8828_1_1606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 56623103)) ec99905_8828_1_735) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1106 e ec99905_8828_1_735 Bool.false (nat_lit 56623103) (ec99905_8828_1_1588 e ec_h0)

private theorem ec99905_8828_1_1607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)) (Nat.add ec99905_8828_1_536 ec99905_8828_1_602) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1415 e (ec99905_8828_1_1277 e)

private theorem ec99905_8828_1_1608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_8828_1_110 (ec99905_8828_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_435 ec99905_8828_1_635) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1520 e (ec99905_8828_1_1121 e ec99905_8828_1_364 (ec99905_8828_1_47 e) (ec99905_8828_1_1085 e) (ec99905_8828_1_1205 e))

private theorem ec99905_8828_1_1609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_435 ec99905_8828_1_635) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1608 e (ec99905_8828_1_195 e ec_h0)

private theorem ec99905_8828_1_1610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_250 e) (ec99905_8828_1_132 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_588 ec99905_8828_1_574) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1320 e (ec99905_8828_1_1358 e)

private theorem ec99905_8828_1_1611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_588 ec99905_8828_1_574) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1610 e (ec99905_8828_1_522 e)

private theorem ec99905_8828_1_1615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_738) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_738 Bool.false (nat_lit 3) (ec99905_8828_1_1595 e)

private theorem ec99905_8828_1_1621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_479 ec99905_8828_1_630) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1511 e (ec99905_8828_1_1220 e)

private theorem ec99905_8828_1_1622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 1310719)) ec99905_8828_1_801) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1135 e ec99905_8828_1_801 Bool.false (nat_lit 1310719) (ec99905_8828_1_1609 e ec_h0)

private theorem ec99905_8828_1_1623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_820) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_820 Bool.false (nat_lit 3) (ec99905_8828_1_1611 e)

private theorem ec99905_8828_1_1626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_537 ec99905_8828_1_439) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1313 e (ec99905_8828_1_1392 e)

private theorem ec99905_8828_1_1630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_537 ec99905_8828_1_439) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1626 e (ec99905_8828_1_179 e ec_h0)

private theorem ec99905_8828_1_1632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_947 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_747 ec99905_8828_1_947) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_747 ec99905_8828_1_947 Bool.false Bool.false (ec99905_8828_1_1615 e)

private theorem ec99905_8828_1_1640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 11)) ec99905_8828_1_732) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1106 e ec99905_8828_1_732 Bool.false (nat_lit 11) (ec99905_8828_1_1630 e ec_h0)

private theorem ec99905_8828_1_1642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1015 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_807 ec99905_8828_1_1015) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_807 ec99905_8828_1_1015 Bool.false Bool.true (ec99905_8828_1_1622 e ec_h0)

private theorem ec99905_8828_1_1654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_428 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_736 ec99905_8828_1_428) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1109 e ec99905_8828_1_736 ec99905_8828_1_428 Bool.false Bool.true (ec99905_8828_1_1640 e ec_h0)

private theorem ec99905_8828_1_1656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_229 e) (ec99905_8828_1_250 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_515 ec99905_8828_1_590) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1441 e (ec99905_8828_1_1307 e)

private theorem ec99905_8828_1_1657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_515 ec99905_8828_1_590) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1656 e (ec99905_8828_1_140 e)

private theorem ec99905_8828_1_1663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_235 e) (ec99905_8828_1_91 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_600 ec99905_8828_1_505) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1286 e (ec99905_8828_1_1473 e)

private theorem ec99905_8828_1_1664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_600 ec99905_8828_1_505) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1663 e (ec99905_8828_1_443 e)

private theorem ec99905_8828_1_1669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_325 e) (ec99905_8828_1_274 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_569 ec99905_8828_1_779) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1270 e (ec99905_8828_1_1501 e)

private theorem ec99905_8828_1_1670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_569 ec99905_8828_1_779) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1669 e (ec99905_8828_1_279 e)

private theorem ec99905_8828_1_1672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_794) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_794 Bool.false (nat_lit 3) (ec99905_8828_1_1657 e)

private theorem ec99905_8828_1_1673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_442 ec99905_8828_1_625) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1548 e (ec99905_8828_1_1238 e)

private theorem ec99905_8828_1_1674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_798) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_798 Bool.false (nat_lit 3) (ec99905_8828_1_1664 e)

private theorem ec99905_8828_1_1683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_906) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_906 Bool.false (nat_lit 3) (ec99905_8828_1_1670 e)

private theorem ec99905_8828_1_1686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_803 ec99905_8828_1_739) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_803 ec99905_8828_1_739 Bool.false Bool.false (ec99905_8828_1_1672 e)

private theorem ec99905_8828_1_1687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_403 ec99905_8828_1_595) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1572 e (ec99905_8828_1_1232 e ec_h0)

private theorem ec99905_8828_1_1688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_496 ec99905_8828_1_577) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1465 e (ec99905_8828_1_1322 e)

private theorem ec99905_8828_1_1689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_496 ec99905_8828_1_577) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1688 e (ec99905_8828_1_857 e)

private theorem ec99905_8828_1_1690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_773 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_811 ec99905_8828_1_773) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_811 ec99905_8828_1_773 Bool.false Bool.false (ec99905_8828_1_1674 e)

private theorem ec99905_8828_1_1691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_283 e) (ec99905_8828_1_337 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_506 ec99905_8828_1_418) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1372 e (ec99905_8828_1_1409 e)

private theorem ec99905_8828_1_1694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_325 e) ec99905_8828_1_216) (Nat.add ec99905_8828_1_592 ec99905_8828_1_448) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1303 e (ec99905_8828_1_1493 e)

private theorem ec99905_8828_1_1695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (Nat.add (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_378 ec99905_8828_1_199) ec99905_8828_1_418)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) s → @LE.le Real Real.instLE (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1467 e (ec99905_8828_1_1332 e)

private theorem ec99905_8828_1_1696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (Nat.add (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) (Nat.mul (Nat.succ (nat_lit 3)) (Nat.add (ec99905_8828_1_378 ec99905_8828_1_199) ec99905_8828_1_418)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) s → @LE.le Real Real.instLE (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1695 e (nat_lit 3)

private theorem ec99905_8828_1_1698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) s → @LE.le Real Real.instLE (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1696 e ((by decide +kernel))

private theorem ec99905_8828_1_1699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) Bool.true → @LE.le Real Real.instLE (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1698 e Bool.true

private theorem ec99905_8828_1_1700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_614 ec99905_8828_1_408) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1269 e (ec99905_8828_1_1529 e)

private theorem ec99905_8828_1_1703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_614 ec99905_8828_1_408) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1700 e (ec99905_8828_1_511 e ec_h0)

private theorem ec99905_8828_1_1713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_953 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_911 ec99905_8828_1_953) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_911 ec99905_8828_1_953 Bool.false Bool.false (ec99905_8828_1_1683 e)

private theorem ec99905_8828_1_1716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_397 ec99905_8828_1_517) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1484 e (ec99905_8828_1_1314 e)

private theorem ec99905_8828_1_1717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_397 ec99905_8828_1_517) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1716 e (ec99905_8828_1_210 e)

private theorem ec99905_8828_1_1718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 56623103)) ec99905_8828_1_752) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1106 e ec99905_8828_1_752 Bool.true (nat_lit 56623103) (ec99905_8828_1_1687 e ec_h0)

private theorem ec99905_8828_1_1720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_777) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_777 Bool.false (nat_lit 3) (ec99905_8828_1_1689 e)

private theorem ec99905_8828_1_1722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)) (Nat.add ec99905_8828_1_418 ec99905_8828_1_458) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1430 e (ec99905_8828_1_1376 e)

private theorem ec99905_8828_1_1723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3932159)) ec99905_8828_1_766) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1135 e ec99905_8828_1_766 Bool.false (nat_lit 3932159) (ec99905_8828_1_1703 e ec_h0)

private theorem ec99905_8828_1_1729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 18874367)) ec99905_8828_1_717) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_717 Bool.false (nat_lit 18874367) (ec99905_8828_1_1717 e)

private theorem ec99905_8828_1_1736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_255 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_491 ec99905_8828_1_404) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1360 e (ec99905_8828_1_1453 e)

private theorem ec99905_8828_1_1738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_570 ec99905_8828_1_480) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1361 e (ec99905_8828_1_1463 e)

private theorem ec99905_8828_1_1739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_570 ec99905_8828_1_480) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1738 e (ec99905_8828_1_179 e ec_h0)

private theorem ec99905_8828_1_1741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_960 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_793 ec99905_8828_1_960) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_793 ec99905_8828_1_960 Bool.false Bool.false (ec99905_8828_1_1720 e)

private theorem ec99905_8828_1_1753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 11)) ec99905_8828_1_767) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1135 e ec99905_8828_1_767 Bool.false (nat_lit 11) (ec99905_8828_1_1739 e ec_h0)

private theorem ec99905_8828_1_1762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_463 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_775 ec99905_8828_1_463) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_775 ec99905_8828_1_463 Bool.false Bool.true (ec99905_8828_1_1753 e ec_h0)

private theorem ec99905_8828_1_1778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_346 e) (ec99905_8828_1_316 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_833 ec99905_8828_1_546) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1502 e (ec99905_8828_1_1383 e)

private theorem ec99905_8828_1_1780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_833 ec99905_8828_1_546) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1778 e (ec99905_8828_1_838 e ec_h0)

private theorem ec99905_8828_1_1781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_695 e) (ec99905_8828_1_666 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_611 ec99905_8828_1_708) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_695 e) (ec99905_8828_1_666 e) ec99905_8828_1_611 ec99905_8828_1_708 (ec99905_8828_1_1103 e ec99905_8828_1_357 (ec99905_8828_1_695 e) (ec99905_8828_1_1079 e) (ec99905_8828_1_1200 e)) (ec99905_8828_1_1722 e)

private theorem ec99905_8828_1_1785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_216 ec99905_8828_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_406 ec99905_8828_1_407) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1445 e (ec99905_8828_1_1455 e)

private theorem ec99905_8828_1_1786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_611 ec99905_8828_1_708) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1781 e (ec99905_8828_1_667 e)

private theorem ec99905_8828_1_1787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_406 ec99905_8828_1_407) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1785 e ec99905_8828_1_326

private theorem ec99905_8828_1_1790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_442 ec99905_8828_1_625) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1673 e (ec99905_8828_1_1232 e ec_h0)

private theorem ec99905_8828_1_1792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_674) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_674 Bool.false (nat_lit 3) (ec99905_8828_1_1787 e)

private theorem ec99905_8828_1_1793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 1310719)) ec99905_8828_1_934) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1135 e ec99905_8828_1_934 Bool.false (nat_lit 1310719) (ec99905_8828_1_1780 e ec_h0)

private theorem ec99905_8828_1_1794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_889) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_889 Bool.false (nat_lit 3) (ec99905_8828_1_1786 e)

private theorem ec99905_8828_1_1797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_402 e) (ec99905_8828_1_430 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_541 ec99905_8828_1_734) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1294 e (ec99905_8828_1_1600 e)

private theorem ec99905_8828_1_1798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_541 ec99905_8828_1_734) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1797 e (ec99905_8828_1_367 e)

private theorem ec99905_8828_1_1801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_325 e) (ec99905_8828_1_274 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_596 ec99905_8828_1_813) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1305 e (ec99905_8828_1_1607 e)

private theorem ec99905_8828_1_1802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3932159)) ec99905_8828_1_787) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1135 e ec99905_8828_1_787 Bool.true (nat_lit 3932159) (ec99905_8828_1_1790 e ec_h0)

private theorem ec99905_8828_1_1803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_596 ec99905_8828_1_813) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1801 e (ec99905_8828_1_279 e)

private theorem ec99905_8828_1_1804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_809 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_896 ec99905_8828_1_809) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_896 ec99905_8828_1_809 Bool.false Bool.false (ec99905_8828_1_1794 e)

private theorem ec99905_8828_1_1805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1013 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_693 ec99905_8828_1_1013) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_693 ec99905_8828_1_1013 Bool.false Bool.false (ec99905_8828_1_1792 e)

private theorem ec99905_8828_1_1808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_887) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_887 Bool.false (nat_lit 3) (ec99905_8828_1_1798 e)

private theorem ec99905_8828_1_1809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_879 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_939 ec99905_8828_1_879) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_939 ec99905_8828_1_879 Bool.false Bool.true (ec99905_8828_1_1793 e ec_h0)

private theorem ec99905_8828_1_1810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)) (Nat.add ec99905_8828_1_468 ec99905_8828_1_495) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1496 e (ec99905_8828_1_1443 e)

private theorem ec99905_8828_1_1812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_425 ec99905_8828_1_556) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1560 e (ec99905_8828_1_1365 e)

private theorem ec99905_8828_1_1813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_425 ec99905_8828_1_556) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1812 e (ec99905_8828_1_210 e)

private theorem ec99905_8828_1_1814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_933) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_933 Bool.false (nat_lit 3) (ec99905_8828_1_1803 e)

private theorem ec99905_8828_1_1815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_977 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_796 ec99905_8828_1_977) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_796 ec99905_8828_1_977 Bool.true Bool.true (ec99905_8828_1_1802 e ec_h0)

private theorem ec99905_8828_1_1816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_797 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_898 ec99905_8828_1_797) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_898 ec99905_8828_1_797 Bool.false Bool.false (ec99905_8828_1_1808 e)

private theorem ec99905_8828_1_1822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 1310719)) ec99905_8828_1_733) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_733 Bool.false (nat_lit 1310719) (ec99905_8828_1_1813 e)

private theorem ec99905_8828_1_1825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_967 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_935 ec99905_8828_1_967) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_935 ec99905_8828_1_967 Bool.false Bool.false (ec99905_8828_1_1814 e)

private theorem ec99905_8828_1_1838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (Nat.add (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_401 ec99905_8828_1_202) (Nat.mul (nat_lit 18) ec99905_8828_1_421))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) Bool.true → @LT.lt Real Real.instLT ec99905_8828_1_94 (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1576 e (ec99905_8828_1_1401 e)

private theorem ec99905_8828_1_1839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (Nat.add (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) (Nat.mul (Nat.succ (nat_lit 3)) (Nat.add (ec99905_8828_1_401 ec99905_8828_1_202) (Nat.mul (nat_lit 18) ec99905_8828_1_421))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) Bool.true → @LT.lt Real Real.instLT ec99905_8828_1_94 (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1838 e (nat_lit 3)

private theorem ec99905_8828_1_1840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) Bool.true → @LT.lt Real Real.instLT ec99905_8828_1_94 (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1839 e ((by decide +kernel))

private theorem ec99905_8828_1_1844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_695 e) (ec99905_8828_1_666 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_647 ec99905_8828_1_731) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_695 e) (ec99905_8828_1_666 e) ec99905_8828_1_647 ec99905_8828_1_731 (ec99905_8828_1_1123 e ec99905_8828_1_373 (ec99905_8828_1_695 e) (ec99905_8828_1_1089 e) (ec99905_8828_1_1201 e)) (ec99905_8828_1_1810 e)

private theorem ec99905_8828_1_1845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_647 ec99905_8828_1_731) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1844 e (ec99905_8828_1_667 e)

private theorem ec99905_8828_1_1846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_468 ec99905_8828_1_433) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1495 e (ec99905_8828_1_1534 e)

private theorem ec99905_8828_1_1850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_216 ec99905_8828_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_455 ec99905_8828_1_440) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1507 e (ec99905_8828_1_1533 e)

private theorem ec99905_8828_1_1851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_455 ec99905_8828_1_440) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1850 e ec99905_8828_1_326

private theorem ec99905_8828_1_1853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_907) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_907 Bool.false (nat_lit 3) (ec99905_8828_1_1845 e)

private theorem ec99905_8828_1_1855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_710) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_710 Bool.false (nat_lit 3) (ec99905_8828_1_1851 e)

private theorem ec99905_8828_1_1857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_835 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_913 ec99905_8828_1_835) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_913 ec99905_8828_1_835 Bool.false Bool.false (ec99905_8828_1_1853 e)

private theorem ec99905_8828_1_1859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_402 e) (ec99905_8828_1_430 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_580 ec99905_8828_1_770) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1339 e (ec99905_8828_1_1694 e)

private theorem ec99905_8828_1_1860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_580 ec99905_8828_1_770) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1859 e (ec99905_8828_1_367 e)

private theorem ec99905_8828_1_1861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_853 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_718 ec99905_8828_1_853) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_718 ec99905_8828_1_853 Bool.false Bool.false (ec99905_8828_1_1855 e)

private theorem ec99905_8828_1_1864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_904) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_904 Bool.false (nat_lit 3) (ec99905_8828_1_1860 e)

private theorem ec99905_8828_1_1865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_255 e) ec99905_8828_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_531 ec99905_8828_1_713) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1338 e (ec99905_8828_1_1736 e)

private theorem ec99905_8828_1_1866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_531 ec99905_8828_1_713) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1865 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_8828_1_255 e)).2.1 (ec99905_8828_1_236 e))

private theorem ec99905_8828_1_1868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_822 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_910 ec99905_8828_1_822) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_910 ec99905_8828_1_822 Bool.false Bool.false (ec99905_8828_1_1864 e)

private theorem ec99905_8828_1_1869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 287)) ec99905_8828_1_862) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_862 Bool.true (nat_lit 287) (ec99905_8828_1_1866 e)

private theorem ec99905_8828_1_1873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_762 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_866 ec99905_8828_1_762) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_866 ec99905_8828_1_762 Bool.true Bool.true (ec99905_8828_1_1869 e)

private theorem ec99905_8828_1_1879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_736 ec99905_8828_1_428) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1654 e ec_h0 (ec99905_8828_1_1483 e)

private theorem ec99905_8828_1_1885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1032 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_865 ec99905_8828_1_1032) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1109 e ec99905_8828_1_865 ec99905_8828_1_1032 Bool.true Bool.false (ec99905_8828_1_1879 e ec_h0)

private theorem ec99905_8828_1_1895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_768 ec99905_8828_1_740) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1596 e (ec99905_8828_1_1606 e ec_h0)

private theorem ec99905_8828_1_1904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_896 ec99905_8828_1_809) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1804 e (ec99905_8828_1_1437 e)

private theorem ec99905_8828_1_1906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1003 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_995 ec99905_8828_1_1003) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_995 ec99905_8828_1_1003 Bool.false Bool.false (ec99905_8828_1_1904 e)

private theorem ec99905_8828_1_1908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_764 ec99905_8828_1_722) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1590 e (ec99905_8828_1_1729 e)

private theorem ec99905_8828_1_1909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_775 ec99905_8828_1_463) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1762 e ec_h0 (ec99905_8828_1_1555 e)

private theorem ec99905_8828_1_1910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_998 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_893 ec99905_8828_1_998) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_893 ec99905_8828_1_998 Bool.true Bool.false (ec99905_8828_1_1909 e ec_h0)

private theorem ec99905_8828_1_1913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_346 e)) (ec99905_8828_1_341 e ec99905_8828_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_561 ec99905_8828_1_716) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1414 e (ec99905_8828_1_1846 e)

private theorem ec99905_8828_1_1914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_561 ec99905_8828_1_716) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1913 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_8828_1_337 e)).2.1 ((ec99905_8828_1_315 e).1 (ec99905_8828_1_236 e) (ec99905_8828_1_244 e ec_h0)))

private theorem ec99905_8828_1_1917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_8828_1_872) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1135 e ec99905_8828_1_872 Bool.true (nat_lit 19) (ec99905_8828_1_1914 e ec_h0)

private theorem ec99905_8828_1_1919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_898 ec99905_8828_1_797) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1816 e (ec99905_8828_1_1536 e)

private theorem ec99905_8828_1_1928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_718 ec99905_8828_1_853) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1861 e (ec99905_8828_1_1429 e)

private theorem ec99905_8828_1_1932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1023 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_991 ec99905_8828_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_991 ec99905_8828_1_1023 Bool.false Bool.false (ec99905_8828_1_1919 e)

private theorem ec99905_8828_1_1940 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_811 ec99905_8828_1_773) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1690 e (ec99905_8828_1_1723 e ec_h0)

private theorem ec99905_8828_1_1943 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_693 ec99905_8828_1_1013) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1805 e (ec99905_8828_1_1601 e)

private theorem ec99905_8828_1_1945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_913 ec99905_8828_1_835) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1857 e (ec99905_8828_1_1500 e)

private theorem ec99905_8828_1_1955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_803 ec99905_8828_1_739) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1686 e (ec99905_8828_1_1822 e)

private theorem ec99905_8828_1_1970 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_910 ec99905_8828_1_822) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1868 e (ec99905_8828_1_1623 e)

private theorem ec99905_8828_1_1973 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1031 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1001 ec99905_8828_1_1031) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_1001 ec99905_8828_1_1031 Bool.false Bool.false (ec99905_8828_1_1970 e)

private theorem ec99905_8828_1_1980 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_866 ec99905_8828_1_762) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1873 e (ec99905_8828_1_1718 e ec_h0)

private theorem ec99905_8828_1_1982 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1010 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_981 ec99905_8828_1_1010) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1109 e ec99905_8828_1_981 ec99905_8828_1_1010 Bool.true Bool.true (ec99905_8828_1_1980 e ec_h0)

private theorem ec99905_8828_1_1983 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_965 ec99905_8828_1_1005) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1387 e (ec99905_8828_1_1945 e)

private theorem ec99905_8828_1_1987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1012 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1050 ec99905_8828_1_1012) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_1050 ec99905_8828_1_1012 Bool.false Bool.false (ec99905_8828_1_1983 e)

private theorem ec99905_8828_1_1988 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_911 ec99905_8828_1_953) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1713 e (ec99905_8828_1_1895 e ec_h0)

private theorem ec99905_8828_1_1989 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_747 ec99905_8828_1_947) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1632 e (ec99905_8828_1_1908 e)

private theorem ec99905_8828_1_1990 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_478 ec99905_8828_1_968) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1561 e (ec99905_8828_1_1928 e)

private theorem ec99905_8828_1_2004 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_939 ec99905_8828_1_879) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1809 e ec_h0 (ec99905_8828_1_1917 e ec_h0)

private theorem ec99905_8828_1_2006 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_793 ec99905_8828_1_960) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1741 e (ec99905_8828_1_1955 e)

private theorem ec99905_8828_1_2007 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_935 ec99905_8828_1_967) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1825 e (ec99905_8828_1_1940 e ec_h0)

private theorem ec99905_8828_1_2012 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_865 ec99905_8828_1_1032) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1885 e ec_h0 (ec99905_8828_1_1943 e)

private theorem ec99905_8828_1_2014 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1060 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_1057 ec99905_8828_1_1060) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1109 e ec99905_8828_1_1057 ec99905_8828_1_1060 Bool.true Bool.false (ec99905_8828_1_2012 e ec_h0)

private theorem ec99905_8828_1_2017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_807 ec99905_8828_1_1015) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1642 e ec_h0 (ec99905_8828_1_2004 e ec_h0)

private theorem ec99905_8828_1_2019 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1018 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1042 ec99905_8828_1_1018) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_1042 ec99905_8828_1_1018 Bool.true Bool.true (ec99905_8828_1_2017 e ec_h0)

private theorem ec99905_8828_1_2024 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_995 ec99905_8828_1_1003) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1906 e (ec99905_8828_1_1989 e)

private theorem ec99905_8828_1_2025 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_893 ec99905_8828_1_998) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1910 e ec_h0 (ec99905_8828_1_1990 e)

private theorem ec99905_8828_1_2026 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_991 ec99905_8828_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1932 e (ec99905_8828_1_1988 e ec_h0)

private theorem ec99905_8828_1_2027 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1093 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1037 ec99905_8828_1_1093) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_1037 ec99905_8828_1_1093 Bool.true Bool.false (ec99905_8828_1_2025 e ec_h0)

private theorem ec99905_8828_1_2028 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1058 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_1071 ec99905_8828_1_1058) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1109 e ec99905_8828_1_1071 ec99905_8828_1_1058 Bool.false Bool.true (ec99905_8828_1_2026 e ec_h0)

private theorem ec99905_8828_1_2032 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1001 ec99905_8828_1_1031) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1973 e (ec99905_8828_1_2007 e ec_h0)

private theorem ec99905_8828_1_2034 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1086 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1076 ec99905_8828_1_1086) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_1076 ec99905_8828_1_1086 Bool.false Bool.true (ec99905_8828_1_2032 e ec_h0)

private theorem ec99905_8828_1_2037 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1050 ec99905_8828_1_1012) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1987 e (ec99905_8828_1_2006 e)

private theorem ec99905_8828_1_2043 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_1057 ec99905_8828_1_1060) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_2014 e ec_h0 (ec99905_8828_1_2024 e)

private theorem ec99905_8828_1_2045 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1148 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1109 e ec99905_8828_1_1142 ec99905_8828_1_1148 Bool.true Bool.true (ec99905_8828_1_2043 e ec_h0)

private theorem ec99905_8828_1_2047 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1037 ec99905_8828_1_1093) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_2027 e ec_h0 (ec99905_8828_1_2037 e)

private theorem ec99905_8828_1_2049 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1193 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_1170 ec99905_8828_1_1193 Bool.true Bool.true (ec99905_8828_1_2047 e ec_h0)

private theorem ec99905_8828_1_2066 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) (Nat.add ec99905_8828_1_781 ec99905_8828_1_936) (ec99905_8828_1_925 e ec99905_8828_1_781 ec99905_8828_1_936 Bool.true Bool.true (ec99905_8828_1_925 e ec99905_8828_1_441 ec99905_8828_1_608 Bool.false Bool.true (ec99905_8828_1_922 e (ec99905_8828_1_346 e) (ec99905_8828_1_47 e) ec99905_8828_1_264 ec99905_8828_1_300 (ec99905_8828_1_917 e ec99905_8828_1_74 (ec99905_8828_1_346 e) (ec99905_8828_1_462 e) (ec99905_8828_1_1141 e)) (ec99905_8828_1_918 e ec99905_8828_1_152 (ec99905_8828_1_47 e) (ec99905_8828_1_791 e) (ec99905_8828_1_1048 e)) (ec99905_8828_1_55 (nat_lit 0) (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) (ec99905_8828_1_750 e ec_h0) (ec99905_8828_1_1699 e (ec99905_8828_1_2045 e ec_h0 (ec99905_8828_1_2028 e ec_h0 (ec99905_8828_1_1982 e ec_h0 (ec99905_8828_1_1109 e ec99905_8828_1_782 ec99905_8828_1_952 Bool.true Bool.true (ec99905_8828_1_1106 e ec99905_8828_1_769 Bool.true (nat_lit 2) (ec99905_8828_1_1527 e (ec99905_8828_1_2064_s841 e ec_h0 h))) (ec99905_8828_1_1109 e ec99905_8828_1_778 ec99905_8828_1_726 Bool.true Bool.true (ec99905_8828_1_1515 e (ec99905_8828_1_2065_s841 e ec_h0 h)) (ec99905_8828_1_1106 e ec99905_8828_1_721 Bool.true (nat_lit 15) (ec99905_8828_1_1691 e (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec99905_8828_1_255 e) ec99905_8828_1_94 (ec99905_8828_1_13 e) (ec99905_8828_1_283 e) (ec99905_8828_1_337 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_8828_1_255 e) (nat_lit 18) ec99905_8828_1_61 (ec99905_8828_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_8828_1_354 e) (ec99905_8828_1_255 e) (ec99905_8828_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_8828_1_255 e) ec99905_8828_1_61 (ec99905_8828_1_354 e) ec99905_8828_1_61 (ec99905_8828_1_354 e) (ec99905_8828_1_269 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_8828_1_354 e))) (ec99905_8828_1_269 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_8828_1_337 e)) (ec99905_8828_1_606 e ec_h0) (ec99905_8828_1_1840 e (ec99905_8828_1_2049 e ec_h0 (ec99905_8828_1_2034 e ec_h0 (ec99905_8828_1_2019 e ec_h0 (ec99905_8828_1_1815 e ec_h0 (ec99905_8828_1_1134 e ec99905_8828_1_819 ec99905_8828_1_817 Bool.true Bool.true (ec99905_8828_1_1135 e ec99905_8828_1_815 Bool.true (nat_lit 2) (ec99905_8828_1_1621 e (ec99905_8828_1_2064_s841 e ec_h0 h))) (ec99905_8828_1_1602 e (ec99905_8828_1_2065_s841 e ec_h0 h))))))))))))))))))) (ec99905_8828_1_925 e ec99905_8828_1_288 ec99905_8828_1_447 Bool.true Bool.false (ec99905_8828_1_923 e ec99905_8828_1_265 Bool.true (nat_lit 55340232221128654847) (ec99905_8828_1_921 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_239 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8828_1_916 e)) (ec99905_8828_1_918 e ec99905_8828_1_45 ec99905_8828_1_61 (ec99905_8828_1_374 e) (ec99905_8828_1_1189 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec99905_8828_1_923 e ec99905_8828_1_424 Bool.false (nat_lit 2) (ec99905_8828_1_927 e (ec99905_8828_1_252 e) (ec99905_8828_1_290 e) ec99905_8828_1_221 ec99905_8828_1_309 (ec99905_8828_1_917 e ec99905_8828_1_18 (ec99905_8828_1_252 e) (ec99905_8828_1_166 e) (ec99905_8828_1_1194 e)) (ec99905_8828_1_918 e ec99905_8828_1_168 (ec99905_8828_1_290 e) (ec99905_8828_1_831 e) (ec99905_8828_1_920 e)) (ec99905_8828_1_272 e))))) (ec99905_8828_1_1421 e ec_h0)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma toll_le {a : ℝ} (h : a ≤ e.cap) :
    e.toll a 1 ≤ e.quota / 10 := by
  unfold toll
  rw [joint_card]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h le_rfl) le_rfl) (by positivity))
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) (ec99905_8828_1_2066 e ec_h0)))

private theorem ec99905_9030_1_3 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec99905_9030_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9030_1_3 e ec_h0).2

private theorem ec99905_9030_1_9 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9030_1_8 e ec_h0).1

private theorem ec99905_9030_1_31 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_21 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LE.le Real Real.instLE (ec99905_9030_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_9030_1_21 e)

private theorem ec99905_9030_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9030_1_1 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9030_1_22 (ec99905_9030_1_1 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_9030_1_8 e ec_h0).2

private theorem ec99905_9030_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) ec99905_9030_1_14)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) ec99905_9030_1_14)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9030_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_21 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LE.le Real Real.instLE (ec99905_9030_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) ec99905_9030_1_14) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9030_1_31 e ec99905_9030_1_14 ((by decide +kernel))).2

private theorem ec99905_9030_1_45 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) ec99905_9030_1_18)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) ec99905_9030_1_18)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9030_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_21 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_21 e) → @LE.le Real Real.instLE (ec99905_9030_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9030_1_21 e) ec99905_9030_1_18) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9030_1_31 e ec99905_9030_1_18 ((by decide +kernel))).2

private theorem ec99905_9030_1_53 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9030_1_51)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9030_1_51)) ec99905_9030_1_51) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_9030_1_51

private theorem ec99905_9030_1_63 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9030_1_60 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9030_1_60 e))) (ec99905_9030_1_60 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_9030_1_60 e)

private theorem ec99905_9030_1_65 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9030_1_60 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9030_1_63 e).1

private theorem ec99905_9030_1_72 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_59 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_59 e) → @LT.lt Real Real.instLT (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9030_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9030_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_59 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_59 e) → @LE.le Real Real.instLE (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9030_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9030_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_59 e) → @LE.le Real Real.instLE (ec99905_9030_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LE.le Real Real.instLE (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_59 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_1 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_59 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_1 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)

private theorem ec99905_9030_1_73 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_61 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_61 e) → @LT.lt Real Real.instLT (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9030_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9030_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_61 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_61 e) → @LE.le Real Real.instLE (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9030_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9030_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_61 e) → @LE.le Real Real.instLE (ec99905_9030_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9030_1_1 e) → @LE.le Real Real.instLE (ec99905_9030_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_61 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_1 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_61 e) (ec99905_9030_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_61 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9030_1_1 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_9030_1_61 e) (ec99905_9030_1_1 e)

private theorem ec99905_9030_1_115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9030_1_21 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9030_1_64 e) (ec99905_9030_1_21 e) (ec99905_9030_1_65 e) (ec99905_9030_1_9 e ec_h0)

private theorem ec99905_9030_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_78 e) ec99905_9030_1_57) (ec99905_9030_1_78 e) Bool.false (nat_lit 1) (nat_lit 10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_9030_1_78 e) ec99905_9030_1_57 Bool.false (nat_lit 1) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec99905_9030_1_49 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 10)))

private theorem ec99905_9030_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_19 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e)

private theorem ec99905_9030_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e) ec99905_9030_1_19 (ec99905_9030_1_154 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e)

private theorem ec99905_9030_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_19 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e)

private theorem ec99905_9030_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9030_1_59 e) (ec99905_9030_1_1 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9030_1_72 e).1 ((ec99905_9030_1_45 e).1 (ec99905_9030_1_115 e ec_h0)) (ec99905_9030_1_43 e ec_h0)

private theorem ec99905_9030_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e) ec99905_9030_1_4 (ec99905_9030_1_127 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e) ec99905_9030_1_4 (ec99905_9030_1_78 e) (ec99905_9030_1_127 e) (ec99905_9030_1_160 e)

private theorem ec99905_9030_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_83 (ec99905_9030_1_221 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)

private theorem ec99905_9030_1_224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)

private theorem ec99905_9030_1_225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)

private theorem ec99905_9030_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5529824084718000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5529824084718000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)

private theorem ec99905_9030_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_9030_1_223 e)

private theorem ec99905_9030_1_237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) ec99905_9030_1_22 ec99905_9030_1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_9030_1_22) (Nat.mul n ec99905_9030_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_235 e ec99905_9030_1_22 ec99905_9030_1_87

private theorem ec99905_9030_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_82 (ec99905_9030_1_220 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_82 ec99905_9030_1_13 (ec99905_9030_1_220 e) (ec99905_9030_1_222 e)

private theorem ec99905_9030_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_79 (ec99905_9030_1_218 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_79 ec99905_9030_1_10 (ec99905_9030_1_218 e) (ec99905_9030_1_241 e)

private theorem ec99905_9030_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_76 (ec99905_9030_1_217 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_76 ec99905_9030_1_11 (ec99905_9030_1_217 e) (ec99905_9030_1_242 e)

private theorem ec99905_9030_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_75 (ec99905_9030_1_214 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_75 (ec99905_9030_1_123 e) (ec99905_9030_1_214 e) (ec99905_9030_1_243 e)

private theorem ec99905_9030_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_74 (ec99905_9030_1_213 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_74 (ec99905_9030_1_29 e) (ec99905_9030_1_213 e) (ec99905_9030_1_244 e)

private theorem ec99905_9030_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_29 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_74) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_74 (ec99905_9030_1_29 e) (ec99905_9030_1_213 e) (ec99905_9030_1_244 e)

private theorem ec99905_9030_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_71 (ec99905_9030_1_212 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_71 (ec99905_9030_1_69 e) (ec99905_9030_1_212 e) (ec99905_9030_1_245 e)

private theorem ec99905_9030_1_248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_69 e) ec99905_9030_1_128 → @Eq Real (ec99905_9030_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9030_1_29 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_132 ec99905_9030_1_128) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9030_1_29 e)) (ec99905_9030_1_69 e) ec99905_9030_1_132 ec99905_9030_1_128 (ec99905_9030_1_230 e (ec99905_9030_1_29 e) ec99905_9030_1_131 (nat_lit 10) (ec99905_9030_1_225 e ec99905_9030_1_74 (ec99905_9030_1_29 e) (ec99905_9030_1_213 e) (ec99905_9030_1_244 e)))

private theorem ec99905_9030_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_16 e)) ec99905_9030_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_69 e) (ec99905_9030_1_16 e))) (Nat.add ec99905_9030_1_129 ec99905_9030_1_113) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_231 e (ec99905_9030_1_69 e) (ec99905_9030_1_16 e) ec99905_9030_1_129 ec99905_9030_1_113 (ec99905_9030_1_225 e ec99905_9030_1_71 (ec99905_9030_1_69 e) (ec99905_9030_1_212 e) (ec99905_9030_1_245 e))

private theorem ec99905_9030_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_80 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_68 (ec99905_9030_1_80 e) (ec99905_9030_1_209 e) (ec99905_9030_1_247 e)

private theorem ec99905_9030_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_68 (ec99905_9030_1_209 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_68 (ec99905_9030_1_80 e) (ec99905_9030_1_209 e) (ec99905_9030_1_247 e)

private theorem ec99905_9030_1_252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_80 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_68 (ec99905_9030_1_80 e) (ec99905_9030_1_209 e) (ec99905_9030_1_247 e)

private theorem ec99905_9030_1_253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9030_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_139 ec99905_9030_1_137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_10) ec99905_9030_1_11 ec99905_9030_1_139 ec99905_9030_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_9030_1_223 e) ec99905_9030_1_10 ec99905_9030_1_139 (ec99905_9030_1_224 e ec99905_9030_1_79 ec99905_9030_1_10 (ec99905_9030_1_218 e) (ec99905_9030_1_241 e))) (ec99905_9030_1_224 e ec99905_9030_1_76 ec99905_9030_1_11 (ec99905_9030_1_217 e) (ec99905_9030_1_242 e))

private theorem ec99905_9030_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_139 ec99905_9030_1_137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_253 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 10))

private theorem ec99905_9030_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_11) ec99905_9030_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_80 e) ec99905_9030_1_11)) (Nat.add ec99905_9030_1_125 ec99905_9030_1_136) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_231 e (ec99905_9030_1_80 e) ec99905_9030_1_11 ec99905_9030_1_125 ec99905_9030_1_136 (ec99905_9030_1_252 e)

private theorem ec99905_9030_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_62 (ec99905_9030_1_207 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_62 (ec99905_9030_1_32 e) (ec99905_9030_1_207 e) (ec99905_9030_1_251 e)

private theorem ec99905_9030_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_32 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_62) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_62 (ec99905_9030_1_32 e) (ec99905_9030_1_207 e) (ec99905_9030_1_251 e)

private theorem ec99905_9030_1_258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_32 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_62) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_62 (ec99905_9030_1_32 e) (ec99905_9030_1_207 e) (ec99905_9030_1_251 e)

private theorem ec99905_9030_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_182) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_182 Bool.false (nat_lit 25599) (ec99905_9030_1_254 e)

private theorem ec99905_9030_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9030_1_32 e))) (Nat.mul (nat_lit 1000) ec99905_9030_1_120) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_230 e (ec99905_9030_1_32 e) ec99905_9030_1_120 (nat_lit 1000) (ec99905_9030_1_258 e)

private theorem ec99905_9030_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_56 (ec99905_9030_1_203 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_56 (ec99905_9030_1_66 e) (ec99905_9030_1_203 e) (ec99905_9030_1_256 e)

private theorem ec99905_9030_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_66 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_56 (ec99905_9030_1_66 e) (ec99905_9030_1_203 e) (ec99905_9030_1_256 e)

private theorem ec99905_9030_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_66 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_56 (ec99905_9030_1_66 e) (ec99905_9030_1_203 e) (ec99905_9030_1_256 e)

private theorem ec99905_9030_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_194 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_183 ec99905_9030_1_194) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_183 ec99905_9030_1_194 Bool.false Bool.false (ec99905_9030_1_259 e)

private theorem ec99905_9030_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_66 e) ec99905_9030_1_117 → @Eq Real (ec99905_9030_1_66 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9030_1_32 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_126 ec99905_9030_1_117) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9030_1_32 e)) (ec99905_9030_1_66 e) ec99905_9030_1_126 ec99905_9030_1_117 (ec99905_9030_1_260 e)

private theorem ec99905_9030_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9030_1_66 e))) (Nat.mul (nat_lit 65536) ec99905_9030_1_116) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_230 e (ec99905_9030_1_66 e) ec99905_9030_1_116 (nat_lit 65536) (ec99905_9030_1_263 e)

private theorem ec99905_9030_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_16 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_48 (ec99905_9030_1_16 e) (ec99905_9030_1_201 e) (ec99905_9030_1_261 e)

private theorem ec99905_9030_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_48 (ec99905_9030_1_201 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_48 (ec99905_9030_1_16 e) (ec99905_9030_1_201 e) (ec99905_9030_1_261 e)

private theorem ec99905_9030_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_16 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_48 (ec99905_9030_1_16 e) (ec99905_9030_1_201 e) (ec99905_9030_1_261 e)

private theorem ec99905_9030_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_60 e) ec99905_9030_1_30) ec99905_9030_1_152 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9030_1_66 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_60 e) ec99905_9030_1_30) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_122 ec99905_9030_1_152) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_229 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9030_1_66 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_60 e) ec99905_9030_1_30) ec99905_9030_1_122 ec99905_9030_1_152 (ec99905_9030_1_266 e)

private theorem ec99905_9030_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_46 (ec99905_9030_1_67 e) (ec99905_9030_1_199 e) (ec99905_9030_1_268 e)

private theorem ec99905_9030_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_67 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_46 (ec99905_9030_1_67 e) (ec99905_9030_1_199 e) (ec99905_9030_1_268 e)

private theorem ec99905_9030_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_46 (ec99905_9030_1_199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_46 (ec99905_9030_1_67 e) (ec99905_9030_1_199 e) (ec99905_9030_1_268 e)

private theorem ec99905_9030_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_16 e) ec99905_9030_1_114 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_67 e) (ec99905_9030_1_16 e)) (Nat.add ec99905_9030_1_111 ec99905_9030_1_114) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_228 e (ec99905_9030_1_67 e) (ec99905_9030_1_16 e) ec99905_9030_1_111 ec99905_9030_1_114 (ec99905_9030_1_271 e)

private theorem ec99905_9030_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_9030_1_29 e)) ec99905_9030_1_135 → @Eq Real (ec99905_9030_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_9030_1_29 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_112 ec99905_9030_1_135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_232 e (ec99905_9030_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_9030_1_29 e)) ec99905_9030_1_112 ec99905_9030_1_135 (ec99905_9030_1_272 e)

private theorem ec99905_9030_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_81 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_42 (ec99905_9030_1_81 e) (ec99905_9030_1_189 e) (ec99905_9030_1_273 e)

private theorem ec99905_9030_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_42 (ec99905_9030_1_189 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_42 (ec99905_9030_1_81 e) (ec99905_9030_1_189 e) (ec99905_9030_1_273 e)

private theorem ec99905_9030_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_81 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_42 (ec99905_9030_1_81 e) (ec99905_9030_1_189 e) (ec99905_9030_1_273 e)

private theorem ec99905_9030_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_80 e) ec99905_9030_1_11)) (Nat.add ec99905_9030_1_125 ec99905_9030_1_136) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_255 e (ec99905_9030_1_225 e ec99905_9030_1_76 ec99905_9030_1_11 (ec99905_9030_1_217 e) (ec99905_9030_1_242 e))

private theorem ec99905_9030_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_41 (ec99905_9030_1_181 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_41 (ec99905_9030_1_60 e) (ec99905_9030_1_181 e) (ec99905_9030_1_277 e)

private theorem ec99905_9030_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_60 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_41 (ec99905_9030_1_60 e) (ec99905_9030_1_181 e) (ec99905_9030_1_277 e)

private theorem ec99905_9030_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_60 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_41 (ec99905_9030_1_60 e) (ec99905_9030_1_181 e) (ec99905_9030_1_277 e)

private theorem ec99905_9030_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_67 e) (ec99905_9030_1_16 e)) ec99905_9030_1_164 → @Eq Real (ec99905_9030_1_81 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_67 e) (ec99905_9030_1_16 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_109 ec99905_9030_1_164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_232 e (ec99905_9030_1_81 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_67 e) (ec99905_9030_1_16 e)) ec99905_9030_1_109 ec99905_9030_1_164 (ec99905_9030_1_276 e)

private theorem ec99905_9030_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_123 e) ec99905_9030_1_134 → @Eq Real (ec99905_9030_1_123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_80 e) ec99905_9030_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_179 ec99905_9030_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_80 e) ec99905_9030_1_11) (ec99905_9030_1_123 e) ec99905_9030_1_179 ec99905_9030_1_134 (ec99905_9030_1_279 e)

private theorem ec99905_9030_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) ec99905_9030_1_30 ec99905_9030_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_60 e) ec99905_9030_1_30) (Nat.add ec99905_9030_1_107 ec99905_9030_1_88) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_228 e (ec99905_9030_1_60 e) ec99905_9030_1_30 ec99905_9030_1_107 ec99905_9030_1_88 (ec99905_9030_1_281 e)

private theorem ec99905_9030_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_37 ec99905_9030_1_157 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_37 (ec99905_9030_1_70 e) ec99905_9030_1_157 (ec99905_9030_1_280 e)

private theorem ec99905_9030_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9030_1_70 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_37 (ec99905_9030_1_70 e) ec99905_9030_1_157 (ec99905_9030_1_280 e)

private theorem ec99905_9030_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (ec99905_9030_1_70 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_37 (ec99905_9030_1_70 e) ec99905_9030_1_157 (ec99905_9030_1_280 e)

private theorem ec99905_9030_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_70 e) ec99905_9030_1_106 → @Eq Real (ec99905_9030_1_70 e) (ec99905_9030_1_60 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_108 ec99905_9030_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (ec99905_9030_1_60 e) (ec99905_9030_1_70 e) ec99905_9030_1_108 ec99905_9030_1_106 (ec99905_9030_1_282 e)

private theorem ec99905_9030_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) ec99905_9030_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_35) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_35 ec99905_9030_1_51 ec99905_9030_1_142 (ec99905_9030_1_286 e)

private theorem ec99905_9030_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_35) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_35 ec99905_9030_1_51 ec99905_9030_1_142 (ec99905_9030_1_286 e)

private theorem ec99905_9030_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_35 ec99905_9030_1_142 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_35 ec99905_9030_1_51 ec99905_9030_1_142 (ec99905_9030_1_286 e)

private theorem ec99905_9030_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_29 e) ec99905_9030_1_130 → @LE.le Real Real.instLE (ec99905_9030_1_70 e) (ec99905_9030_1_29 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_105 ec99905_9030_1_130) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_236 e (ec99905_9030_1_70 e) (ec99905_9030_1_29 e) ec99905_9030_1_105 ec99905_9030_1_130 (ec99905_9030_1_287 e)

private theorem ec99905_9030_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9030_1_29 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_132 ec99905_9030_1_128) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_248 e (ec99905_9030_1_224 e ec99905_9030_1_71 (ec99905_9030_1_69 e) (ec99905_9030_1_212 e) (ec99905_9030_1_245 e))

private theorem ec99905_9030_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_132 ec99905_9030_1_128) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_294 e (ec99905_9030_1_45 e).2.1

private theorem ec99905_9030_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_27 ec99905_9030_1_58 ec99905_9030_1_102 (ec99905_9030_1_292 e)

private theorem ec99905_9030_1_297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_27 ec99905_9030_1_102 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_27 ec99905_9030_1_58 ec99905_9030_1_102 (ec99905_9030_1_292 e)

private theorem ec99905_9030_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) ec99905_9030_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_27 ec99905_9030_1_58 ec99905_9030_1_102 (ec99905_9030_1_292 e)

private theorem ec99905_9030_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) ec99905_9030_1_58 ec99905_9030_1_98 → @Eq Real ec99905_9030_1_58 ec99905_9030_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_104 ec99905_9030_1_98) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e ec99905_9030_1_51 ec99905_9030_1_58 ec99905_9030_1_104 ec99905_9030_1_98 (ec99905_9030_1_291 e)

private theorem ec99905_9030_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_178) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_178 Bool.false (nat_lit 25599) (ec99905_9030_1_295 e)

private theorem ec99905_9030_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_15 ec99905_9030_1_54 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_15 ec99905_9030_1_55 ec99905_9030_1_54 (ec99905_9030_1_297 e)

private theorem ec99905_9030_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_15 ec99905_9030_1_55 ec99905_9030_1_54 (ec99905_9030_1_297 e)

private theorem ec99905_9030_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) ec99905_9030_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_15 ec99905_9030_1_55 ec99905_9030_1_54 (ec99905_9030_1_297 e)

private theorem ec99905_9030_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_32 e) ec99905_9030_1_121 → @LE.le Real Real.instLE ec99905_9030_1_58 (ec99905_9030_1_32 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_101 ec99905_9030_1_121) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_236 e ec99905_9030_1_58 (ec99905_9030_1_32 e) ec99905_9030_1_101 ec99905_9030_1_121 (ec99905_9030_1_296 e)

private theorem ec99905_9030_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 ec99905_9030_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e ec99905_9030_1_7 ec99905_9030_1_12 ec99905_9030_1_39 (ec99905_9030_1_301 e)

private theorem ec99905_9030_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) ec99905_9030_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 ec99905_9030_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e ec99905_9030_1_7 ec99905_9030_1_12 ec99905_9030_1_39 (ec99905_9030_1_301 e)

private theorem ec99905_9030_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) ec99905_9030_1_7 ec99905_9030_1_39 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_226 e ec99905_9030_1_7 ec99905_9030_1_12 ec99905_9030_1_39 (ec99905_9030_1_301 e)

private theorem ec99905_9030_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_55)) (Nat.mul (nat_lit 100) ec99905_9030_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_230 e ec99905_9030_1_55 ec99905_9030_1_96 (nat_lit 100) (ec99905_9030_1_302 e)

private theorem ec99905_9030_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9030_1_55) (Nat.mul (nat_lit 595) ec99905_9030_1_94) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_235 e ec99905_9030_1_55 ec99905_9030_1_94 (nat_lit 595) (ec99905_9030_1_303 e)

private theorem ec99905_9030_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9030_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_225 e (nat_lit 1) ec99905_9030_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5529824084718000)) (ec99905_9030_1_307 e)

private theorem ec99905_9030_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e)) ec99905_9030_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_224 e (nat_lit 1) ec99905_9030_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5529824084718000)) (ec99905_9030_1_307 e)

private theorem ec99905_9030_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9030_1_12)) (Nat.mul (nat_lit 256) ec99905_9030_1_92) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_230 e ec99905_9030_1_12 ec99905_9030_1_92 (nat_lit 256) (ec99905_9030_1_305 e)

private theorem ec99905_9030_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9030_1_22) ec99905_9030_1_89 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9030_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_99 ec99905_9030_1_89) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_229 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9030_1_22) ec99905_9030_1_99 ec99905_9030_1_89 (ec99905_9030_1_308 e)

private theorem ec99905_9030_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9030_1_22) (Nat.mul (nat_lit 1048576) ec99905_9030_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_237 e (nat_lit 1048576) (ec99905_9030_1_311 e)

private theorem ec99905_9030_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9030_1_22) (Nat.mul (nat_lit 70) ec99905_9030_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_237 e (nat_lit 70) (ec99905_9030_1_311 e)

private theorem ec99905_9030_1_316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_22)) (Nat.mul (nat_lit 100) ec99905_9030_1_86) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_230 e ec99905_9030_1_22 ec99905_9030_1_86 (nat_lit 100) (ec99905_9030_1_310 e)

private theorem ec99905_9030_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9030_1_55) ec99905_9030_1_100 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9030_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9030_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_95 ec99905_9030_1_100) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_236 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9030_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9030_1_55) ec99905_9030_1_95 ec99905_9030_1_100 (ec99905_9030_1_312 e)

private theorem ec99905_9030_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_9030_1_123 e) (ec99905_9030_1_81 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_133 ec99905_9030_1_110) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_229 e (ec99905_9030_1_123 e) (ec99905_9030_1_81 e) ec99905_9030_1_133 ec99905_9030_1_110 (ec99905_9030_1_225 e ec99905_9030_1_75 (ec99905_9030_1_123 e) (ec99905_9030_1_214 e) (ec99905_9030_1_243 e)) (ec99905_9030_1_278 e)

private theorem ec99905_9030_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9030_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add (nat_lit 0) ec99905_9030_1_87) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_229 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9030_1_22 (nat_lit 0) ec99905_9030_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_9030_1_223 e)) (ec99905_9030_1_311 e)

private theorem ec99905_9030_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add (nat_lit 0) ec99905_9030_1_87) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_319 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_9030_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9030_1_13 ec99905_9030_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_140 ec99905_9030_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_232 e ec99905_9030_1_13 ec99905_9030_1_55 ec99905_9030_1_140 ec99905_9030_1_94 (ec99905_9030_1_225 e ec99905_9030_1_82 ec99905_9030_1_13 (ec99905_9030_1_220 e) (ec99905_9030_1_222 e)) (ec99905_9030_1_303 e)

private theorem ec99905_9030_1_322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_140 ec99905_9030_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_321 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_9030_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) ec99905_9030_1_51 ec99905_9030_1_103 → @Eq Real ec99905_9030_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_90 ec99905_9030_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_22) ec99905_9030_1_51 ec99905_9030_1_90 ec99905_9030_1_103 (ec99905_9030_1_316 e)

private theorem ec99905_9030_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_69 e) (ec99905_9030_1_16 e))) (Nat.add ec99905_9030_1_129 ec99905_9030_1_113) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_249 e (ec99905_9030_1_267 e)

private theorem ec99905_9030_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_80 e) ec99905_9030_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_179 ec99905_9030_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_284 e (ec99905_9030_1_224 e ec99905_9030_1_75 (ec99905_9030_1_123 e) (ec99905_9030_1_214 e) (ec99905_9030_1_243 e))

private theorem ec99905_9030_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 1341962531575629)) ec99905_9030_1_91) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_91 Bool.true (nat_lit 1341962531575629) (ec99905_9030_1_320 e)

private theorem ec99905_9030_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_168 Bool.false (nat_lit 25599) (ec99905_9030_1_322 e)

private theorem ec99905_9030_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_9030_1_29 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_112 ec99905_9030_1_135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_275 e (ec99905_9030_1_235 e (ec99905_9030_1_29 e) ec99905_9030_1_130 (nat_lit 2) (ec99905_9030_1_246 e))

private theorem ec99905_9030_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_112 ec99905_9030_1_135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_328 e (ec99905_9030_1_44 e).2.1

private theorem ec99905_9030_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_179 ec99905_9030_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_325 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_9030_1_119 e) (ec99905_9030_1_78 e) Bool.false (nat_lit 1) (nat_lit 10) (ec99905_9030_1_144 e) ((by decide +kernel))).1 (ec99905_9030_1_166 e ec_h0))

private theorem ec99905_9030_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (ec99905_9030_1_80 e) ec99905_9030_1_124 → @Eq Real (ec99905_9030_1_80 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_69 e) (ec99905_9030_1_16 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_171 ec99905_9030_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_234 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_69 e) (ec99905_9030_1_16 e)) (ec99905_9030_1_80 e) ec99905_9030_1_171 ec99905_9030_1_124 (ec99905_9030_1_324 e)

private theorem ec99905_9030_1_332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9030_1_23 ec99905_9030_1_12) (Nat.add ec99905_9030_1_143 ec99905_9030_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_228 e ec99905_9030_1_23 ec99905_9030_1_12 ec99905_9030_1_143 ec99905_9030_1_93 (ec99905_9030_1_235 e ec99905_9030_1_13 ec99905_9030_1_141 (nat_lit 1) (ec99905_9030_1_224 e ec99905_9030_1_82 ec99905_9030_1_13 (ec99905_9030_1_220 e) (ec99905_9030_1_222 e))) (ec99905_9030_1_306 e)

private theorem ec99905_9030_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_174) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_174 Bool.false (nat_lit 25599) (ec99905_9030_1_329 e)

private theorem ec99905_9030_1_334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_197 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_170 ec99905_9030_1_197) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_170 ec99905_9030_1_197 Bool.false Bool.false (ec99905_9030_1_327 e)

private theorem ec99905_9030_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_196) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_227 e ec99905_9030_1_196 Bool.false (nat_lit 25599) (ec99905_9030_1_330 e ec_h0)

private theorem ec99905_9030_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_66 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9030_1_32 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_126 ec99905_9030_1_117) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_265 e (ec99905_9030_1_262 e)

private theorem ec99905_9030_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_126 ec99905_9030_1_117) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_336 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_9030_1_20 e) ec99905_9030_1_17 ((by decide +kernel))).2.2.1

private theorem ec99905_9030_1_338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_177 ec99905_9030_1_180) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_177 ec99905_9030_1_180 Bool.false Bool.false (ec99905_9030_1_333 e)

private theorem ec99905_9030_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_9030_1_70 e) (ec99905_9030_1_29 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_105 ec99905_9030_1_130) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_293 e (ec99905_9030_1_246 e)

private theorem ec99905_9030_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_105 ec99905_9030_1_130) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_339 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_9030_1_64 e) (ec99905_9030_1_21 e) (ec99905_9030_1_9 e ec_h0) (ec99905_9030_1_65 e))

private theorem ec99905_9030_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 13421772799)) ec99905_9030_1_173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_173 Bool.false (nat_lit 13421772799) (ec99905_9030_1_337 e)

private theorem ec99905_9030_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 204799)) ec99905_9030_1_165) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_227 e ec99905_9030_1_165 Bool.false (nat_lit 204799) (ec99905_9030_1_340 e ec_h0)

private theorem ec99905_9030_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_200 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_175 ec99905_9030_1_200) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_175 ec99905_9030_1_200 Bool.false Bool.false (ec99905_9030_1_341 e)

private theorem ec99905_9030_1_344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_185 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_169 ec99905_9030_1_185) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_233 e ec99905_9030_1_169 ec99905_9030_1_185 Bool.false Bool.true (ec99905_9030_1_342 e ec_h0)

private theorem ec99905_9030_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_67 e) (ec99905_9030_1_16 e)) (Nat.add ec99905_9030_1_111 ec99905_9030_1_114) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_274 e (ec99905_9030_1_269 e)

private theorem ec99905_9030_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9030_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9030_1_23 ec99905_9030_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_138 ec99905_9030_1_167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_232 e ec99905_9030_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9030_1_23 ec99905_9030_1_12) ec99905_9030_1_138 ec99905_9030_1_167 (ec99905_9030_1_225 e ec99905_9030_1_79 ec99905_9030_1_10 (ec99905_9030_1_218 e) (ec99905_9030_1_241 e)) (ec99905_9030_1_332 e)

private theorem ec99905_9030_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_138 ec99905_9030_1_167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_346 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec99905_9030_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_193 Bool.false (nat_lit 25599) (ec99905_9030_1_347 e)

private theorem ec99905_9030_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_9030_1_58 (ec99905_9030_1_32 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_101 ec99905_9030_1_121) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_304 e (ec99905_9030_1_257 e)

private theorem ec99905_9030_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_101 ec99905_9030_1_121) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_349 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_9030_1_52 (ec99905_9030_1_20 e) (ec99905_9030_1_3 e ec_h0).1 ec99905_9030_1_53.1)

private theorem ec99905_9030_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 13421772799999)) ec99905_9030_1_158) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_227 e ec99905_9030_1_158 Bool.false (nat_lit 13421772799999) (ec99905_9030_1_350 e ec_h0)

private theorem ec99905_9030_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_80 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_69 e) (ec99905_9030_1_16 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_171 ec99905_9030_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_331 e (ec99905_9030_1_250 e)

private theorem ec99905_9030_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_70 e) (ec99905_9030_1_60 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_108 ec99905_9030_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_289 e (ec99905_9030_1_288 e)

private theorem ec99905_9030_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_108 ec99905_9030_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_353 e (ec99905_9030_1_63 e).2

private theorem ec99905_9030_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_171 ec99905_9030_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_352 e ((ec99905_9030_1_72 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_9030_1_166 e ec_h0))

private theorem ec99905_9030_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 204799)) ec99905_9030_1_155) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_155 Bool.false (nat_lit 204799) (ec99905_9030_1_354 e)

private theorem ec99905_9030_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_190) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_227 e ec99905_9030_1_190 Bool.false (nat_lit 25599) (ec99905_9030_1_355 e ec_h0)

private theorem ec99905_9030_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_150 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_156 ec99905_9030_1_150) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_156 ec99905_9030_1_150 Bool.false Bool.false (ec99905_9030_1_356 e)

private theorem ec99905_9030_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_192 ec99905_9030_1_198) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_233 e ec99905_9030_1_192 ec99905_9030_1_198 Bool.false Bool.false (ec99905_9030_1_357 e ec_h0)

private theorem ec99905_9030_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9030_1_58 ec99905_9030_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_104 ec99905_9030_1_98) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_299 e (ec99905_9030_1_298 e)

private theorem ec99905_9030_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_104 ec99905_9030_1_98) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_360 e ec99905_9030_1_53.2

private theorem ec99905_9030_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 13421772799999)) ec99905_9030_1_151) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_151 Bool.false (nat_lit 13421772799999) (ec99905_9030_1_361 e)

private theorem ec99905_9030_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9030_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_60 e) ec99905_9030_1_30) (Nat.add ec99905_9030_1_107 ec99905_9030_1_88) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_285 e (ec99905_9030_1_314 e)

private theorem ec99905_9030_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9030_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_90 ec99905_9030_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_323 e (ec99905_9030_1_290 e)

private theorem ec99905_9030_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_90 ec99905_9030_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_364 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_9030_1_51 ec99905_9030_1_22 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))

private theorem ec99905_9030_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 13421772799999)) ec99905_9030_1_147) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_147 Bool.false (nat_lit 13421772799999) (ec99905_9030_1_365 e)

private theorem ec99905_9030_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_183 ec99905_9030_1_194) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_264 e (ec99905_9030_1_348 e)

private theorem ec99905_9030_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9030_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9030_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_95 ec99905_9030_1_100) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_317 e (ec99905_9030_1_309 e)

private theorem ec99905_9030_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_95 ec99905_9030_1_100) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_368 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_9030_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9030_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9030_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_99 ec99905_9030_1_89) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_313 e (ec99905_9030_1_315 e)

private theorem ec99905_9030_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_99 ec99905_9030_1_89) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_370 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_9030_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_9030_1_146) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_146 Bool.false (nat_lit 99) (ec99905_9030_1_369 e)

private theorem ec99905_9030_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_205 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_206 ec99905_9030_1_205) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_206 ec99905_9030_1_205 Bool.false Bool.false (ec99905_9030_1_367 e)

private theorem ec99905_9030_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 850)) ec99905_9030_1_145) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_145 Bool.true (nat_lit 850) (ec99905_9030_1_371 e)

private theorem ec99905_9030_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_163 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_149 ec99905_9030_1_163) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_149 ec99905_9030_1_163 Bool.false Bool.false (ec99905_9030_1_372 e)

private theorem ec99905_9030_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9030_1_81 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_67 e) (ec99905_9030_1_16 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_109 ec99905_9030_1_164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_283 e (ec99905_9030_1_345 e)

private theorem ec99905_9030_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_177 ec99905_9030_1_180) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_338 e (ec99905_9030_1_300 e)

private theorem ec99905_9030_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_109 ec99905_9030_1_164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_376 e ((ec99905_9030_1_73 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_9030_1_73 e).1 ((ec99905_9030_1_44 e).1 (ec99905_9030_1_115 e ec_h0)) (ec99905_9030_1_43 e ec_h0)))

private theorem ec99905_9030_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_153 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_148 ec99905_9030_1_153) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_148 ec99905_9030_1_153 Bool.true Bool.false (ec99905_9030_1_374 e)

private theorem ec99905_9030_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9030_1_186) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_227 e ec99905_9030_1_186 Bool.false (nat_lit 25599) (ec99905_9030_1_378 e ec_h0)

private theorem ec99905_9030_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_211 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_187 ec99905_9030_1_211) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_233 e ec99905_9030_1_187 ec99905_9030_1_211 Bool.false Bool.false (ec99905_9030_1_380 e ec_h0)

private theorem ec99905_9030_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9030_1_66 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9030_1_60 e) ec99905_9030_1_30) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_122 ec99905_9030_1_152) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_270 e (ec99905_9030_1_363 e)

private theorem ec99905_9030_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_122 ec99905_9030_1_152) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_382 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_9030_1_60 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_9030_1_20 e) ec99905_9030_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1)

private theorem ec99905_9030_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.mul (Nat.succ (nat_lit 204799)) ec99905_9030_1_184) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_227 e ec99905_9030_1_184 Bool.true (nat_lit 204799) (ec99905_9030_1_383 e)

private theorem ec99905_9030_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_192 ec99905_9030_1_198) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_359 e ec_h0 (ec99905_9030_1_335 e ec_h0)

private theorem ec99905_9030_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_175 ec99905_9030_1_200) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_343 e (ec99905_9030_1_377 e)

private theorem ec99905_9030_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_149 ec99905_9030_1_163) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_375 e (ec99905_9030_1_351 e ec_h0)

private theorem ec99905_9030_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_156 ec99905_9030_1_150) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_358 e (ec99905_9030_1_366 e)

private theorem ec99905_9030_1_389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_210 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_195 ec99905_9030_1_210) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_233 e ec99905_9030_1_195 ec99905_9030_1_210 Bool.false Bool.false (ec99905_9030_1_388 e)

private theorem ec99905_9030_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_169 ec99905_9030_1_185) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_344 e ec_h0 (ec99905_9030_1_384 e)

private theorem ec99905_9030_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_215 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_202 ec99905_9030_1_215) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_233 e ec99905_9030_1_202 ec99905_9030_1_215 Bool.true Bool.false (ec99905_9030_1_390 e ec_h0)

private theorem ec99905_9030_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_148 ec99905_9030_1_153) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_379 e (ec99905_9030_1_362 e)

private theorem ec99905_9030_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_170 ec99905_9030_1_197) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_334 e (ec99905_9030_1_387 e ec_h0)

private theorem ec99905_9030_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_187 ec99905_9030_1_211) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_381 e ec_h0 (ec99905_9030_1_385 e ec_h0)

private theorem ec99905_9030_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_206 ec99905_9030_1_205) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_373 e (ec99905_9030_1_393 e ec_h0)

private theorem ec99905_9030_1_396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) ec99905_9030_1_238 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_219 ec99905_9030_1_238) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_233 e ec99905_9030_1_219 ec99905_9030_1_238 Bool.false Bool.true (ec99905_9030_1_395 e ec_h0)

private theorem ec99905_9030_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_195 ec99905_9030_1_210) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9030_1_389 e (ec99905_9030_1_386 e)

private theorem ec99905_9030_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_202 ec99905_9030_1_215) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_391 e ec_h0 (ec99905_9030_1_394 e ec_h0)

private theorem ec99905_9030_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9030_1_223 e) (Nat.add ec99905_9030_1_219 ec99905_9030_1_238) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9030_1_396 e ec_h0 (ec99905_9030_1_398 e ec_h0)

private theorem ec99905_9030_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_9030_1_77 e) (ec99905_9030_1_118 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_9030_1_77 e) (ec99905_9030_1_118 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 5529824084718000) ec99905_9030_1_83 (ec99905_9030_1_221 e) (Nat.add ec99905_9030_1_239 ec99905_9030_1_240) (ec99905_9030_1_233 e ec99905_9030_1_239 ec99905_9030_1_240 Bool.true Bool.true (ec99905_9030_1_233 e ec99905_9030_1_208 ec99905_9030_1_216 Bool.true Bool.false (ec99905_9030_1_233 e ec99905_9030_1_188 ec99905_9030_1_191 Bool.true Bool.true (ec99905_9030_1_233 e ec99905_9030_1_176 ec99905_9030_1_97 Bool.true Bool.true (ec99905_9030_1_227 e ec99905_9030_1_172 Bool.true (nat_lit 25599) (ec99905_9030_1_318 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_9030_1_119 e) (ec99905_9030_1_77 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_9030_1_77 e) (ec99905_9030_1_118 e) h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 44) ec99905_9030_1_19 (ec99905_9030_1_154 e) (Nat.add ec99905_9030_1_38 ec99905_9030_1_50) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9030_1_119 e) (nat_lit 0) (ec99905_9030_1_25 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_9030_1_162 e)) (ec99905_9030_1_161 e (nat_lit 1) (ec99905_9030_1_119 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_9030_1_204 e)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_9030_1_162 e) ec99905_9030_1_38 ec99905_9030_1_50 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_9030_1_162 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9030_1_78 e) (nat_lit 0) ec99905_9030_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_9030_1_162 e)) (ec99905_9030_1_159 e ec99905_9030_1_4 (ec99905_9030_1_78 e) (ec99905_9030_1_127 e) (ec99905_9030_1_160 e)) (ec99905_9030_1_166 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_9030_1_162 e) (ec99905_9030_1_78 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9030_1_119 e)) ec99905_9030_1_36 ec99905_9030_1_34 (ec99905_9030_1_161 e ec99905_9030_1_4 (ec99905_9030_1_78 e) (ec99905_9030_1_127 e) (ec99905_9030_1_160 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_9030_1_162 e) (ec99905_9030_1_119 e) ec99905_9030_1_26 (nat_lit 10) (ec99905_9030_1_159 e (nat_lit 1) (ec99905_9030_1_119 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_9030_1_204 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_9030_1_119 e) (ec99905_9030_1_78 e) Bool.false (nat_lit 1) (nat_lit 9) (ec99905_9030_1_144 e)))))))) (ec99905_9030_1_326 e)) (ec99905_9030_1_392 e)) (ec99905_9030_1_397 e)) (ec99905_9030_1_399 e ec_h0)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma dye_le_s841_oai {a : ℝ} (h : a ≤ e.cap) :
    e.dye a ≤ e.quota := by
  have hb : e.bits ≤ e.quota / 10 := e.bit_size_s841.trans
    (by 
          exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_9030_1_77 e) (ec99905_9030_1_118 e)) (ec99905_9030_1_400 e ec_h0))))
  unfold dye; linarith [e.toll_le h, e.quota_pos]

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le_s841_oai
