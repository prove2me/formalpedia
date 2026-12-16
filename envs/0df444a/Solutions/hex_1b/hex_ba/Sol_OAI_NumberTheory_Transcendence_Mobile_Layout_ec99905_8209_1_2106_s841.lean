-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8209_1_2106_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:04:14.85559+00:00
-- url     : https://prove2.me/submissions/47214e6e-c86f-4f85-bf3d-df5946090249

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
import Definitions.hex_3c.hex_f0.Def_OAIQ841OZ015
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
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
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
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

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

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

theorem chargeInv (b : Bool) (m n : Nat) (p : ((1 : Nat).ble m && (1 : Nat).ble n) = true) :
    Priced b n m (-K b m n) := by
  refine ⟨(pos p).2, (pos p).1, ?_⟩
  simp [K, L_eq, Real.log_div (pos p).1.ne' (pos p).2.ne', Real.log_div (pos p).2.ne' (pos p).1.ne',
    ← neg_div]

theorem ratioLe (b sx sy : Bool) (x y : ℝ) (m n : Nat) (l : ℝ) (p : Priced b m n l)
    (hx : 0 < sgn sx x) (h : m * sgn sx x ≤ n * sgn sy y) : L b x + l ≤ L b y := by
  rw [add_comm, ← p.2.2, K, ← Lsign sx x, ← L_mul (div_pos p.1 p.2.1).ne' hx.ne', ← Lsign sy y]
  apply L_le (mul_pos (div_pos p.1 p.2.1) hx)
  rwa [div_mul_eq_mul_div, div_le_iff₀ p.2.1, mul_comm _ (n : ℝ)]

end Scale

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
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-! ## Rank losses -/

private theorem ec99905_8209_1_1 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0

private theorem ec99905_8209_1_85 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_8209_1_87 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec99905_8209_1_85 (nat_lit 64)

private theorem ec99905_8209_1_103 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_105 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_69) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec99905_8209_1_69 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 20) ec99905_8209_1_69

private theorem ec99905_8209_1_108 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_8209_1_56 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s ec99905_8209_1_56 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 20) ec99905_8209_1_69

private theorem ec99905_8209_1_115 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_124 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 20) ec99905_8209_1_69

private theorem ec99905_8209_1_126 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_134 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_69), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 s ec99905_8209_1_69 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20) ec99905_8209_1_69

private theorem ec99905_8209_1_144 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 20) ec99905_8209_1_69

private theorem ec99905_8209_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LE.le Real Real.instLE (ec99905_8209_1_98 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_8209_1_98 e)

private theorem ec99905_8209_1_185 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_140 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_196 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_140 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_206 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_208 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_8209_1_140 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_225 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_8209_1_162 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_8209_1_162 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_8209_1_162

private theorem ec99905_8209_1_231 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s ec99905_8209_1_140 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_304 :
    @LE.le Real Real.instLE ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec99905_8209_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_59)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LE.le Real Real.instLE (ec99905_8209_1_98 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_59) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_168 e ec99905_8209_1_59 ((by decide +kernel))).2

private theorem ec99905_8209_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_376 e).2.1

private theorem ec99905_8209_1_438 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8209_1_424)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_8209_1_424)) ec99905_8209_1_424) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_8209_1_424

private theorem ec99905_8209_1_443 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_8209_1_424)) ec99905_8209_1_424 :=
  ec99905_8209_1_438.2

private theorem ec99905_8209_1_444 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8209_1_424) :=
  ec99905_8209_1_438.1

private theorem ec99905_8209_1_625 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_8209_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec99905_8209_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_8209_1_411 ec99905_8209_1_86 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec99905_8209_1_635 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_8209_1_424) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_8209_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_8209_1_424 ec99905_8209_1_86 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec99905_8209_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8209_1_673 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8209_1_673 e))) (ec99905_8209_1_673 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_8209_1_673 e)

private theorem ec99905_8209_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8209_1_673 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_675 e).1

private theorem ec99905_8209_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8209_1_673 e))) (ec99905_8209_1_673 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_675 e).2

private theorem ec99905_8209_1_705 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662 ec99905_8209_1_56 ec99905_8209_1_662 :=
  ec99905_8209_1_112 ec99905_8209_1_662

private theorem ec99905_8209_1_708 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_56 d) :=
  ec99905_8209_1_115 ec99905_8209_1_662

private theorem ec99905_8209_1_710 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_56 d) :=
  ec99905_8209_1_126 ec99905_8209_1_662

private theorem ec99905_8209_1_720 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670

private theorem ec99905_8209_1_723 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 ec99905_8209_1_74 ec99905_8209_1_670 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670

private theorem ec99905_8209_1_726 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670

private theorem ec99905_8209_1_731 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8209_1_722 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8209_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_8209_1_722

private theorem ec99905_8209_1_736 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8209_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8209_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_8209_1_722

private theorem ec99905_8209_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8209_1_439) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_8209_1_439 (ec99905_8209_1_98 e) (ec99905_8209_1_1 e ec_h0) ec99905_8209_1_444

private theorem ec99905_8209_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_98 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_439 (ec99905_8209_1_98 e) ec99905_8209_1_444 (ec99905_8209_1_1 e ec_h0)

private theorem ec99905_8209_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_8209_1_678 e) ec99905_8209_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_678 e) ec99905_8209_1_411) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_8209_1_678 e) ec99905_8209_1_411

private theorem ec99905_8209_1_864 :
    @LE.le Real Real.instLE ec99905_8209_1_424 ec99905_8209_1_478 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_8209_1_478 ec99905_8209_1_424 ec99905_8209_1_443

private theorem ec99905_8209_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

private theorem ec99905_8209_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_123 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

private theorem ec99905_8209_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_123 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

private theorem ec99905_8209_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) ec99905_8209_1_123 (ec99905_8209_1_830 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

private theorem ec99905_8209_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_889 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_889 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_889 e)

private theorem ec99905_8209_1_1011 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_885 e) ec99905_8209_1_427) (ec99905_8209_1_885 e) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_8209_1_885 e) ec99905_8209_1_427 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 4))

private theorem ec99905_8209_1_1048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_207 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)

private theorem ec99905_8209_1_1049 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)

private theorem ec99905_8209_1_1052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) ec99905_8209_1_207 (ec99905_8209_1_987 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)

private theorem ec99905_8209_1_1053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_207 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)

private theorem ec99905_8209_1_1058 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8209_1_1056 e)

private theorem ec99905_8209_1_1059 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_1056 e)

private theorem ec99905_8209_1_1060 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_1056 e)

private theorem ec99905_8209_1_1063 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8209_1_1056 e)

private theorem ec99905_8209_1_1064 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8209_1_1056 e)

private theorem ec99905_8209_1_1065 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_1056 e)

private theorem ec99905_8209_1_1076 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8209_1_673 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec99905_8209_1_495 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_8209_1_673 e) (ec99905_8209_1_495 e) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_8209_1_149 (ec99905_8209_1_495 e) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2)))

private theorem ec99905_8209_1_1129 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662 ec99905_8209_1_22 ec99905_8209_1_288 :=
  ec99905_8209_1_103 ec99905_8209_1_662 ec99905_8209_1_22 ec99905_8209_1_411 ec99905_8209_1_288 ec99905_8209_1_705

private theorem ec99905_8209_1_1137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_678 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_8209_1_678 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_678 e) (ec99905_8209_1_681 e))

private theorem ec99905_8209_1_1139 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 ec99905_8209_1_45 ec99905_8209_1_250 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 ec99905_8209_1_45 ec99905_8209_1_446 ec99905_8209_1_250 ec99905_8209_1_723

private theorem ec99905_8209_1_1186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) ec99905_8209_1_140 (ec99905_8209_1_1167 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_231 (ec99905_8209_1_1167 e)

private theorem ec99905_8209_1_1188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_206 (ec99905_8209_1_1167 e)

private theorem ec99905_8209_1_1191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_140 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_185 (ec99905_8209_1_1167 e)

private theorem ec99905_8209_1_1192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_140 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_196 (ec99905_8209_1_1167 e)

private theorem ec99905_8209_1_1195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1194 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1194 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1194 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_1194 e)

private theorem ec99905_8209_1_1198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1194 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8209_1_1194 e)

private theorem ec99905_8209_1_1239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 (ec99905_8209_1_1230 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 (ec99905_8209_1_1230 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_69 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_113 (ec99905_8209_1_1230 e)

private theorem ec99905_8209_1_1240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 (ec99905_8209_1_1230 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 (ec99905_8209_1_1230 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_69 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_144 (ec99905_8209_1_1230 e)

private theorem ec99905_8209_1_1242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 (ec99905_8209_1_1230 e) ec99905_8209_1_69 (ec99905_8209_1_1230 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_134 (ec99905_8209_1_1230 e)

private theorem ec99905_8209_1_1255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) ec99905_8209_1_66 (ec99905_8209_1_689 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_880 e ec99905_8209_1_66 (ec99905_8209_1_152 e) (ec99905_8209_1_689 e) (ec99905_8209_1_892 e)

private theorem ec99905_8209_1_1356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8209_1_1016 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) (ec99905_8209_1_885 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_8209_1_1016 e) (ec99905_8209_1_885 e) Bool.false (nat_lit 4) (nat_lit 0) (ec99905_8209_1_1011 e)

private theorem ec99905_8209_1_1361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_8209_1_162 (ec99905_8209_1_152 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_225 ec99905_8209_1_478 (ec99905_8209_1_152 e) (ec99905_8209_1_225 ec99905_8209_1_424 ec99905_8209_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_8209_1_424 ec99905_8209_1_162 ec99905_8209_1_635) ec99905_8209_1_864) (ec99905_8209_1_795 e ec_h0)

private theorem ec99905_8209_1_1380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) ec99905_8209_1_116 (ec99905_8209_1_824 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1049 e ec99905_8209_1_116 ec99905_8209_1_446 (ec99905_8209_1_824 e) (ec99905_8209_1_1052 e)

private theorem ec99905_8209_1_1385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) ec99905_8209_1_7 (ec99905_8209_1_620 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_880 e ec99905_8209_1_7 ec99905_8209_1_86 (ec99905_8209_1_620 e) (ec99905_8209_1_1255 e)

private theorem ec99905_8209_1_1415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_379 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)

private theorem ec99905_8209_1_1416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_379 (ec99905_8209_1_1411 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)

private theorem ec99905_8209_1_1417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_379 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)

private theorem ec99905_8209_1_1420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)

private theorem ec99905_8209_1_1421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) ec99905_8209_1_55 (ec99905_8209_1_693 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1049 e ec99905_8209_1_55 ec99905_8209_1_151 (ec99905_8209_1_693 e) (ec99905_8209_1_1380 e)

private theorem ec99905_8209_1_1433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) ec99905_8209_1_56 (ec99905_8209_1_1038 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1188 e ec99905_8209_1_56 (ec99905_8209_1_678 e) (ec99905_8209_1_1038 e) (ec99905_8209_1_1186 e)

private theorem ec99905_8209_1_1437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) ec99905_8209_1_86 ec99905_8209_1_414 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8209_1_86) (Nat.mul n ec99905_8209_1_414) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1421 e ec99905_8209_1_86 ec99905_8209_1_414

private theorem ec99905_8209_1_1439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (ec99905_8209_1_678 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_678 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8209_1_1418 e) (ec99905_8209_1_678 e)

private theorem ec99905_8209_1_1449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 (ec99905_8209_1_1230 e) ec99905_8209_1_27 (ec99905_8209_1_920 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_124 (ec99905_8209_1_1230 e) ec99905_8209_1_27 (ec99905_8209_1_1016 e) (ec99905_8209_1_920 e) (ec99905_8209_1_1242 e)

private theorem ec99905_8209_1_1455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) ec99905_8209_1_4 (ec99905_8209_1_622 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1049 e ec99905_8209_1_4 ec99905_8209_1_86 (ec99905_8209_1_622 e) (ec99905_8209_1_1429 e)

private theorem ec99905_8209_1_1456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_207 ec99905_8209_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1053 e ec99905_8209_1_4 ec99905_8209_1_86 (ec99905_8209_1_622 e) (ec99905_8209_1_1429 e)

private theorem ec99905_8209_1_1468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) ec99905_8209_1_22 (ec99905_8209_1_921 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1188 e ec99905_8209_1_22 ec99905_8209_1_411 (ec99905_8209_1_921 e) (ec99905_8209_1_1433 e)

private theorem ec99905_8209_1_1494 :
    @LT.lt Real Real.instLT ec99905_8209_1_515 ec99905_8209_1_174 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 (Nat.add ec99905_8209_1_266 ec99905_8209_1_223) ec99905_8209_1_515 ec99905_8209_1_174 (Nat.mul (nat_lit 10) ec99905_8209_1_191) (Nat.mul (nat_lit 7) ec99905_8209_1_128) (ec99905_8209_1_731 ec99905_8209_1_446 ec99905_8209_1_191 (nat_lit 10) (ec99905_8209_1_726 ec99905_8209_1_45 ec99905_8209_1_446 ec99905_8209_1_250 ec99905_8209_1_723)) (ec99905_8209_1_736 ec99905_8209_1_86 ec99905_8209_1_128 (nat_lit 7) (ec99905_8209_1_720 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8209_1_1139)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_8209_1_722 ec99905_8209_1_484 ec99905_8209_1_165 ec99905_8209_1_266 ec99905_8209_1_223 (ec99905_8209_1_736 ec99905_8209_1_446 ec99905_8209_1_199 (nat_lit 100) (ec99905_8209_1_720 ec99905_8209_1_45 ec99905_8209_1_446 ec99905_8209_1_250 ec99905_8209_1_723)) (ec99905_8209_1_731 ec99905_8209_1_86 ec99905_8209_1_131 (nat_lit 70) (ec99905_8209_1_726 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8209_1_1139)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec99905_8209_1_1501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_354 (ec99905_8209_1_1402 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_354 (ec99905_8209_1_495 e) (ec99905_8209_1_1402 e) (ec99905_8209_1_1416 e)

private theorem ec99905_8209_1_1553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_307 (ec99905_8209_1_1393 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_307 (ec99905_8209_1_673 e) (ec99905_8209_1_1393 e) (ec99905_8209_1_1501 e)

private theorem ec99905_8209_1_1563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_840 (ec99905_8209_1_1557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_259 (ec99905_8209_1_1358 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_259 (ec99905_8209_1_694 e) (ec99905_8209_1_1358 e) (ec99905_8209_1_1553 e)

private theorem ec99905_8209_1_1588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_8209_1_175 (ec99905_8209_1_563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) (Nat.add ec99905_8209_1_618 ec99905_8209_1_564) ec99905_8209_1_175 (ec99905_8209_1_563 e) (Nat.mul (nat_lit 200) ec99905_8209_1_263) (ec99905_8209_1_176 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8209_1_889 e) ec99905_8209_1_86 ec99905_8209_1_263 (nat_lit 200) (ec99905_8209_1_887 e ec99905_8209_1_7 ec99905_8209_1_86 (ec99905_8209_1_620 e) (ec99905_8209_1_1255 e))) (ec99905_8209_1_886 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec99905_8209_1_1385 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_889 e) ec99905_8209_1_618 ec99905_8209_1_564 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_889 e) ec99905_8209_1_588 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8209_1_889 e) ec99905_8209_1_162 (ec99905_8209_1_152 e) ec99905_8209_1_305 ec99905_8209_1_317 (ec99905_8209_1_894 e ec99905_8209_1_86 ec99905_8209_1_256 (nat_lit 100) (ec99905_8209_1_886 e ec99905_8209_1_7 ec99905_8209_1_86 (ec99905_8209_1_620 e) (ec99905_8209_1_1255 e))) (ec99905_8209_1_887 e ec99905_8209_1_66 (ec99905_8209_1_152 e) (ec99905_8209_1_689 e) (ec99905_8209_1_892 e)) (ec99905_8209_1_1361 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8209_1_889 e) (ec99905_8209_1_233 e) (ec99905_8209_1_563 e) ec99905_8209_1_347 ec99905_8209_1_203 (ec99905_8209_1_894 e (ec99905_8209_1_152 e) ec99905_8209_1_332 (nat_lit 2) (ec99905_8209_1_886 e ec99905_8209_1_66 (ec99905_8209_1_152 e) (ec99905_8209_1_689 e) (ec99905_8209_1_892 e))) (ec99905_8209_1_887 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec99905_8209_1_1385 e)) (ec99905_8209_1_402 e)))

private theorem ec99905_8209_1_1594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_188 (ec99905_8209_1_1203 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_188 (ec99905_8209_1_1016 e) (ec99905_8209_1_1203 e) (ec99905_8209_1_1586 e)

private theorem ec99905_8209_1_1596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_139 (ec99905_8209_1_1096 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_139 (ec99905_8209_1_678 e) (ec99905_8209_1_1096 e) (ec99905_8209_1_1594 e)

private theorem ec99905_8209_1_1597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)) (ec99905_8209_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_379 ec99905_8209_1_139) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1415 e ec99905_8209_1_139 (ec99905_8209_1_678 e) (ec99905_8209_1_1096 e) (ec99905_8209_1_1594 e)

private theorem ec99905_8209_1_1599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_70 (ec99905_8209_1_967 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_70 ec99905_8209_1_411 (ec99905_8209_1_967 e) (ec99905_8209_1_1596 e)

private theorem ec99905_8209_1_1600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_33 ec99905_8209_1_267 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_33 (ec99905_8209_1_885 e) ec99905_8209_1_267 (ec99905_8209_1_1599 e)

private theorem ec99905_8209_1_1602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_379 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1415 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033398698040)) (ec99905_8209_1_1600 e)

private theorem ec99905_8209_1_1603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_819 (ec99905_8209_1_1552 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_819 (ec99905_8209_1_495 e) (ec99905_8209_1_1552 e) (ec99905_8209_1_1565 e)

private theorem ec99905_8209_1_1604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_885 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_208 (ec99905_8209_1_1167 e) (Nat.add ec99905_8209_1_359 ec99905_8209_1_758) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_885 e) (nat_lit 0) ec99905_8209_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_8209_1_1194 e)) (ec99905_8209_1_1191 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_8209_1_1468 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_8209_1_1195 e ec99905_8209_1_359 ec99905_8209_1_758 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8209_1_1194 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_678 e) (nat_lit 0) ec99905_8209_1_328 (ec99905_8209_1_1198 e) (ec99905_8209_1_1192 e ec99905_8209_1_56 (ec99905_8209_1_678 e) (ec99905_8209_1_1038 e) (ec99905_8209_1_1186 e)) (ec99905_8209_1_681 e)) (ec99905_8209_1_1195 e ec99905_8209_1_336 ec99905_8209_1_656 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8209_1_1194 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_411 (nat_lit 0) ec99905_8209_1_287 (ec99905_8209_1_1198 e) (ec99905_8209_1_1192 e ec99905_8209_1_22 ec99905_8209_1_411 (ec99905_8209_1_921 e) (ec99905_8209_1_1433 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_411 (ec99905_8209_1_108 ec99905_8209_1_662 (Nat.add ec99905_8209_1_300 ec99905_8209_1_413) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_411 (nat_lit 0) ec99905_8209_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec99905_8209_1_707) (ec99905_8209_1_710 ec99905_8209_1_22 ec99905_8209_1_411 ec99905_8209_1_288 ec99905_8209_1_705) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_8209_1_707 ec99905_8209_1_300 ec99905_8209_1_413 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_8209_1_707 ec99905_8209_1_190 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_8209_1_707 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec99905_8209_1_707) (ec99905_8209_1_708 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec99905_8209_1_1129) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec99905_8209_1_707 ec99905_8209_1_163 ec99905_8209_1_411 ec99905_8209_1_202 ec99905_8209_1_180 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_8209_1_707 ec99905_8209_1_86 ec99905_8209_1_129 (nat_lit 2) (ec99905_8209_1_710 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec99905_8209_1_1129)) (ec99905_8209_1_708 ec99905_8209_1_22 ec99905_8209_1_411 ec99905_8209_1_288 ec99905_8209_1_705) ec99905_8209_1_625))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8209_1_1194 e) (ec99905_8209_1_850 e) (ec99905_8209_1_885 e) ec99905_8209_1_536 ec99905_8209_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_8209_1_1194 e) (ec99905_8209_1_678 e) ec99905_8209_1_411 ec99905_8209_1_340 ec99905_8209_1_252 (ec99905_8209_1_1191 e ec99905_8209_1_56 (ec99905_8209_1_678 e) (ec99905_8209_1_1038 e) (ec99905_8209_1_1186 e)) (ec99905_8209_1_1191 e ec99905_8209_1_22 ec99905_8209_1_411 (ec99905_8209_1_921 e) (ec99905_8209_1_1433 e))) (ec99905_8209_1_1192 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_8209_1_1468 e)) (ec99905_8209_1_851 e))))

private theorem ec99905_8209_1_1610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_678 e) ec99905_8209_1_160) (Nat.add ec99905_8209_1_565 ec99905_8209_1_463) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1439 e ec99905_8209_1_160 ec99905_8209_1_565 ec99905_8209_1_463 (ec99905_8209_1_1597 e) (ec99905_8209_1_1437 e (nat_lit 1048576) (ec99905_8209_1_1602 e))

private theorem ec99905_8209_1_1613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_809 (ec99905_8209_1_1551 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_809 (ec99905_8209_1_673 e) (ec99905_8209_1_1551 e) (ec99905_8209_1_1603 e)

private theorem ec99905_8209_1_1617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8209_1_411 ec99905_8209_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_502 ec99905_8209_1_448) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1425 e ec99905_8209_1_411 ec99905_8209_1_163 ec99905_8209_1_502 ec99905_8209_1_448 (ec99905_8209_1_1417 e ec99905_8209_1_70 ec99905_8209_1_411 (ec99905_8209_1_967 e) (ec99905_8209_1_1596 e)) (ec99905_8209_1_1437 e (nat_lit 2) (ec99905_8209_1_1602 e))

private theorem ec99905_8209_1_1618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_502 ec99905_8209_1_448) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1617 e ec99905_8209_1_625

private theorem ec99905_8209_1_1620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1238 e) (Nat.add ec99905_8209_1_299 ec99905_8209_1_433) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_1238 e) ec99905_8209_1_299 ec99905_8209_1_433 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_1238 e) ec99905_8209_1_217 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8209_1_1238 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_885 e) (nat_lit 0) ec99905_8209_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8209_1_1238 e)) (ec99905_8209_1_1240 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec99905_8209_1_1449 e)) (ec99905_8209_1_1604 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8209_1_1238 e) (ec99905_8209_1_898 e) (ec99905_8209_1_1016 e) ec99905_8209_1_227 ec99905_8209_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_1238 e) (ec99905_8209_1_885 e) ec99905_8209_1_120 (nat_lit 4) (ec99905_8209_1_1239 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec99905_8209_1_1449 e))) (ec99905_8209_1_1240 e ec99905_8209_1_27 (ec99905_8209_1_1016 e) (ec99905_8209_1_920 e) (ec99905_8209_1_1242 e)) (ec99905_8209_1_1356 e))

private theorem ec99905_8209_1_1624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_640 (ec99905_8209_1_563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) (Nat.add ec99905_8209_1_849 ec99905_8209_1_767) ec99905_8209_1_640 (ec99905_8209_1_563 e) (Nat.add ec99905_8209_1_362 ec99905_8209_1_434) (ec99905_8209_1_235 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8209_1_1056 e) ec99905_8209_1_151 ec99905_8209_1_505 ec99905_8209_1_362 ec99905_8209_1_434 (ec99905_8209_1_1053 e ec99905_8209_1_55 ec99905_8209_1_151 (ec99905_8209_1_693 e) (ec99905_8209_1_1380 e)) (ec99905_8209_1_1064 e ec99905_8209_1_446 ec99905_8209_1_380 (nat_lit 64) (ec99905_8209_1_1053 e ec99905_8209_1_116 ec99905_8209_1_446 (ec99905_8209_1_824 e) (ec99905_8209_1_1052 e)))) (ec99905_8209_1_1048 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec99905_8209_1_1455 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_8209_1_1065 e ec99905_8209_1_849 ec99905_8209_1_767 Bool.true Bool.true (ec99905_8209_1_1065 e ec99905_8209_1_440 ec99905_8209_1_674 Bool.false Bool.true (ec99905_8209_1_1060 e ec99905_8209_1_391 Bool.false (nat_lit 9) (ec99905_8209_1_1063 e ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_346 (nat_lit 0) (ec99905_8209_1_1048 e ec99905_8209_1_55 ec99905_8209_1_151 (ec99905_8209_1_693 e) (ec99905_8209_1_1380 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_8209_1_1056 e)) ec99905_8209_1_304)) (ec99905_8209_1_1060 e ec99905_8209_1_661 Bool.true (nat_lit 63) (ec99905_8209_1_1058 e ec99905_8209_1_515 ec99905_8209_1_174 ec99905_8209_1_417 ec99905_8209_1_364 (ec99905_8209_1_1059 e ec99905_8209_1_446 ec99905_8209_1_390 (nat_lit 10) (ec99905_8209_1_1048 e ec99905_8209_1_116 ec99905_8209_1_446 (ec99905_8209_1_824 e) (ec99905_8209_1_1052 e))) (ec99905_8209_1_1064 e ec99905_8209_1_86 ec99905_8209_1_337 (nat_lit 7) (ec99905_8209_1_1456 e)) ec99905_8209_1_1494))) (ec99905_8209_1_1065 e ec99905_8209_1_621 ec99905_8209_1_407 Bool.false Bool.true (ec99905_8209_1_1060 e ec99905_8209_1_583 Bool.false (nat_lit 9) (ec99905_8209_1_1063 e ec99905_8209_1_175 (ec99905_8209_1_563 e) ec99905_8209_1_361 ec99905_8209_1_248 (ec99905_8209_1_1059 e ec99905_8209_1_86 ec99905_8209_1_308 (nat_lit 200) (ec99905_8209_1_1048 e ec99905_8209_1_4 ec99905_8209_1_86 (ec99905_8209_1_622 e) (ec99905_8209_1_1429 e))) (ec99905_8209_1_1053 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec99905_8209_1_1455 e)) (ec99905_8209_1_1588 e ec_h0))) (ec99905_8209_1_1060 e ec99905_8209_1_350 Bool.true (nat_lit 1551) (ec99905_8209_1_1058 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8209_1_1056 e)) (ec99905_8209_1_1456 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_8209_1_1626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_495 e) ec99905_8209_1_154 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_495 e) ec99905_8209_1_154) (ec99905_8209_1_563 e) ec99905_8209_1_640 (ec99905_8209_1_87 (ec99905_8209_1_495 e) ec99905_8209_1_86 ((ec99905_8209_1_376 e).1 (ec99905_8209_1_796 e ec_h0))) (ec99905_8209_1_1624 e ec_h0)

private theorem ec99905_8209_1_1627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_154 (ec99905_8209_1_495 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_8209_1_495 e) ec99905_8209_1_154 (ec99905_8209_1_1626 e ec_h0)

private theorem ec99905_8209_1_1629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8209_1_732) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1423 e ec99905_8209_1_732 Bool.false (nat_lit 3) (ec99905_8209_1_1618 e)

private theorem ec99905_8209_1_1633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) ec99905_8209_1_786 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_749 ec99905_8209_1_786) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1424 e ec99905_8209_1_749 ec99905_8209_1_786 Bool.false Bool.false (ec99905_8209_1_1629 e)

private theorem ec99905_8209_1_1634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_1016 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_105 (ec99905_8209_1_1230 e) ec99905_8209_1_641 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_1016 e) (nat_lit 0) ec99905_8209_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_8209_1_1238 e)) (ec99905_8209_1_1239 e ec99905_8209_1_27 (ec99905_8209_1_1016 e) (ec99905_8209_1_920 e) (ec99905_8209_1_1242 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_8209_1_1620 e)

private theorem ec99905_8209_1_1636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_8209_1_1016 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 5)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_8209_1_678 e))) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1016 e)) ec99905_8209_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_678 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.ratioLe Bool.false Bool.false Bool.false (ec99905_8209_1_1016 e) (ec99905_8209_1_678 e) (nat_lit 1) (nat_lit 5) ec99905_8209_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.chargeInv Bool.false (nat_lit 5) (nat_lit 1) ((by decide +kernel))) (ec99905_8209_1_1634 e)

private theorem ec99905_8209_1_1647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8209_1_715 e) (ec99905_8209_1_756 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_630 ec99905_8209_1_743) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1426 e (ec99905_8209_1_715 e) (ec99905_8209_1_756 e) ec99905_8209_1_630 ec99905_8209_1_743 (ec99905_8209_1_1427 e (ec99905_8209_1_694 e) ec99905_8209_1_609 (nat_lit 65536) (ec99905_8209_1_1417 e ec99905_8209_1_259 (ec99905_8209_1_694 e) (ec99905_8209_1_1358 e) (ec99905_8209_1_1553 e))) (ec99905_8209_1_1610 e)

private theorem ec99905_8209_1_1649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_630 ec99905_8209_1_743) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1647 e (ec99905_8209_1_1137 e)

private theorem ec99905_8209_1_1651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_694 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_789) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_789 (ec99905_8209_1_694 e) (ec99905_8209_1_1530 e) (ec99905_8209_1_1613 e)

private theorem ec99905_8209_1_1653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_789 (ec99905_8209_1_1530 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_789 (ec99905_8209_1_694 e) (ec99905_8209_1_1530 e) (ec99905_8209_1_1613 e)

private theorem ec99905_8209_1_1655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_885 e) (ec99905_8209_1_850 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_462 ec99905_8209_1_760) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1425 e (ec99905_8209_1_885 e) (ec99905_8209_1_850 e) ec99905_8209_1_462 ec99905_8209_1_760 (ec99905_8209_1_1417 e ec99905_8209_1_33 (ec99905_8209_1_885 e) ec99905_8209_1_267 (ec99905_8209_1_1599 e)) (ec99905_8209_1_1439 e ec99905_8209_1_411 ec99905_8209_1_565 ec99905_8209_1_496 (ec99905_8209_1_1597 e) (ec99905_8209_1_1415 e ec99905_8209_1_70 ec99905_8209_1_411 (ec99905_8209_1_967 e) (ec99905_8209_1_1596 e)))

private theorem ec99905_8209_1_1656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_462 ec99905_8209_1_760) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1655 e (ec99905_8209_1_851 e)

private theorem ec99905_8209_1_1657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) ec99905_8209_1_518 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_956 ec99905_8209_1_518) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1424 e ec99905_8209_1_956 ec99905_8209_1_518 Bool.true Bool.true (ec99905_8209_1_1649 e)

private theorem ec99905_8209_1_1658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8209_1_925) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1423 e ec99905_8209_1_925 Bool.false (nat_lit 3) (ec99905_8209_1_1656 e)

private theorem ec99905_8209_1_1663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) ec99905_8209_1_875 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_939 ec99905_8209_1_875) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1424 e ec99905_8209_1_939 ec99905_8209_1_875 Bool.false Bool.false (ec99905_8209_1_1658 e)

private theorem ec99905_8209_1_1673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_772 (ec99905_8209_1_1528 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_772 ec99905_8209_1_50 (ec99905_8209_1_1528 e) (ec99905_8209_1_1653 e)

private theorem ec99905_8209_1_1678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_467 ec99905_8209_1_642) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1426 e ec99905_8209_1_154 (ec99905_8209_1_495 e) ec99905_8209_1_467 ec99905_8209_1_642 (ec99905_8209_1_1427 e ec99905_8209_1_86 ec99905_8209_1_421 (nat_lit 18446744073709551616) (ec99905_8209_1_1417 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033398698040)) (ec99905_8209_1_1600 e))) (ec99905_8209_1_1415 e ec99905_8209_1_354 (ec99905_8209_1_495 e) (ec99905_8209_1_1402 e) (ec99905_8209_1_1416 e)) (ec99905_8209_1_1627 e ec_h0)

private theorem ec99905_8209_1_1680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.mul (Nat.succ (nat_lit 131071)) ec99905_8209_1_823) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1423 e ec99905_8209_1_823 Bool.true (nat_lit 131071) (ec99905_8209_1_1678 e ec_h0)

private theorem ec99905_8209_1_1688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_939 ec99905_8209_1_875) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1663 e (ec99905_8209_1_1423 e ec99905_8209_1_860 Bool.false (nat_lit 65535) (ec99905_8209_1_1422 e (ec99905_8209_1_673 e) (ec99905_8209_1_694 e) ec99905_8209_1_628 ec99905_8209_1_599 (ec99905_8209_1_1417 e ec99905_8209_1_307 (ec99905_8209_1_673 e) (ec99905_8209_1_1393 e) (ec99905_8209_1_1501 e)) (ec99905_8209_1_1415 e ec99905_8209_1_259 (ec99905_8209_1_694 e) (ec99905_8209_1_1358 e) (ec99905_8209_1_1553 e)) (ec99905_8209_1_682 e)))

private theorem ec99905_8209_1_1689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_956 ec99905_8209_1_518) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1657 e (ec99905_8209_1_1423 e ec99905_8209_1_455 Bool.true (nat_lit 2417851639229258348363767) (ec99905_8209_1_1426 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8209_1_1418 e)) (ec99905_8209_1_1602 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec99905_8209_1_1690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_749 ec99905_8209_1_786) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1633 e (ec99905_8209_1_1425 e (ec99905_8209_1_1016 e) (ec99905_8209_1_898 e) ec99905_8209_1_586 ec99905_8209_1_498 (ec99905_8209_1_1417 e ec99905_8209_1_188 (ec99905_8209_1_1016 e) (ec99905_8209_1_1203 e) (ec99905_8209_1_1586 e)) (ec99905_8209_1_1421 e (ec99905_8209_1_885 e) ec99905_8209_1_461 (nat_lit 4) (ec99905_8209_1_1415 e ec99905_8209_1_33 (ec99905_8209_1_885 e) ec99905_8209_1_267 (ec99905_8209_1_1599 e))) (ec99905_8209_1_1356 e))

private theorem ec99905_8209_1_1696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_739 (ec99905_8209_1_1525 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_739 (ec99905_8209_1_489 e) (ec99905_8209_1_1525 e) (ec99905_8209_1_1673 e)

private theorem ec99905_8209_1_1699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) ec99905_8209_1_1073 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_1091 ec99905_8209_1_1073) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1424 e ec99905_8209_1_1091 ec99905_8209_1_1073 Bool.true Bool.false (ec99905_8209_1_1689 e)

private theorem ec99905_8209_1_1700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) ec99905_8209_1_1151 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_1166 ec99905_8209_1_1151) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1424 e ec99905_8209_1_1166 ec99905_8209_1_1151 Bool.false Bool.true (ec99905_8209_1_1688 e)

private theorem ec99905_8209_1_1710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_919 ec99905_8209_1_845) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1424 e ec99905_8209_1_919 ec99905_8209_1_845 Bool.false Bool.true (ec99905_8209_1_1423 e ec99905_8209_1_907 Bool.false (nat_lit 65535) (ec99905_8209_1_1422 e (ec99905_8209_1_566 e) (ec99905_8209_1_673 e) ec99905_8209_1_658 ec99905_8209_1_638 (ec99905_8209_1_1427 e (ec99905_8209_1_495 e) ec99905_8209_1_646 (nat_lit 2) (ec99905_8209_1_1417 e ec99905_8209_1_354 (ec99905_8209_1_495 e) (ec99905_8209_1_1402 e) (ec99905_8209_1_1416 e))) (ec99905_8209_1_1415 e ec99905_8209_1_307 (ec99905_8209_1_673 e) (ec99905_8209_1_1393 e) (ec99905_8209_1_1501 e)) (ec99905_8209_1_1076 e))) (ec99905_8209_1_1680 e ec_h0)

private theorem ec99905_8209_1_1713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_733 (ec99905_8209_1_1524 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_733 (ec99905_8209_1_152 e) (ec99905_8209_1_1524 e) (ec99905_8209_1_1696 e)

private theorem ec99905_8209_1_1729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_713 (ec99905_8209_1_1519 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_713 (ec99905_8209_1_575 e) (ec99905_8209_1_1519 e) (ec99905_8209_1_1713 e)

private theorem ec99905_8209_1_1746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_700 (ec99905_8209_1_1514 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_700 (ec99905_8209_1_650 e) (ec99905_8209_1_1514 e) (ec99905_8209_1_1729 e)

private theorem ec99905_8209_1_1758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_680 (ec99905_8209_1_1508 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_680 (ec99905_8209_1_1033 e) (ec99905_8209_1_1508 e) (ec99905_8209_1_1746 e)

private theorem ec99905_8209_1_1760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_1033 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_680) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_680 (ec99905_8209_1_1033 e) (ec99905_8209_1_1508 e) (ec99905_8209_1_1746 e)

private theorem ec99905_8209_1_1769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_72) ec99905_8209_1_973 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1033 e) ec99905_8209_1_72)) (Nat.add ec99905_8209_1_1045 ec99905_8209_1_973) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_8209_1_1567 e) (ec99905_8209_1_1033 e) ec99905_8209_1_72 ec99905_8209_1_1045 ec99905_8209_1_973 (ec99905_8209_1_1760 e)

private theorem ec99905_8209_1_1777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_667 (ec99905_8209_1_1503 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_667 (ec99905_8209_1_546 e) (ec99905_8209_1_1503 e) (ec99905_8209_1_1758 e)

private theorem ec99905_8209_1_1786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_652 (ec99905_8209_1_1500 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_652 (ec99905_8209_1_480 e) (ec99905_8209_1_1500 e) (ec99905_8209_1_1777 e)

private theorem ec99905_8209_1_1789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_1091 ec99905_8209_1_1073) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1699 e (ec99905_8209_1_1690 e)

private theorem ec99905_8209_1_1796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) ec99905_8209_1_1366 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_1284 ec99905_8209_1_1366) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1424 e ec99905_8209_1_1284 ec99905_8209_1_1366 Bool.true Bool.true (ec99905_8209_1_1789 e)

private theorem ec99905_8209_1_1806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_647 (ec99905_8209_1_1497 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_647 (ec99905_8209_1_762 e) (ec99905_8209_1_1497 e) (ec99905_8209_1_1786 e)

private theorem ec99905_8209_1_1810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_1166 ec99905_8209_1_1151) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1700 e (ec99905_8209_1_1710 e ec_h0)

private theorem ec99905_8209_1_1819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_631 (ec99905_8209_1_1492 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_631 (ec99905_8209_1_604 e) (ec99905_8209_1_1492 e) (ec99905_8209_1_1806 e)

private theorem ec99905_8209_1_1829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_602 (ec99905_8209_1_1482 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_602 (ec99905_8209_1_1157 e) (ec99905_8209_1_1482 e) (ec99905_8209_1_1819 e)

private theorem ec99905_8209_1_1851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_582 (ec99905_8209_1_1478 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_582 (ec99905_8209_1_703 e) (ec99905_8209_1_1478 e) (ec99905_8209_1_1829 e)

private theorem ec99905_8209_1_1864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) ec99905_8209_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_551) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_551 ec99905_8209_1_49 (ec99905_8209_1_1477 e) (ec99905_8209_1_1851 e)

private theorem ec99905_8209_1_1876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_49)) ec99905_8209_1_973 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1576 e ec99905_8209_1_49 ec99905_8209_1_973 (ec99905_8209_1_1864 e)

private theorem ec99905_8209_1_1986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_1284 ec99905_8209_1_1366) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1796 e (ec99905_8209_1_1810 e ec_h0)

private theorem ec99905_8209_1_2009 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1033 e) ec99905_8209_1_72)) (Nat.add ec99905_8209_1_1045 ec99905_8209_1_973) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1769 e (ec99905_8209_1_1876 e)

private theorem ec99905_8209_1_2010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (ec99905_8209_1_1016 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_8209_1_678 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) (Nat.add ec99905_8209_1_1284 ec99905_8209_1_1366) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (ec99905_8209_1_1016 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_8209_1_678 e)) (Nat.mul (nat_lit 1) ec99905_8209_1_580) (Nat.mul (nat_lit 5) ec99905_8209_1_554) (ec99905_8209_1_1421 e (ec99905_8209_1_1016 e) ec99905_8209_1_580 (nat_lit 1) (ec99905_8209_1_1415 e ec99905_8209_1_188 (ec99905_8209_1_1016 e) (ec99905_8209_1_1203 e) (ec99905_8209_1_1586 e))) (ec99905_8209_1_1427 e (ec99905_8209_1_678 e) ec99905_8209_1_554 (nat_lit 5) (ec99905_8209_1_1417 e ec99905_8209_1_139 (ec99905_8209_1_678 e) (ec99905_8209_1_1096 e) (ec99905_8209_1_1594 e))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_8209_1_1986 e ec_h0)

private theorem ec99905_8209_1_2017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_694 e) ec99905_8209_1_1106 → @LE.le Real Real.instLE (ec99905_8209_1_1037 e ec99905_8209_1_72) (ec99905_8209_1_694 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1249 ec99905_8209_1_1106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1573 e (ec99905_8209_1_1037 e ec99905_8209_1_72) (ec99905_8209_1_694 e) ec99905_8209_1_1249 ec99905_8209_1_1106 (ec99905_8209_1_2009 e)

private theorem ec99905_8209_1_2030 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1016 e)) ec99905_8209_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_678 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1636 e (ec99905_8209_1_2010 e ec_h0)

private theorem ec99905_8209_1_2039 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8209_1_1037 e ec99905_8209_1_72) (ec99905_8209_1_694 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1249 ec99905_8209_1_1106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2017 e (ec99905_8209_1_1651 e)

private theorem ec99905_8209_1_2105 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1249 ec99905_8209_1_1106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_2039 e (ec99905_8209_1_2030 e ec_h0)

private theorem ec99905_8209_1_2106_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1387) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1387 Bool.false (nat_lit 471859199) (ec99905_8209_1_2105 e ec_h0)

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8209_1_2106_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8209_1_2106_s841_oai
