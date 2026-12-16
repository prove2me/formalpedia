-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23903_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:55:12.346327+00:00
-- url     : https://prove2.me/submissions/c94f4d27-1b96-443a-a2eb-63d5f9e0a378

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
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_e2.hex_6d.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_22211_s841
import Theorems.hex_93.hex_42.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_22218_s841
import Theorems.hex_32.hex_e7.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_22229_s841
import Theorems.hex_2c.hex_df.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23251_s841
import Theorems.hex_40.hex_20.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23335_s841
import Theorems.hex_05.hex_df.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23482_s841
import Theorems.hex_44.hex_de.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23492_s841
import Theorems.hex_0d.hex_7a.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23499_s841
import Theorems.hex_b4.hex_5d.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23509_s841
import Theorems.hex_91.hex_0c.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23531_s841
import Theorems.hex_70.hex_39.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23720_s841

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

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem inv_rules (b : Bool) (x : ℝ) :
    L b (x⁻¹) = -ₗ L b x ∧
    (0 < x → 0 < x⁻¹) ∧ (x < 0 → x⁻¹ < 0) ∧
    (0 ≤ x → 0 ≤ x⁻¹) ∧ (x ≤ 0 → x⁻¹ ≤ 0) := by
  exact ⟨by simp [L_eq, RealTerm.neg, neg_div], inv_pos.mpr, inv_neg''.mpr,
    inv_nonneg.mpr, inv_nonpos.mpr⟩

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

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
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

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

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

theorem reflex (a : ℝ) : a ≤ a := le_refl _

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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y

end OAI.NumberTheory.Transcendence.Arith.Scl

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

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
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

private theorem ec53842_1252_1_332 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_1252_1_368 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_1252_1_332 (nat_lit 0)

private theorem ec53842_1252_1_429 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_1252_1_278 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_1252_1_278

private theorem ec53842_1252_1_441 :
    ∀ (x : @Subtype Nat ec53842_1252_1_0), ec53842_1252_1_0 (@Subtype.val Nat ec53842_1252_1_0 x) :=
  @Subtype.prop Nat ec53842_1252_1_0

private theorem ec53842_1252_1_598 :
    ∀ (c : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_344 c)

private theorem ec53842_1252_1_599 :
    ∀ (b : Nat), @LE.le Nat instLENat ec53842_1252_1_513 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53842_1252_1_513

private theorem ec53842_1252_1_608 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_1252_1_368 (nat_lit 64)

private theorem ec53842_1252_1_616 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  ec53842_1252_1_368 (nat_lit 2)

private theorem ec53842_1252_1_622 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) y) :=
  ec53842_1252_1_368 (nat_lit 3)

private theorem ec53842_1252_1_653 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s ec53842_1252_1_519 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_742 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_776 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_789 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_794 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_1252_1_378 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_803 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s ec53842_1252_1_378 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_826 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_845 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_519 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_850 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_976 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → @LE.le Real Real.instLE ec53842_1252_1_576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576

private theorem ec53842_1252_1_1010 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1057 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s ec53842_1252_1_744 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1061 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec53842_1252_1_708 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1109 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1117 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1189 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1275 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1290 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec53842_1252_1_914 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec53842_1252_1_914 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_1252_1_914

private theorem ec53842_1252_1_1307 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s ec53842_1252_1_708 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1335 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_1252_1_886

private theorem ec53842_1252_1_1366 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1639 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec53842_1252_1_1123 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1680 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1737 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s ec53842_1252_1_1123 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1756 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1829 :
    @LE.le Real Real.instLE ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_1252_1_2798 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 → @LE.le Real Real.instLE ec53842_1252_1_2622 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622

private theorem ec53842_1252_1_2890 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_1252_1_2622 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_2622 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec53842_1252_1_2622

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

private theorem ec53842_1252_1_3100 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2813 → @LE.le Real Real.instLE ec53842_1252_1_2813 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2813

private theorem ec53842_1252_1_3157 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_927) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_927 ec53842_1252_1_576 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_1252_1_503)

private theorem ec53842_1252_1_3593 :
    ∀ (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_576 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 ec53842_1252_1_576) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec53842_1252_1_2813 ec53842_1252_1_576

private theorem ec53842_1252_1_3890 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_2622 ec53842_1252_1_576 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_4869 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d) :=
  ec53842_1252_1_742 ec53842_1252_1_4322

private theorem ec53842_1252_1_4879 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 ec53842_1252_1_519 ec53842_1252_1_4322 :=
  ec53842_1252_1_653 ec53842_1252_1_4322

private theorem ec53842_1252_1_4883 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d) :=
  ec53842_1252_1_776 ec53842_1252_1_4322

private theorem ec53842_1252_1_4943 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4884 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_4884

private theorem ec53842_1252_1_4945 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_4884

private theorem ec53842_1252_1_5030 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_382 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484

private theorem ec53842_1252_1_5036 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_502 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5039 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_502 ec53842_1252_1_4340 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5042 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_382 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484

private theorem ec53842_1252_1_5043 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 ec53842_1252_1_382 ec53842_1252_1_4484 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484

private theorem ec53842_1252_1_5047 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_502 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5065 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5049

private theorem ec53842_1252_1_5160 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5049

private theorem ec53842_1252_1_5891 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_927 :=
  ec53842_1252_1_976 ec53842_1252_1_927 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_927 ec53842_1252_1_576 ec53842_1252_1_3157)

private theorem ec53842_1252_1_6107 :
    @LE.le Real Real.instLE ec53842_1252_1_958 ec53842_1252_1_2622 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_2622 ec53842_1252_1_958 ec53842_1252_1_3890

private theorem ec53842_1252_1_6533 :
    ∀ (c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_6461 c) → @LE.le Real Real.instLE y (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec53842_1252_1_6461 c)

private theorem ec53842_1252_1_6537 :
    ∀ (c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_6461 c) (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec53842_1252_1_6461 c)

private theorem ec53842_1252_1_6539 :
    ∀ (c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_6461 c) → @LE.le Real Real.instLE x (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec53842_1252_1_6461 c)

private theorem ec53842_1252_1_6548 :
    ∀ (c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6461 c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6461 c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec53842_1252_1_6461 c)

private theorem ec53842_1252_1_6569 :
    ∀ (c : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec53842_1252_1_6461 c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec53842_1252_1_6461 c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec53842_1252_1_6461 c)) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec53842_1252_1_6461 c) (nat_lit 1048576)

private theorem ec53842_1252_1_6584 :
    ∀ (c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6461 c) n x → @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) x :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec53842_1252_1_6461 c)

private theorem ec53842_1252_1_6595 :
    ∀ (c : Nat) (c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_6461 c) → @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_6461 c)

private theorem ec53842_1252_1_7690 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_7404 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_7404 c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_789 (ec53842_1252_1_7404 c)

private theorem ec53842_1252_1_7702 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_7404 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_7404 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_755 (ec53842_1252_1_7404 c)

private theorem ec53842_1252_1_7711 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_7404 c) ec53842_1252_1_378 (ec53842_1252_1_7404 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_803 (ec53842_1252_1_7404 c)

private theorem ec53842_1252_1_8659 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_1201 (ec53842_1252_1_8414 c)

private theorem ec53842_1252_1_8663 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) d t :=
  fun (c : Nat) ↦ ec53842_1252_1_1109 (ec53842_1252_1_8414 c)

private theorem ec53842_1252_1_8677 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_1117 (ec53842_1252_1_8414 c)

private theorem ec53842_1252_1_8679 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) ec53842_1252_1_708 (ec53842_1252_1_8414 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_1307 (ec53842_1252_1_8414 c)

private theorem ec53842_1252_1_8685 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4883 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8692 :
    ∀ (c : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8670 c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8670 c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_8670 c)

private theorem ec53842_1252_1_8699 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_1686 :=
  ec53842_1252_1_850 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8713 :
    ∀ (c : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8670 c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8670 c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_8670 c) (Nat.add k l) Bool.false :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_8670 c)

private theorem ec53842_1252_1_8717 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) ec53842_1252_1_2622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4869 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8871 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_1670 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039

private theorem ec53842_1252_1_8890 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 ec53842_1252_1_244 ec53842_1252_1_1658 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 ec53842_1252_1_244 ec53842_1252_1_2813 ec53842_1252_1_1658 ec53842_1252_1_5043

private theorem ec53842_1252_1_10077 :
    ∀ (c : Nat), @LE.le Real Real.instLE ec53842_1252_1_3781 (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_6539 c ec53842_1252_1_3781 (ec53842_1252_1_4147 c) (ec53842_1252_1_6537 c)

private theorem ec53842_1252_1_10085 :
    ∀ (c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_4147 c) (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_6533 c ec53842_1252_1_3781 (ec53842_1252_1_4147 c) (ec53842_1252_1_6537 c)

private theorem ec53842_1252_1_10368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4884 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_1252_1_576)) (Nat.mul (nat_lit 2) ec53842_1252_1_795) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_4884 ec53842_1252_1_576 ec53842_1252_1_795 (nat_lit 2) (ec53842_1252_1_4883 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699)

private theorem ec53842_1252_1_10580 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_7404 c) ec53842_1252_1_85 ec53842_1252_1_1697 :=
  fun (c : Nat) ↦ ec53842_1252_1_826 (ec53842_1252_1_7404 c) ec53842_1252_1_85 (ec53842_1252_1_6461 c) ec53842_1252_1_1697 (ec53842_1252_1_7711 c)

private theorem ec53842_1252_1_10920 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 (Nat.mul (Nat.succ (nat_lit 1)) ec53842_1252_1_1124) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_4884 ec53842_1252_1_1124 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_4884 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_697 ec53842_1252_1_4943 (ec53842_1252_1_4869 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_10964 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) ec53842_1252_1_346 ec53842_1252_1_4299 :=
  fun (c : Nat) ↦ ec53842_1252_1_8663 c ec53842_1252_1_346 (ec53842_1252_1_6461 c) ec53842_1252_1_4299 (ec53842_1252_1_8679 c)

private theorem ec53842_1252_1_11045 :
    ∀ (c : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_614 c)) (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ (ec53842_1252_1_6569 c (ec53842_1252_1_614 c) (ec53842_1252_1_6539 c (ec53842_1252_1_988 c) ec53842_1252_1_3276 (ec53842_1252_1_10085 c))).1

private theorem ec53842_1252_1_11239 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) ec53842_1252_1_30 ec53842_1252_1_1371 :=
  fun (c : Nat) ↦ ec53842_1252_1_8663 c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10964 c)

private theorem ec53842_1252_1_11549 :
    @LT.lt Real Real.instLT ec53842_1252_1_3043 ec53842_1252_1_917 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (Nat.add ec53842_1252_1_1386 ec53842_1252_1_1256) ec53842_1252_1_3043 ec53842_1252_1_917 (Nat.mul (nat_lit 10) ec53842_1252_1_1127) (Nat.mul (nat_lit 7) ec53842_1252_1_752) (ec53842_1252_1_5160 ec53842_1252_1_2813 ec53842_1252_1_1127 (nat_lit 10) (ec53842_1252_1_5036 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039)) (ec53842_1252_1_5065 ec53842_1252_1_576 ec53842_1252_1_752 (nat_lit 7) (ec53842_1252_1_5047 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_1252_1_8871)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5049 ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_1386 ec53842_1252_1_1256 (ec53842_1252_1_5065 ec53842_1252_1_2813 ec53842_1252_1_1155 (nat_lit 100) (ec53842_1252_1_5047 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039)) (ec53842_1252_1_5160 ec53842_1252_1_576 ec53842_1252_1_709 (nat_lit 70) (ec53842_1252_1_5036 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_1252_1_8871)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec53842_1252_1_11554 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 :=
  ec53842_1252_1_845 ec53842_1252_1_4322 ec53842_1252_1_3984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 (nat_lit 0) ec53842_1252_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_4884) ec53842_1252_1_8685 (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_4945 ec53842_1252_1_1800 ec53842_1252_1_2653 Bool.true Bool.false ec53842_1252_1_10920 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_4884 ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1025 ec53842_1252_1_1018 ec53842_1252_1_10368 ec53842_1252_1_8717 ec53842_1252_1_3890))

private theorem ec53842_1252_1_11566 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 (Nat.add ec53842_1252_1_1827 ec53842_1252_1_2804) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2813 (nat_lit 0) (ec53842_1252_1_597 ec53842_1252_1_244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_5034) (ec53842_1252_1_5030 ec53842_1252_1_244 ec53842_1252_1_2813 ec53842_1252_1_1658 ec53842_1252_1_5043) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5034 ec53842_1252_1_1827 ec53842_1252_1_2804 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5034 ec53842_1252_1_1208 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_5034 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_699 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_5034) (ec53842_1252_1_5042 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_1252_1_8890) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5034 ec53842_1252_1_998 ec53842_1252_1_3016 ec53842_1252_1_1139 ec53842_1252_1_1499 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5034 ec53842_1252_1_576 ec53842_1252_1_683 (nat_lit 69) (ec53842_1252_1_5030 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_1252_1_8890)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5034 ec53842_1252_1_2813 ec53842_1252_1_1032 (nat_lit 100) (ec53842_1252_1_5042 ec53842_1252_1_244 ec53842_1252_1_2813 ec53842_1252_1_1658 ec53842_1252_1_5043)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1))

private theorem ec53842_1252_1_11666 :
    ∀ (c : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_6461 c) (ec53842_1252_1_794 (ec53842_1252_1_7404 c) ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_6461 c) (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_7712 c)) (ec53842_1252_1_7702 c ec53842_1252_1_85 (ec53842_1252_1_6461 c) ec53842_1252_1_1697 (ec53842_1252_1_7711 c)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_7712 c) ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_7712 c) ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_7712 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_7712 c)) (ec53842_1252_1_7690 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_10580 c)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_7712 c) ec53842_1252_1_965 (ec53842_1252_1_6461 c) ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_7712 c) ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_7702 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_10580 c))) (ec53842_1252_1_7690 c ec53842_1252_1_85 (ec53842_1252_1_6461 c) ec53842_1252_1_1697 (ec53842_1252_1_7711 c)) (ec53842_1252_1_6569 c ec53842_1252_1_576 (ec53842_1252_1_6539 c ec53842_1252_1_960 ec53842_1252_1_2835 (ec53842_1252_1_10077 c))).1)))

private theorem ec53842_1252_1_11738 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (@LT.lt Real Real.instLT (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11739 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_10674 ι ec_h0 c) ec53842_1252_1_2204) ec53842_1252_1_4230)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.2

private theorem ec53842_1252_1_11776 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_1252_1_537)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_1252_1_537) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_1252_1_537

private theorem ec53842_1252_1_11784 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_1252_1_478)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_1252_1_478) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_1252_1_478

private theorem ec53842_1252_1_11797 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11739 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11831 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11797 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11919 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11931 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_1335 (ec53842_1252_1_11765 s)).2

private theorem ec53842_1252_1_11933 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11831 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11963 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_11840 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11840 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_11840 s)

private theorem ec53842_1252_1_11983 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11923 s)

private theorem ec53842_1252_1_11988 :
    ∀ (s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11840 s) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11840 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_11840 s)

private theorem ec53842_1252_1_11996 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11868 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11868 s))) (ec53842_1252_1_11868 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11868 s)

private theorem ec53842_1252_1_11997 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_11835 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_11835 s)

private theorem ec53842_1252_1_12002 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_11835 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_11835 s)

private theorem ec53842_1252_1_12014 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11881 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11881 s))) (ec53842_1252_1_11881 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11881 s)

private theorem ec53842_1252_1_12038 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_11840 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11840 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_11840 s)

private theorem ec53842_1252_1_12050 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11871 s))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11871 s)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11871 s))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11871 s)

private theorem ec53842_1252_1_12054 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11868 s))) (ec53842_1252_1_11868 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11996 s).2

private theorem ec53842_1252_1_12059 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).1

private theorem ec53842_1252_1_12060 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11871 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12050 s).1

private theorem ec53842_1252_1_12064 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11881 s))) (ec53842_1252_1_11881 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12014 s).2

private theorem ec53842_1252_1_12141 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_12165 :
    ∀ (s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_576 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11840 s) ec53842_1252_1_576) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11840 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_11840 s) ec53842_1252_1_576

private theorem ec53842_1252_1_12195 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11931 s).1 ec53842_1252_1_11554

private theorem ec53842_1252_1_12224 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_11871 s) ec53842_1252_1_503)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11871 s)) (@Nat.cast Real Real.instNatCast ec53842_1252_1_503)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_11871 s) ec53842_1252_1_503

private theorem ec53842_1252_1_12231 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_456) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11738 s ec53842_1252_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 45))).1

private theorem ec53842_1252_1_12244 :
    ∀ (s : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_12032 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12032 s)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12032 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_12032 s))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12032 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_1252_1_12032 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12032 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_12032 s))) (@LE.le Real Real.instLE (ec53842_1252_1_12032 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_1252_1_12032 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_1252_1_12032 s)

private theorem ec53842_1252_1_12293 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11970 s)

private theorem ec53842_1252_1_12314 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12139 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_12139 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12139 s)

private theorem ec53842_1252_1_12321 :
    ∀ (s : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11962 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11962 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11962 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (@LE.le Real Real.instLE (ec53842_1252_1_11962 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_1252_1_11962 s)

private theorem ec53842_1252_1_12340 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12321 s).1

private theorem ec53842_1252_1_12341 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_12032 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12032 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12244 s).1

private theorem ec53842_1252_1_12380 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k)

private theorem ec53842_1252_1_12381 :
    ∀ (k : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False) → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_12169 k) ec53842_1252_1_945

private theorem ec53842_1252_1_12384 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_12322 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12409 :
    ∀ (k : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12169 k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12169 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12169 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_1252_1_576) :=
  fun (k : Nat) ↦ ec53842_1252_1_608 (ec53842_1252_1_12169 k) ec53842_1252_1_576

private theorem ec53842_1252_1_12450 :
    ∀ (s : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) b → @Eq Real x y → @Eq Real a b :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12461 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_12322 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12469 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_537)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_537)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_537) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_537 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12477 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_478)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_478)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_478) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_478 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12538 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12169 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12169 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12169 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_12169 k)).2.1

private theorem ec53842_1252_1_12544 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12570 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_456)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_456 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_1252_1_12577 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_478)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12477 s).2.1

private theorem ec53842_1252_1_12579 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_537)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12469 s).2.1

private theorem ec53842_1252_1_12647 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12496 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_12496 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12496 s)

private theorem ec53842_1252_1_12663 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_12496 s)) (ec53842_1252_1_12496 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12496 s)

private theorem ec53842_1252_1_12685 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LT.lt Real Real.instLT (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_1252_1_12141 s (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_12998 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12321 s).2.1 (ec53842_1252_1_11996 s).1

private theorem ec53842_1252_1_13000 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11881 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11881 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11881 s)).2.1 (ec53842_1252_1_12231 s)

private theorem ec53842_1252_1_13138 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) d t :=
  fun (k : Nat) ↦ ec53842_1252_1_1756 (ec53842_1252_1_13102 k)

private theorem ec53842_1252_1_13151 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1123 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1680 (ec53842_1252_1_13102 k)

private theorem ec53842_1252_1_13167 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1737 (ec53842_1252_1_13102 k)

private theorem ec53842_1252_1_13174 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1123 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1366 (ec53842_1252_1_13102 k)

private theorem ec53842_1252_1_13189 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13202 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13206 :
    ∀ (k k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13217 :
    ∀ (k k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13226 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13232 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_6653 c (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_6653 c (ec53842_1252_1_239 k)) (@ec53842_1252_1_429 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c) k (ec53842_1252_1_11933 ι ec_h0 C c S k genericMarker).1)

private theorem ec53842_1252_1_13300 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13249 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13249 s) d t :=
  fun (s : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_13249 s)

private theorem ec53842_1252_1_13308 :
    ∀ (k : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → @LE.le Real Real.instLE (ec53842_1252_1_12414 k) ec53842_1252_1_3988) → @LT.lt Real Real.instLT ec53842_1252_1_3988 (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945) (ec53842_1252_1_12414 k) ec53842_1252_1_3988

private theorem ec53842_1252_1_13316 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13249 s) ec53842_1252_1_744 (ec53842_1252_1_13249 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_13249 s)

private theorem ec53842_1252_1_13324 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13249 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13249 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  fun (s : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_13249 s)

private theorem ec53842_1252_1_13336 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13249 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13249 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  fun (s : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_13249 s)

private theorem ec53842_1252_1_13381 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13283 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13283 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13283 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13283 s)

private theorem ec53842_1252_1_13395 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13283 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13283 s)

private theorem ec53842_1252_1_13397 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_3399 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.mul (Nat.succ (nat_lit 9)) ec53842_1252_1_3399) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13217 k ec53842_1252_1_3399 Bool.true (nat_lit 9)

private theorem ec53842_1252_1_13425 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_3797 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_2559 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add ec53842_1252_1_3797 ec53842_1252_1_2559) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_13206 k ec53842_1252_1_3797 ec53842_1252_1_2559 Bool.true Bool.true

private theorem ec53842_1252_1_13513 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6461 c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6548 c (nat_lit 2) (ec53842_1252_1_239 k) (ec53842_1252_1_13232 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13572 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12685 s).1 (ec53842_1252_1_12195 s) (ec53842_1252_1_12195 s)

private theorem ec53842_1252_1_13810 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6461 c) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6548 c (nat_lit 1) (ec53842_1252_1_11895 k) (ec53842_1252_1_13513 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13820 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) (ec53842_1252_1_11895 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6584 c (nat_lit 2) (ec53842_1252_1_11895 k) (ec53842_1252_1_13513 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_14155 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12685 s).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_13572 s)

private theorem ec53842_1252_1_14296 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_715 (ec53842_1252_1_12984 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13138 k ec53842_1252_1_715 ec53842_1252_1_2813 (ec53842_1252_1_12984 k) (ec53842_1252_1_13167 k)

private theorem ec53842_1252_1_14376 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_2813) (ec53842_1252_1_12253 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_11997 s ec53842_1252_1_2813 (ec53842_1252_1_12139 s) ec53842_1252_1_4156 (ec53842_1252_1_12253 s) (ec53842_1252_1_12002 s) ec53842_1252_1_2904 (ec53842_1252_1_2907 (ec53842_1252_1_12139 s) ec53842_1252_1_576 (ec53842_1252_1_12139 s) (ec53842_1252_1_12314 s))

private theorem ec53842_1252_1_14384 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6595 c (ec53842_1252_1_12169 k) (ec53842_1252_1_11666 c) (ec53842_1252_1_6584 c (nat_lit 1) (ec53842_1252_1_12169 k) (ec53842_1252_1_13810 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14390 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) (ec53842_1252_1_12414 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6584 c (nat_lit 0) (ec53842_1252_1_12414 k) (ec53842_1252_1_6548 c (nat_lit 0) (ec53842_1252_1_12169 k) (ec53842_1252_1_13810 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14492 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13249 s) ec53842_1252_1_519 (ec53842_1252_1_12486 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_13300 s ec53842_1252_1_519 (ec53842_1252_1_12322 s) (ec53842_1252_1_12486 s) (ec53842_1252_1_13316 s)

private theorem ec53842_1252_1_14897 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_406 (ec53842_1252_1_12819 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13138 k ec53842_1252_1_406 ec53842_1252_1_984 (ec53842_1252_1_12819 k) (ec53842_1252_1_14296 k)

private theorem ec53842_1252_1_14975 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13249 s) ec53842_1252_1_62 (ec53842_1252_1_12369 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_13300 s ec53842_1252_1_62 ec53842_1252_1_927 (ec53842_1252_1_12369 s) (ec53842_1252_1_14492 s)

private theorem ec53842_1252_1_15220 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_315 (ec53842_1252_1_12795 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13138 k ec53842_1252_1_315 ec53842_1252_1_576 (ec53842_1252_1_12795 k) (ec53842_1252_1_14897 k)

private theorem ec53842_1252_1_15226 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1123 ec53842_1252_1_315) :=
  fun (k : Nat) ↦ ec53842_1252_1_13174 k ec53842_1252_1_315 ec53842_1252_1_576 (ec53842_1252_1_12795 k) (ec53842_1252_1_14897 k)

private theorem ec53842_1252_1_15382 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_12135 s) (ec53842_1252_1_12022 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_2921 (ec53842_1252_1_11835 s) (ec53842_1252_1_11907 s) (ec53842_1252_1_12135 s) (ec53842_1252_1_12022 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_3572 (ec53842_1252_1_11835 s)) (ec53842_1252_1_12135 s) (ec53842_1252_1_12253 s) (ec53842_1252_1_2906 (ec53842_1252_1_11835 s) ec53842_1252_1_4156 (ec53842_1252_1_12139 s) (ec53842_1252_1_12253 s) ec53842_1252_1_2904 (ec53842_1252_1_12002 s) (ec53842_1252_1_3593 (ec53842_1252_1_12139 s) (ec53842_1252_1_12139 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12139 s)))) (ec53842_1252_1_14376 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_12022 s)) (ec53842_1252_1_11776 s)

private theorem ec53842_1252_1_15423 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12135 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12022 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_12135 s) (ec53842_1252_1_12022 s) (ec53842_1252_1_15382 s)

private theorem ec53842_1252_1_15437 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.mul (Nat.succ (nat_lit 20971071)) ec53842_1252_1_2256) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13217 k ec53842_1252_1_2256 Bool.true (nat_lit 20971071) (ec53842_1252_1_13202 k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_1907 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13176 k)) (ec53842_1252_1_15226 k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_15870 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_914 (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add ec53842_1252_1_2241 ec53842_1252_1_1585) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13202 k ec53842_1252_1_914 (ec53842_1252_1_12414 k) ec53842_1252_1_2241 ec53842_1252_1_1585 (ec53842_1252_1_13226 k ec53842_1252_1_576 ec53842_1252_1_1894 (nat_lit 2097152) (ec53842_1252_1_13151 k ec53842_1252_1_315 ec53842_1252_1_576 (ec53842_1252_1_12795 k) (ec53842_1252_1_14897 k))) (ec53842_1252_1_13174 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_1252_1_15220 k))

private theorem ec53842_1252_1_15941 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) ec53842_1252_1_8495 Bool.true → @LT.lt Real Real.instLT ec53842_1252_1_3988 (ec53842_1252_1_12414 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1639 (ec53842_1252_1_13102 k) ec53842_1252_1_8495 ec53842_1252_1_3988 (ec53842_1252_1_12414 k) ec53842_1252_1_4213 ec53842_1252_1_1491 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_13176 k) ec53842_1252_1_984 ec53842_1252_1_3063 ec53842_1252_1_2180 ec53842_1252_1_2590 (ec53842_1252_1_13174 k ec53842_1252_1_406 ec53842_1252_1_984 (ec53842_1252_1_12819 k) (ec53842_1252_1_14296 k)) (ec53842_1252_1_13189 k ec53842_1252_1_2813 ec53842_1252_1_2467 (nat_lit 64) (ec53842_1252_1_13174 k ec53842_1252_1_715 ec53842_1252_1_2813 (ec53842_1252_1_12984 k) (ec53842_1252_1_13167 k)))) (ec53842_1252_1_13151 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_1252_1_15220 k)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_16048 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_5372 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add ec53842_1252_1_6039 ec53842_1252_1_5372) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_13206 k ec53842_1252_1_6039 ec53842_1252_1_5372 Bool.true Bool.true (ec53842_1252_1_13206 k ec53842_1252_1_2732 ec53842_1252_1_4512 Bool.false Bool.true (ec53842_1252_1_13217 k ec53842_1252_1_2377 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13176 k) ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2245 (nat_lit 0) (ec53842_1252_1_13151 k ec53842_1252_1_406 ec53842_1252_1_984 (ec53842_1252_1_12819 k) (ec53842_1252_1_14296 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13176 k)) ec53842_1252_1_1829)) (ec53842_1252_1_13217 k ec53842_1252_1_4304 Bool.true (nat_lit 63) (ec53842_1252_1_13202 k ec53842_1252_1_3043 ec53842_1252_1_917 ec53842_1252_1_2668 ec53842_1252_1_2302 (ec53842_1252_1_13226 k ec53842_1252_1_2813 ec53842_1252_1_2404 (nat_lit 10) (ec53842_1252_1_13151 k ec53842_1252_1_715 ec53842_1252_1_2813 (ec53842_1252_1_12984 k) (ec53842_1252_1_13167 k))) (ec53842_1252_1_13189 k ec53842_1252_1_576 ec53842_1252_1_1907 (nat_lit 7) (ec53842_1252_1_15226 k)) ec53842_1252_1_11549)))

private theorem ec53842_1252_1_16242 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12322 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_13249 s) ec53842_1252_1_6205 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12322 s) (nat_lit 0) ec53842_1252_1_1832 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13283 s)) (ec53842_1252_1_13336 s ec53842_1252_1_519 (ec53842_1252_1_12322 s) (ec53842_1252_1_12486 s) (ec53842_1252_1_13316 s)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_13381 s ec53842_1252_1_1546 ec53842_1252_1_5382 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13283 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11948 s) (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_13395 s) (ec53842_1252_1_13324 s (nat_lit 1) (ec53842_1252_1_11948 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14975 s)) (ec53842_1252_1_12060 s)) (ec53842_1252_1_13381 s ec53842_1252_1_1970 ec53842_1252_1_4187 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13283 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_927 (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_13395 s) (ec53842_1252_1_13324 s ec53842_1252_1_62 ec53842_1252_1_927 (ec53842_1252_1_12369 s) (ec53842_1252_1_14492 s)) ec53842_1252_1_5891) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_13283 s) (ec53842_1252_1_12252 s) (ec53842_1252_1_12322 s) ec53842_1252_1_2803 ec53842_1252_1_2012 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_13283 s) (ec53842_1252_1_11948 s) ec53842_1252_1_927 ec53842_1252_1_1097 ec53842_1252_1_1565 (ec53842_1252_1_13336 s (nat_lit 1) (ec53842_1252_1_11948 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14975 s)) (ec53842_1252_1_13336 s ec53842_1252_1_62 ec53842_1252_1_927 (ec53842_1252_1_12369 s) (ec53842_1252_1_14492 s))) (ec53842_1252_1_13324 s ec53842_1252_1_519 (ec53842_1252_1_12322 s) (ec53842_1252_1_12486 s) (ec53842_1252_1_13316 s)) (ec53842_1252_1_12224 s))))

private theorem ec53842_1252_1_16449 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12381 k (ec53842_1252_1_13308 k (ec53842_1252_1_12409 k (ec53842_1252_1_14384 ι ec_h0 C c S k genericMarker)) (ec53842_1252_1_15941 k (ec53842_1252_1_16048 k (ec53842_1252_1_13425 k (ec53842_1252_1_13397 k (ec53842_1252_1_15870 k (ec53842_1252_1_1290 (ec53842_1252_1_6461 c) (ec53842_1252_1_12414 k) (ec53842_1252_1_1061 (ec53842_1252_1_8414 c) ec53842_1252_1_5748 ec53842_1252_1_914 (ec53842_1252_1_6461 c) ec53842_1252_1_1426 ec53842_1252_1_1929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_8670 c) ec53842_1252_1_576 ec53842_1252_1_1236 (nat_lit 2097152) (ec53842_1252_1_8659 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec53842_1252_1_11239 c))) (ec53842_1252_1_8677 c ec53842_1252_1_346 (ec53842_1252_1_6461 c) ec53842_1252_1_4299 (ec53842_1252_1_8679 c)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_8670 c) ec53842_1252_1_3365 ec53842_1252_1_3416 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_8670 c) ec53842_1252_1_3002 Bool.false (nat_lit 1048575) (ec53842_1252_1_8713 c ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1508 ec53842_1252_1_1729 (ec53842_1252_1_8692 c ec53842_1252_1_576 ec53842_1252_1_1229 (nat_lit 2) (ec53842_1252_1_8677 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec53842_1252_1_11239 c))) (ec53842_1252_1_8659 c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10964 c)) ec53842_1252_1_6107)) (ec53842_1252_1_8713 c ec53842_1252_1_2894 (ec53842_1252_1_6461 c) ec53842_1252_1_2059 ec53842_1252_1_2021 (ec53842_1252_1_8692 c ec53842_1252_1_2622 ec53842_1252_1_1416 (nat_lit 1048576) (ec53842_1252_1_8677 c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10964 c))) (ec53842_1252_1_8659 c ec53842_1252_1_346 (ec53842_1252_1_6461 c) ec53842_1252_1_4299 (ec53842_1252_1_8679 c)) (ec53842_1252_1_6569 c ec53842_1252_1_2622 (ec53842_1252_1_6533 c ec53842_1252_1_960 ec53842_1252_1_2835 (ec53842_1252_1_10077 c))).1))) (ec53842_1252_1_14390 ι ec_h0 C c S k genericMarker)))) (ec53842_1252_1_15437 k)))))

private theorem ec53842_1252_1_19684 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12293 s B

private theorem ec53842_1252_1_19786 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_976 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_1252_1_19872 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_533 p) (ec53842_1252_1_11713 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_533 p)) (ec53842_1252_1_11713 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_533 p) (ec53842_1252_1_11713 s)

private theorem ec53842_1252_1_19879 :
    ∀ (s : Nat) (B y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_19703 s B)

private theorem ec53842_1252_1_19916 :
    ∀ (p : Nat.Primes), @Eq Real (ec53842_1252_1_19857 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19857 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_19857 p)

private theorem ec53842_1252_1_19930 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12107 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (ec53842_1252_1_12107 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12107 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_12107 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12107 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_12107 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12107 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12107 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12107 s) → @LE.le Real Real.instLE (ec53842_1252_1_12107 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12107 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12107 s)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19879 s B (ec53842_1252_1_12107 s)

private theorem ec53842_1252_1_19935 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_19883 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_19883 s p)

private theorem ec53842_1252_1_19940 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LE.le Real Real.instLE (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19879 s B (ec53842_1252_1_12204 s)

private theorem ec53842_1252_1_19950 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19737 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19737 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19737 p) → @LE.le Real Real.instLE (ec53842_1252_1_19737 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)).2

private theorem ec53842_1252_1_19957 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LE.le Real Real.instLE (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19911 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19911 s p)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12544 s (ec53842_1252_1_19911 s p)

private theorem ec53842_1252_1_19959 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) (ec53842_1252_1_11895 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_13820 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_19963 :
    ∀ (s : Nat) (B : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_19922 s B)

private theorem ec53842_1252_1_19965 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (ec53842_1252_1_19899 s B) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19899 s B) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19899 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec53842_1252_1_19899 s B)

private theorem ec53842_1252_1_19970 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_533 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_1252_1_599 (ec53842_1252_1_533 p) (@Nat.Prime.two_le (ec53842_1252_1_533 p) (ec53842_1252_1_441 p))

private theorem ec53842_1252_1_19994 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_16449 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_20009 :
    ∀ (s : Nat) (B c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19899 s B) → @LT.lt Real Real.instLT (ec53842_1252_1_19899 s B) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19899 s B)

private theorem ec53842_1252_1_20016 :
    ∀ (s : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B)) :=
  fun (s : Nat) (B : Real) ↦ (ec53842_1252_1_19963 s B).1

private theorem ec53842_1252_1_20018 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_1252_1_19957 s p).1

private theorem ec53842_1252_1_20044 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).1 (ec53842_1252_1_12059 s) (ec53842_1252_1_19786 B hB)

private theorem ec53842_1252_1_20152 :
    ∀ (c s : Nat) (B : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)))))))))) :=
  fun (c s : Nat) (B : Real) ↦ (ec53842_1252_1_598 c (ec53842_1252_1_19953 s B)).2.2.2.2

private theorem ec53842_1252_1_20163 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19737 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_1252_1_2890 (ec53842_1252_1_19737 p) (ec53842_1252_1_19970 p) ec53842_1252_1_11554

private theorem ec53842_1252_1_20186 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19737 p) :=
  fun (p : Nat.Primes) ↦ ec53842_1252_1_2798 (ec53842_1252_1_19737 p) ec53842_1252_1_11554 (ec53842_1252_1_19970 p)

private theorem ec53842_1252_1_20188 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12508 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20028 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12508 s) → @LT.lt Real Real.instLT (ec53842_1252_1_20028 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12508 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20028 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12508 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_20028 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12508 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20028 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12508 s) → @LE.le Real Real.instLE (ec53842_1252_1_20028 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12508 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20028 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12508 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_20028 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12508 s) → @LE.le Real Real.instLE (ec53842_1252_1_12508 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20028 s p) → @LE.le Real Real.instLE (ec53842_1252_1_20028 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12508 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20028 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12508 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20028 s p)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)

private theorem ec53842_1252_1_20192 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19911 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_1252_1_19957 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_1252_1_20210 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12496 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) ec53842_1252_1_576)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) (ec53842_1252_1_12496 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_19883 s p) (ec53842_1252_1_12496 s) ec53842_1252_1_576 (ec53842_1252_1_12496 s) (ec53842_1252_1_12647 s)

private theorem ec53842_1252_1_20250 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20028 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_1252_1_20188 s p).1 (ec53842_1252_1_13572 s)

private theorem ec53842_1252_1_20313 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Real), (@LE.le Real Real.instLE (ec53842_1252_1_20288 s p) b → False) → @LT.lt Real Real.instLT b (ec53842_1252_1_20288 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_20288 s p)

private theorem ec53842_1252_1_20320 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12508 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20028 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_1252_1_20188 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_1252_1_20339 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19999 s p) → @LE.le Real Real.instLE (ec53842_1252_1_19999 s p) (ec53842_1252_1_20028 s p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_20028 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19999 s p) (ec53842_1252_1_20028 s p)

private theorem ec53842_1252_1_20344 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19940 s B).1 (ec53842_1252_1_20044 s B hB) (ec53842_1252_1_12998 s)

private theorem ec53842_1252_1_20348 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19857 p) :=
  fun (p : Nat.Primes) ↦ ec53842_1252_1_3100 (ec53842_1252_1_19857 p) ec53842_1252_1_11566 (ec53842_1252_1_20163 p)

private theorem ec53842_1252_1_20370 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_1252_1_19950 s p).1 (ec53842_1252_1_20186 p)

private theorem ec53842_1252_1_20382 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19930 s B).1 (ec53842_1252_1_20044 s B hB) ((ec53842_1252_1_12244 s).2.1 (ec53842_1252_1_12014 s).1)

private theorem ec53842_1252_1_20507 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20076 c s B) → @LE.le Real Real.instLE (ec53842_1252_1_20268 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_20076 c s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20268 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_20076 c s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_20268 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20076 c s B) → @LE.le Real Real.instLE (ec53842_1252_1_20076 c s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20268 s p) → @LE.le Real Real.instLE (ec53842_1252_1_20268 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20076 c s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20268 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20076 c s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20268 s p))))))))) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)).2.2.2.2.2

private theorem ec53842_1252_1_20508 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19899 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19899 s B) (ec53842_1252_1_20382 s B hB)

private theorem ec53842_1252_1_20519 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), And (@LE.le Real Real.instLE (ec53842_1252_1_20076 c s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20268 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_20076 c s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_20268 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20076 c s B) → @LE.le Real Real.instLE (ec53842_1252_1_20076 c s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20268 s p) → @LE.le Real Real.instLE (ec53842_1252_1_20268 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20076 c s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20268 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20076 c s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20268 s p)))))))) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ (ec53842_1252_1_20507 c s p B).2

private theorem ec53842_1252_1_20522 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19940 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_20344 s B hB)

private theorem ec53842_1252_1_20523 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20018 s p (ec53842_1252_1_16242 s) (ec53842_1252_1_20370 s p)

private theorem ec53842_1252_1_20539 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19857 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19857 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_19857 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19857 p) (ec53842_1252_1_20348 p))

private theorem ec53842_1252_1_20543 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12107 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12107 s))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19930 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_20382 s B hB)

private theorem ec53842_1252_1_20604 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19911 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20192 s p (ec53842_1252_1_20523 s p)

private theorem ec53842_1252_1_20631 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) (ec53842_1252_1_12322 s)) (ec53842_1252_1_20040 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_19883 s p) (ec53842_1252_1_12322 s) (ec53842_1252_1_19978 s p) (ec53842_1252_1_12496 s) (ec53842_1252_1_20040 s p) (ec53842_1252_1_19935 s p) (ec53842_1252_1_12461 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_19883 s p) ec53842_1252_1_576 (ec53842_1252_1_12496 s) (ec53842_1252_1_12496 s) (ec53842_1252_1_12663 s))

private theorem ec53842_1252_1_21239 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) d t :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)

private theorem ec53842_1252_1_21242 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5732 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)

private theorem ec53842_1252_1_21243 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)

private theorem ec53842_1252_1_21246 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5732 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)

private theorem ec53842_1252_1_21248 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21241 c k s p B)

private theorem ec53842_1252_1_21249 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21241 c k s p B)

private theorem ec53842_1252_1_21250 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21241 c k s p B)

private theorem ec53842_1252_1_21251 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21241 c k s p B)

private theorem ec53842_1252_1_21252 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21241 c k s p B)

private theorem ec53842_1252_1_21253 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21241 c k s p B)

private theorem ec53842_1252_1_21254 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21241 c k s p B)

private theorem ec53842_1252_1_21255 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21241 c k s p B)

private theorem ec53842_1252_1_21257 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21241 c k s p B)

private theorem ec53842_1252_1_21258 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) ec53842_1252_1_576 ec53842_1252_1_5837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_5837) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21257 c k s p B ec53842_1252_1_576 ec53842_1252_1_5837

private theorem ec53842_1252_1_21259 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) ec53842_1252_1_2813 ec53842_1252_1_6112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2813) (Nat.mul n ec53842_1252_1_6112) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21257 c k s p B ec53842_1252_1_2813 ec53842_1252_1_6112

private theorem ec53842_1252_1_21264 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12450 s (ec53842_1252_1_19883 s p) (ec53842_1252_1_19911 s p) (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_12445 s (ec53842_1252_1_19883 s p)) (ec53842_1252_1_20028 s p) (ec53842_1252_1_20040 s p) (ec53842_1252_1_12384 s (ec53842_1252_1_19883 s p) (ec53842_1252_1_12496 s) (ec53842_1252_1_19978 s p) (ec53842_1252_1_20040 s p) (ec53842_1252_1_12461 s) (ec53842_1252_1_19935 s p) (ec53842_1252_1_20210 s p)) (ec53842_1252_1_20631 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_19999 s p)) (ec53842_1252_1_19872 s p)

private theorem ec53842_1252_1_21271 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_19923 s p) (ec53842_1252_1_20000 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_19857 p) (ec53842_1252_1_11840 s) (ec53842_1252_1_11855 s) (ec53842_1252_1_19923 s p) (ec53842_1252_1_20000 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_19918 p (ec53842_1252_1_11840 s)) (ec53842_1252_1_19923 s p) (ec53842_1252_1_20027 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_19857 p) (ec53842_1252_1_11840 s) (ec53842_1252_1_19939 p) (ec53842_1252_1_12164 s) (ec53842_1252_1_20027 s p) (ec53842_1252_1_19916 p) (ec53842_1252_1_11963 s) (ec53842_1252_1_11988 s (ec53842_1252_1_19939 p) ec53842_1252_1_576 (ec53842_1252_1_19939 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_19939 p)))) (ec53842_1252_1_12038 s (ec53842_1252_1_19857 p) (ec53842_1252_1_12164 s) (ec53842_1252_1_19939 p) (ec53842_1252_1_20027 s p) (ec53842_1252_1_11963 s) (ec53842_1252_1_19916 p) (ec53842_1252_1_12165 s (ec53842_1252_1_19939 p) (ec53842_1252_1_19939 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_19939 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_20000 s p)) (ec53842_1252_1_11784 s)

private theorem ec53842_1252_1_21317 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_1252_1_19999 s p) (ec53842_1252_1_20028 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) (ec53842_1252_1_21264 s p)

private theorem ec53842_1252_1_21320 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19923 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20000 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_19923 s p) (ec53842_1252_1_20000 s p) (ec53842_1252_1_21271 s p)

private theorem ec53842_1252_1_21327 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) d t :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)

private theorem ec53842_1252_1_21328 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)

private theorem ec53842_1252_1_21330 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5708 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)

private theorem ec53842_1252_1_21331 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5708 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)

private theorem ec53842_1252_1_21332 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21329 c k s p B)

private theorem ec53842_1252_1_21333 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21329 c k s p B)

private theorem ec53842_1252_1_21334 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21329 c k s p B)

private theorem ec53842_1252_1_21335 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21329 c k s p B)

private theorem ec53842_1252_1_21336 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21329 c k s p B)

private theorem ec53842_1252_1_21337 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21329 c k s p B)

private theorem ec53842_1252_1_21338 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21329 c k s p B)

private theorem ec53842_1252_1_21339 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21329 c k s p B)

private theorem ec53842_1252_1_21340 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21329 c k s p B)

private theorem ec53842_1252_1_21342 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) ec53842_1252_1_576 ec53842_1252_1_5867 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_5867) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21335 c k s p B ec53842_1252_1_576 ec53842_1252_1_5867

private theorem ec53842_1252_1_21344 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) ec53842_1252_1_2813 ec53842_1252_1_6055 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2813) (Nat.mul n ec53842_1252_1_6055) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21335 c k s p B ec53842_1252_1_2813 ec53842_1252_1_6055

private theorem ec53842_1252_1_21391 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)

private theorem ec53842_1252_1_21393 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) d t :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)

private theorem ec53842_1252_1_21395 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)

private theorem ec53842_1252_1_21398 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)

private theorem ec53842_1252_1_21404 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21411 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21413 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21416 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21417 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21418 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21419 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21421 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21424 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_576 ec53842_1252_1_7195 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_7195) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21418 c k s p B ec53842_1252_1_576 ec53842_1252_1_7195

private theorem ec53842_1252_1_21453 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_5537 (ec53842_1252_1_21194 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_5537 (ec53842_1252_1_12342 s) (ec53842_1252_1_21194 c k s p B) (ec53842_1252_1_21243 c k s p B)

private theorem ec53842_1252_1_21473 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_5555 (ec53842_1252_1_21321 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_5555 (ec53842_1252_1_12342 s) (ec53842_1252_1_21321 c k s p B) (ec53842_1252_1_21328 c k s p B)

private theorem ec53842_1252_1_21504 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_5436 (ec53842_1252_1_21132 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_5436 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21132 c k s p B) (ec53842_1252_1_21453 c k s p B)

private theorem ec53842_1252_1_21530 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6893 (ec53842_1252_1_21385 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6893 (ec53842_1252_1_12135 s) (ec53842_1252_1_21385 c k s p B) (ec53842_1252_1_21391 c k s p B)

private theorem ec53842_1252_1_21536 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_5359 (ec53842_1252_1_21289 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_5359 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21289 c k s p B) (ec53842_1252_1_21473 c k s p B)

private theorem ec53842_1252_1_21549 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_5226 (ec53842_1252_1_21109 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_5226 (ec53842_1252_1_12120 s) (ec53842_1252_1_21109 c k s p B) (ec53842_1252_1_21504 c k s p B)

private theorem ec53842_1252_1_21580 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_5089 (ec53842_1252_1_21096 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_5089 (ec53842_1252_1_11878 s) (ec53842_1252_1_21096 c k s p B) (ec53842_1252_1_21549 c k s p B)

private theorem ec53842_1252_1_21581 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) (ec53842_1252_1_11878 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5732 ec53842_1252_1_5089) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21246 c k s p B ec53842_1252_1_5089 (ec53842_1252_1_11878 s) (ec53842_1252_1_21096 c k s p B) (ec53842_1252_1_21549 c k s p B)

private theorem ec53842_1252_1_21582 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_5204 (ec53842_1252_1_21272 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_5204 (ec53842_1252_1_12120 s) (ec53842_1252_1_21272 c k s p B) (ec53842_1252_1_21536 c k s p B)

private theorem ec53842_1252_1_21604 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6851 (ec53842_1252_1_21383 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6851 (ec53842_1252_1_12743 s) (ec53842_1252_1_21383 c k s p B) (ec53842_1252_1_21530 c k s p B)

private theorem ec53842_1252_1_21612 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_4919 (ec53842_1252_1_21044 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_4919 (ec53842_1252_1_12299 s) (ec53842_1252_1_21044 c k s p B) (ec53842_1252_1_21580 c k s p B)

private theorem ec53842_1252_1_21623 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) (ec53842_1252_1_11878 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5708 ec53842_1252_1_5055) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21331 c k s p B ec53842_1252_1_5055 (ec53842_1252_1_11878 s) (ec53842_1252_1_21266 c k s p B) (ec53842_1252_1_21582 c k s p B)

private theorem ec53842_1252_1_21624 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_5055 (ec53842_1252_1_21266 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_5055 (ec53842_1252_1_11878 s) (ec53842_1252_1_21266 c k s p B) (ec53842_1252_1_21582 c k s p B)

private theorem ec53842_1252_1_21644 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) (ec53842_1252_1_11881 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5732 ec53842_1252_1_4803) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21246 c k s p B ec53842_1252_1_4803 (ec53842_1252_1_11881 s) (ec53842_1252_1_20990 c k s p B) (ec53842_1252_1_21612 c k s p B)

private theorem ec53842_1252_1_21645 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_4803 (ec53842_1252_1_20990 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_4803 (ec53842_1252_1_11881 s) (ec53842_1252_1_20990 c k s p B) (ec53842_1252_1_21612 c k s p B)

private theorem ec53842_1252_1_21670 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_4965 (ec53842_1252_1_21247 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_4965 (ec53842_1252_1_20065 s p) (ec53842_1252_1_21247 c k s p B) (ec53842_1252_1_21624 c k s p B)

private theorem ec53842_1252_1_21682 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_4671 (ec53842_1252_1_20940 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_4671 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20940 c k s p B) (ec53842_1252_1_21645 c k s p B)

private theorem ec53842_1252_1_21683 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6696 (ec53842_1252_1_21379 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6696 (ec53842_1252_1_12166 s) (ec53842_1252_1_21379 c k s p B) (ec53842_1252_1_21604 c k s p B)

private theorem ec53842_1252_1_21684 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_12166 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_6696) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_6696 (ec53842_1252_1_12166 s) (ec53842_1252_1_21379 c k s p B) (ec53842_1252_1_21604 c k s p B)

private theorem ec53842_1252_1_21711 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_4347 (ec53842_1252_1_20908 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_4347 (ec53842_1252_1_614 c) (ec53842_1252_1_20908 c k s p B) (ec53842_1252_1_21682 c k s p B)

private theorem ec53842_1252_1_21712 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) (ec53842_1252_1_11881 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5708 ec53842_1252_1_4833) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21331 c k s p B ec53842_1252_1_4833 (ec53842_1252_1_11881 s) (ec53842_1252_1_21221 c k s p B) (ec53842_1252_1_21670 c k s p B)

private theorem ec53842_1252_1_21713 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_4833 (ec53842_1252_1_21221 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_4833 (ec53842_1252_1_11881 s) (ec53842_1252_1_21221 c k s p B) (ec53842_1252_1_21670 c k s p B)

private theorem ec53842_1252_1_21734 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_4243 (ec53842_1252_1_20890 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_4243 (ec53842_1252_1_12278 s) (ec53842_1252_1_20890 c k s p B) (ec53842_1252_1_21711 c k s p B)

private theorem ec53842_1252_1_21740 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6599 (ec53842_1252_1_21373 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6599 (ec53842_1252_1_20183 s p) (ec53842_1252_1_21373 c k s p B) (ec53842_1252_1_21683 c k s p B)

private theorem ec53842_1252_1_21743 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_4655 (ec53842_1252_1_21152 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_4655 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21152 c k s p B) (ec53842_1252_1_21713 c k s p B)

private theorem ec53842_1252_1_21757 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_4019 (ec53842_1252_1_20776 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_4019 (ec53842_1252_1_20332 s p) (ec53842_1252_1_20776 c k s p B) (ec53842_1252_1_21734 c k s p B)

private theorem ec53842_1252_1_21769 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_4449 (ec53842_1252_1_21116 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_4449 (ec53842_1252_1_614 c) (ec53842_1252_1_21116 c k s p B) (ec53842_1252_1_21743 c k s p B)

private theorem ec53842_1252_1_21774 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_3909 (ec53842_1252_1_20683 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_3909 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20683 c k s p B) (ec53842_1252_1_21757 c k s p B)

private theorem ec53842_1252_1_21787 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_3621 (ec53842_1252_1_20475 c k s B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_3621 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20475 c k s B) (ec53842_1252_1_21774 c k s p B)

private theorem ec53842_1252_1_21788 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6454 (ec53842_1252_1_21371 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6454 (ec53842_1252_1_12281 s) (ec53842_1252_1_21371 c k s p B) (ec53842_1252_1_21740 c k s p B)

private theorem ec53842_1252_1_21795 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_4291 (ec53842_1252_1_21103 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_4291 (ec53842_1252_1_12278 s) (ec53842_1252_1_21103 c k s p B) (ec53842_1252_1_21769 c k s p B)

private theorem ec53842_1252_1_21805 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_3522 (ec53842_1252_1_20386 c k s B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_3522 (ec53842_1252_1_12419 s) (ec53842_1252_1_20386 c k s B) (ec53842_1252_1_21787 c k s p B)

private theorem ec53842_1252_1_21820 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_3171 (ec53842_1252_1_20230 c k s B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_3171 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20230 c k s B) (ec53842_1252_1_21805 c k s p B)

private theorem ec53842_1252_1_21824 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_4000 (ec53842_1252_1_21062 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_4000 (ec53842_1252_1_12098 s) (ec53842_1252_1_21062 c k s p B) (ec53842_1252_1_21795 c k s p B)

private theorem ec53842_1252_1_21832 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_3044 (ec53842_1252_1_19778 c k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_3044 (ec53842_1252_1_19984 s B) (ec53842_1252_1_19778 c k s) (ec53842_1252_1_21820 c k s p B)

private theorem ec53842_1252_1_21836 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6381 (ec53842_1252_1_21369 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6381 (ec53842_1252_1_12342 s) (ec53842_1252_1_21369 c k s p B) (ec53842_1252_1_21788 c k s p B)

private theorem ec53842_1252_1_21845 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_2756 (ec53842_1252_1_19784 c k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_2756 (ec53842_1252_1_12082 s) (ec53842_1252_1_19784 c k s) (ec53842_1252_1_21832 c k s p B)

private theorem ec53842_1252_1_21849 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_3898 (ec53842_1252_1_20927 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_3898 (ec53842_1252_1_20332 s p) (ec53842_1252_1_20927 c k s p B) (ec53842_1252_1_21824 c k s p B)

private theorem ec53842_1252_1_21856 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_2589 (ec53842_1252_1_19771 c k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_2589 (ec53842_1252_1_12414 k) (ec53842_1252_1_19771 c k s) (ec53842_1252_1_21845 c k s p B)

private theorem ec53842_1252_1_21869 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) (ec53842_1252_1_12169 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5732 ec53842_1252_1_2535) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21246 c k s p B ec53842_1252_1_2535 (ec53842_1252_1_12169 k) (ec53842_1252_1_19773 c k s) (ec53842_1252_1_21856 c k s p B)

private theorem ec53842_1252_1_21870 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_2535 (ec53842_1252_1_19773 c k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_2535 (ec53842_1252_1_12169 k) (ec53842_1252_1_19773 c k s) (ec53842_1252_1_21856 c k s p B)

private theorem ec53842_1252_1_21873 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_3653 (ec53842_1252_1_20885 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_3653 (ec53842_1252_1_19943 p) (ec53842_1252_1_20885 c k s p B) (ec53842_1252_1_21849 c k s p B)

private theorem ec53842_1252_1_21883 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6220 (ec53842_1252_1_21366 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6220 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21366 c k s p B) (ec53842_1252_1_21836 c k s p B)

private theorem ec53842_1252_1_21884 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_2182 (ec53842_1252_1_19779 c k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_2182 (ec53842_1252_1_11868 s) (ec53842_1252_1_19779 c k s) (ec53842_1252_1_21870 c k s p B)

private theorem ec53842_1252_1_21896 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_3479 (ec53842_1252_1_20804 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_3479 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20804 c k s p B) (ec53842_1252_1_21873 c k s p B)

private theorem ec53842_1252_1_21898 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_1857 (ec53842_1252_1_19681 c s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_1857 (ec53842_1252_1_11895 k) (ec53842_1252_1_19681 c s) (ec53842_1252_1_21884 c k s p B)

private theorem ec53842_1252_1_21909 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_1613 (ec53842_1252_1_13901 s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_1613 (ec53842_1252_1_6461 c) (ec53842_1252_1_13901 s) (ec53842_1252_1_21898 c k s p B)

private theorem ec53842_1252_1_21910 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) (ec53842_1252_1_6461 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5732 ec53842_1252_1_1613) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21246 c k s p B ec53842_1252_1_1613 (ec53842_1252_1_6461 c) (ec53842_1252_1_13901 s) (ec53842_1252_1_21898 c k s p B)

private theorem ec53842_1252_1_21915 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_3317 (ec53842_1252_1_20619 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_3317 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20619 c k s p B) (ec53842_1252_1_21896 c k s p B)

private theorem ec53842_1252_1_21919 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_1207 (ec53842_1252_1_13741 s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_1207 ec53842_1252_1_3009 (ec53842_1252_1_13741 s) (ec53842_1252_1_21909 c k s p B)

private theorem ec53842_1252_1_21923 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6092 (ec53842_1252_1_21364 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6092 (ec53842_1252_1_12120 s) (ec53842_1252_1_21364 c k s p B) (ec53842_1252_1_21883 c k s p B)

private theorem ec53842_1252_1_21929 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_641 (ec53842_1252_1_13186 s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_641 (ec53842_1252_1_12411 s) (ec53842_1252_1_13186 s) (ec53842_1252_1_21919 c k s p B)

private theorem ec53842_1252_1_21930 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_2946 (ec53842_1252_1_20552 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_2946 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20552 c k s p B) (ec53842_1252_1_21915 c k s p B)

private theorem ec53842_1252_1_21936 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_401 (ec53842_1252_1_12704 s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_401 ec53842_1252_1_2813 (ec53842_1252_1_12704 s) (ec53842_1252_1_21929 c k s p B)

private theorem ec53842_1252_1_21937 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5732 ec53842_1252_1_401) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21246 c k s p B ec53842_1252_1_401 ec53842_1252_1_2813 (ec53842_1252_1_12704 s) (ec53842_1252_1_21929 c k s p B)

private theorem ec53842_1252_1_21941 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_2853 (ec53842_1252_1_20467 c k s B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_2853 (ec53842_1252_1_19857 p) (ec53842_1252_1_20467 c k s B) (ec53842_1252_1_21930 c k s p B)

private theorem ec53842_1252_1_21942 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) ec53842_1252_1_240 ec53842_1252_1_1504 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21239 c k s p B ec53842_1252_1_240 (ec53842_1252_1_12288 s) ec53842_1252_1_1504 (ec53842_1252_1_21936 c k s p B)

private theorem ec53842_1252_1_21949 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_2705 (ec53842_1252_1_20390 c k s B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_2705 (ec53842_1252_1_12419 s) (ec53842_1252_1_20390 c k s B) (ec53842_1252_1_21941 c k s p B)

private theorem ec53842_1252_1_21950 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5732 (nat_lit 1)) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21246 c k s p B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6247538564456075083043115016763868285252403200)) (ec53842_1252_1_21942 c k s p B)

private theorem ec53842_1252_1_21953 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5915 (ec53842_1252_1_21362 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5915 (ec53842_1252_1_11878 s) (ec53842_1252_1_21362 c k s p B) (ec53842_1252_1_21923 c k s p B)

private theorem ec53842_1252_1_21959 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_5837) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21258 c k s p B (nat_lit 1048576) (ec53842_1252_1_21950 c k s p B)

private theorem ec53842_1252_1_21961 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_2491 (ec53842_1252_1_20232 c k s B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_2491 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20232 c k s B) (ec53842_1252_1_21949 c k s p B)

private theorem ec53842_1252_1_21968 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_2215 (ec53842_1252_1_19777 c k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_2215 (ec53842_1252_1_19984 s B) (ec53842_1252_1_19777 c k s) (ec53842_1252_1_21961 c k s p B)

private theorem ec53842_1252_1_21974 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5841 (ec53842_1252_1_21355 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5841 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21355 c k s p B) (ec53842_1252_1_21953 c k s p B)

private theorem ec53842_1252_1_21975 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_1833 (ec53842_1252_1_19789 c k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_1833 (ec53842_1252_1_12169 k) (ec53842_1252_1_19789 c k s) (ec53842_1252_1_21968 c k s p B)

private theorem ec53842_1252_1_21983 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_1376 (ec53842_1252_1_19790 c k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_1376 (ec53842_1252_1_11868 s) (ec53842_1252_1_19790 c k s) (ec53842_1252_1_21975 c k s p B)

private theorem ec53842_1252_1_21988 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_1073 (ec53842_1252_1_19743 c s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_1073 (ec53842_1252_1_11895 k) (ec53842_1252_1_19743 c s) (ec53842_1252_1_21983 c k s p B)

private theorem ec53842_1252_1_21989 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5708 ec53842_1252_1_1073) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21331 c k s p B ec53842_1252_1_1073 (ec53842_1252_1_11895 k) (ec53842_1252_1_19743 c s) (ec53842_1252_1_21983 c k s p B)

private theorem ec53842_1252_1_21992 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5692 (ec53842_1252_1_21349 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5692 (ec53842_1252_1_20294 s p) (ec53842_1252_1_21349 c k s p B) (ec53842_1252_1_21974 c k s p B)

private theorem ec53842_1252_1_21995 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_662 (ec53842_1252_1_13116 s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_662 (ec53842_1252_1_6461 c) (ec53842_1252_1_13116 s) (ec53842_1252_1_21988 c k s p B)

private theorem ec53842_1252_1_21999 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5708 ec53842_1252_1_357) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21331 c k s p B ec53842_1252_1_357 ec53842_1252_1_2813 (ec53842_1252_1_12802 s) (ec53842_1252_1_21995 c k s p B)

private theorem ec53842_1252_1_22000 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_357 (ec53842_1252_1_12802 s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_357 ec53842_1252_1_2813 (ec53842_1252_1_12802 s) (ec53842_1252_1_21995 c k s p B)

private theorem ec53842_1252_1_22003 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) ec53842_1252_1_76 ec53842_1252_1_1692 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21327 c k s p B ec53842_1252_1_76 (ec53842_1252_1_12288 s) ec53842_1252_1_1692 (ec53842_1252_1_22000 c k s p B)

private theorem ec53842_1252_1_22005 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5489 (ec53842_1252_1_21347 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5489 (ec53842_1252_1_11881 s) (ec53842_1252_1_21347 c k s p B) (ec53842_1252_1_21992 c k s p B)

private theorem ec53842_1252_1_22008 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5708 (nat_lit 1)) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21331 c k s p B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 190658605344196358897279427811492541235300)) (ec53842_1252_1_22003 c k s p B)

private theorem ec53842_1252_1_22010 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_5867) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21342 c k s p B (nat_lit 1048576) (ec53842_1252_1_22008 c k s p B)

private theorem ec53842_1252_1_22013 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5442 (ec53842_1252_1_21343 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5442 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21343 c k s p B) (ec53842_1252_1_22005 c k s p B)

private theorem ec53842_1252_1_22017 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5282 (ec53842_1252_1_21326 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5282 (ec53842_1252_1_614 c) (ec53842_1252_1_21326 c k s p B) (ec53842_1252_1_22013 c k s p B)

private theorem ec53842_1252_1_22023 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5125 (ec53842_1252_1_21322 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5125 (ec53842_1252_1_11914 s) (ec53842_1252_1_21322 c k s p B) (ec53842_1252_1_22017 c k s p B)

private theorem ec53842_1252_1_22027 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4988 (ec53842_1252_1_21315 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4988 (ec53842_1252_1_12278 s) (ec53842_1252_1_21315 c k s p B) (ec53842_1252_1_22023 c k s p B)

private theorem ec53842_1252_1_22038 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20525 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_7507 ec53842_1252_1_9785) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21252 c k s p B (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20525 c s p B) ec53842_1252_1_7507 ec53842_1252_1_9785 (ec53842_1252_1_21242 c k s p B ec53842_1252_1_3621 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20475 c k s B) (ec53842_1252_1_21774 c k s p B)) (ec53842_1252_1_21251 c k s p B (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20332 s p) ec53842_1252_1_7582 ec53842_1252_1_7681 (ec53842_1252_1_21246 c k s p B ec53842_1252_1_3909 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20683 c k s p B) (ec53842_1252_1_21757 c k s p B)) (ec53842_1252_1_21246 c k s p B ec53842_1252_1_4019 (ec53842_1252_1_20332 s p) (ec53842_1252_1_20776 c k s p B) (ec53842_1252_1_21734 c k s p B)))

private theorem ec53842_1252_1_22041 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4814 (ec53842_1252_1_21297 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4814 (ec53842_1252_1_11838 s) (ec53842_1252_1_21297 c k s p B) (ec53842_1252_1_22027 c k s p B)

private theorem ec53842_1252_1_22045 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) ec53842_1252_1_11114 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_9646 ec53842_1252_1_11114) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_9646 ec53842_1252_1_11114 Bool.false Bool.false (ec53842_1252_1_21337 c k s p B ec53842_1252_1_9588 Bool.false (nat_lit 26214399) (ec53842_1252_1_21336 c k s p B (ec53842_1252_1_12370 s) (ec53842_1252_1_12419 s) ec53842_1252_1_7757 ec53842_1252_1_6896 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_21329 c k s p B) (ec53842_1252_1_12278 s) ec53842_1252_1_7757 (ec53842_1252_1_21331 c k s p B ec53842_1252_1_4291 (ec53842_1252_1_12278 s) (ec53842_1252_1_21103 c k s p B) (ec53842_1252_1_21769 c k s p B))) (ec53842_1252_1_21331 c k s p B ec53842_1252_1_2705 (ec53842_1252_1_12419 s) (ec53842_1252_1_20390 c k s B) (ec53842_1252_1_21941 c k s p B)) (ec53842_1252_1_12341 s)))

private theorem ec53842_1252_1_22070 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_9987 ec53842_1252_1_10203) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_9987 ec53842_1252_1_10203 Bool.false Bool.false (ec53842_1252_1_21337 c k s p B ec53842_1252_1_9958 Bool.false (nat_lit 26214399) (ec53842_1252_1_21333 c k s p B (ec53842_1252_1_12278 s) (ec53842_1252_1_11881 s) ec53842_1252_1_7739 ec53842_1252_1_7977 (ec53842_1252_1_21330 c k s p B ec53842_1252_1_4291 (ec53842_1252_1_12278 s) (ec53842_1252_1_21103 c k s p B) (ec53842_1252_1_21769 c k s p B)) (ec53842_1252_1_21712 c k s p B) (ec53842_1252_1_12064 s))) (ec53842_1252_1_21337 c k s p B ec53842_1252_1_10166 Bool.false (nat_lit 438086664191999) (ec53842_1252_1_21336 c k s p B (ec53842_1252_1_12198 s) (ec53842_1252_1_12120 s) ec53842_1252_1_8208 ec53842_1252_1_8179 (ec53842_1252_1_21334 c k s p B (ec53842_1252_1_11878 s) ec53842_1252_1_8133 (nat_lit 90) (ec53842_1252_1_21330 c k s p B ec53842_1252_1_5055 (ec53842_1252_1_11878 s) (ec53842_1252_1_21266 c k s p B) (ec53842_1252_1_21582 c k s p B))) (ec53842_1252_1_21331 c k s p B ec53842_1252_1_5204 (ec53842_1252_1_12120 s) (ec53842_1252_1_21272 c k s p B) (ec53842_1252_1_21536 c k s p B)) (ec53842_1252_1_12570 s)))

private theorem ec53842_1252_1_22076 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12288 s) (ec53842_1252_1_11868 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_6734 ec53842_1252_1_5959) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21254 c k s p B (ec53842_1252_1_11868 s) (ec53842_1252_1_12288 s) ec53842_1252_1_6734 ec53842_1252_1_5959 (ec53842_1252_1_21242 c k s p B ec53842_1252_1_2182 (ec53842_1252_1_11868 s) (ec53842_1252_1_19779 c k s) (ec53842_1252_1_21870 c k s p B)) (ec53842_1252_1_21246 c k s p B ec53842_1252_1_240 (ec53842_1252_1_12288 s) ec53842_1252_1_1504 (ec53842_1252_1_21936 c k s p B))

private theorem ec53842_1252_1_22077 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LE.le Real Real.instLE ec53842_1252_1_3291 (ec53842_1252_1_6461 c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_6443 ec53842_1252_1_6501) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21255 c k s p B ec53842_1252_1_3291 (ec53842_1252_1_6461 c) ec53842_1252_1_6443 ec53842_1252_1_6501 (ec53842_1252_1_21249 c k s p B ec53842_1252_1_3009 ec53842_1252_1_6325 (nat_lit 1048576) (ec53842_1252_1_21242 c k s p B ec53842_1252_1_1207 ec53842_1252_1_3009 (ec53842_1252_1_13741 s) (ec53842_1252_1_21909 c k s p B))) (ec53842_1252_1_21910 c k s p B)

private theorem ec53842_1252_1_22078 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_6734 ec53842_1252_1_5959) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22076 c k s p B (ec53842_1252_1_12054 s)

private theorem ec53842_1252_1_22080 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_6443 ec53842_1252_1_6501) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22077 c k s p B (ec53842_1252_1_6569 c ec53842_1252_1_3009 (ec53842_1252_1_6533 c (ec53842_1252_1_988 c) ec53842_1252_1_3276 (ec53842_1252_1_10085 c))).1

private theorem ec53842_1252_1_22095 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11881 s) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7977 ec53842_1252_1_5934) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21339 c k s p B (ec53842_1252_1_11881 s) ec53842_1252_1_965 ec53842_1252_1_7977 ec53842_1252_1_5934 (ec53842_1252_1_21712 c k s p B) (ec53842_1252_1_22010 c k s p B)

private theorem ec53842_1252_1_22097 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12169 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_6855 ec53842_1252_1_5987) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21251 c k s p B (ec53842_1252_1_12169 k) ec53842_1252_1_965 ec53842_1252_1_6855 ec53842_1252_1_5987 (ec53842_1252_1_21869 c k s p B) (ec53842_1252_1_21959 c k s p B)

private theorem ec53842_1252_1_22098 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_5899 ec53842_1252_1_6855) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21248 c k s p B ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_5899 ec53842_1252_1_6855 (ec53842_1252_1_21249 c k s p B ec53842_1252_1_576 ec53842_1252_1_5835 (nat_lit 18446744073709551616) (ec53842_1252_1_21242 c k s p B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6247538564456075083043115016763868285252403200)) (ec53842_1252_1_21942 c k s p B))) (ec53842_1252_1_21869 c k s p B)

private theorem ec53842_1252_1_22099 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4620 (ec53842_1252_1_21276 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4620 (ec53842_1252_1_12219 s) (ec53842_1252_1_21276 c k s p B) (ec53842_1252_1_22041 c k s p B)

private theorem ec53842_1252_1_22102 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec53842_1252_1_8971) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21250 c k s p B ec53842_1252_1_8971 Bool.false (nat_lit 858993459199) (ec53842_1252_1_22078 c k s p B)

private theorem ec53842_1252_1_22103 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_5899 ec53842_1252_1_6855) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22098 c k s p B (ec53842_1252_1_19994 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_22104 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.mul (Nat.succ (nat_lit 819199)) ec53842_1252_1_9033) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21250 c k s p B ec53842_1252_1_9033 Bool.false (nat_lit 819199) (ec53842_1252_1_22080 c k s p B)

private theorem ec53842_1252_1_22118 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LE.le Real Real.instLE (ec53842_1252_1_939 c) (ec53842_1252_1_6461 c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_7916 ec53842_1252_1_6191) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21338 c k s p B (ec53842_1252_1_939 c) (ec53842_1252_1_6461 c) ec53842_1252_1_7916 ec53842_1252_1_6191 (ec53842_1252_1_21334 c k s p B (ec53842_1252_1_614 c) ec53842_1252_1_7840 (nat_lit 1048576) (ec53842_1252_1_21330 c k s p B ec53842_1252_1_4449 (ec53842_1252_1_614 c) (ec53842_1252_1_21116 c k s p B) (ec53842_1252_1_21743 c k s p B))) (ec53842_1252_1_21331 c k s p B ec53842_1252_1_662 (ec53842_1252_1_6461 c) (ec53842_1252_1_13116 s) (ec53842_1252_1_21988 c k s p B))

private theorem ec53842_1252_1_22119 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_7916 ec53842_1252_1_6191) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22118 c k s p B (ec53842_1252_1_11045 c)

private theorem ec53842_1252_1_22132 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.mul (Nat.succ (nat_lit 84669936053378078474239974)) ec53842_1252_1_9019) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21250 c k s p B ec53842_1252_1_9019 Bool.true (nat_lit 84669936053378078474239974) (ec53842_1252_1_22103 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_22145 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_1252_1_9459) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21337 c k s p B ec53842_1252_1_9459 Bool.false (nat_lit 24) (ec53842_1252_1_22119 c k s p B)

private theorem ec53842_1252_1_22172 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) ec53842_1252_1_10616 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_9501 ec53842_1252_1_10616) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_9501 ec53842_1252_1_10616 Bool.false Bool.true (ec53842_1252_1_22145 c k s p B)

private theorem ec53842_1252_1_22174 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12411 s) ec53842_1252_1_3101) (Nat.add ec53842_1252_1_6275 ec53842_1252_1_6176) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21251 c k s p B (ec53842_1252_1_12411 s) ec53842_1252_1_3101 ec53842_1252_1_6275 ec53842_1252_1_6176 (ec53842_1252_1_21246 c k s p B ec53842_1252_1_641 (ec53842_1252_1_12411 s) (ec53842_1252_1_13186 s) (ec53842_1252_1_21919 c k s p B)) (ec53842_1252_1_21259 c k s p B (nat_lit 3) (ec53842_1252_1_21937 c k s p B))

private theorem ec53842_1252_1_22179 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4373 (ec53842_1252_1_21270 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4373 (ec53842_1252_1_12080 s) (ec53842_1252_1_21270 c k s p B) (ec53842_1252_1_22099 c k s p B)

private theorem ec53842_1252_1_22198 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20136 c s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_7391 ec53842_1252_1_9950) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21333 c k s p B (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20136 c s B) ec53842_1252_1_7391 ec53842_1252_1_9950 (ec53842_1252_1_21330 c k s p B ec53842_1252_1_3479 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20804 c k s p B) (ec53842_1252_1_21873 c k s p B)) (ec53842_1252_1_21339 c k s p B (ec53842_1252_1_614 c) (ec53842_1252_1_20054 s B) ec53842_1252_1_7868 ec53842_1252_1_7897 (ec53842_1252_1_21331 c k s p B ec53842_1252_1_4449 (ec53842_1252_1_614 c) (ec53842_1252_1_21116 c k s p B) (ec53842_1252_1_21743 c k s p B)) (ec53842_1252_1_21331 c k s p B ec53842_1252_1_4655 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21152 c k s p B) (ec53842_1252_1_21713 c k s p B)))

private theorem ec53842_1252_1_22204 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_20332 s p)) (ec53842_1252_1_5768 ec53842_1252_1_4019) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (Nat.add (Nat.add ec53842_1252_1_11635 ec53842_1252_1_11678) (Nat.mul (Nat.succ n) (Nat.add (ec53842_1252_1_5768 ec53842_1252_1_4019) (Nat.add ec53842_1252_1_6275 ec53842_1252_1_6176))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) (Nat.add ec53842_1252_1_11635 ec53842_1252_1_11678) Bool.true → @LT.lt Real Real.instLT (ec53842_1252_1_12675 s) (ec53842_1252_1_20332 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) (Nat.add ec53842_1252_1_11635 ec53842_1252_1_11678) (ec53842_1252_1_12675 s) (ec53842_1252_1_20332 s p) (Nat.add ec53842_1252_1_6275 ec53842_1252_1_6176) (ec53842_1252_1_5768 ec53842_1252_1_4019) (ec53842_1252_1_22174 c k s p B)

private theorem ec53842_1252_1_22238 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_19984 s B) (ec53842_1252_1_20493 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_6735 ec53842_1252_1_7259) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21340 c k s p B (ec53842_1252_1_19984 s B) (ec53842_1252_1_20493 c s p B) ec53842_1252_1_6735 ec53842_1252_1_7259 (ec53842_1252_1_21330 c k s p B ec53842_1252_1_2215 (ec53842_1252_1_19984 s B) (ec53842_1252_1_19777 c k s) (ec53842_1252_1_21961 c k s p B)) (ec53842_1252_1_21331 c k s p B ec53842_1252_1_3317 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20619 c k s p B) (ec53842_1252_1_21896 c k s p B))

private theorem ec53842_1252_1_22245 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_20332 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_4293) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_4293 (ec53842_1252_1_20332 s p) (ec53842_1252_1_21206 c k s p B) (ec53842_1252_1_22179 c k s p B)

private theorem ec53842_1252_1_22246 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_20332 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_4293) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_4293 (ec53842_1252_1_20332 s p) (ec53842_1252_1_21206 c k s p B) (ec53842_1252_1_22179 c k s p B)

private theorem ec53842_1252_1_22247 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4293 (ec53842_1252_1_21206 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4293 (ec53842_1252_1_20332 s p) (ec53842_1252_1_21206 c k s p B) (ec53842_1252_1_22179 c k s p B)

private theorem ec53842_1252_1_22266 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT ec53842_1252_1_3016 ec53842_1252_1_956 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_6238 ec53842_1252_1_5962) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21248 c k s p B ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_6238 ec53842_1252_1_5962 (ec53842_1252_1_21249 c k s p B ec53842_1252_1_2813 ec53842_1252_1_6102 (nat_lit 100) (ec53842_1252_1_21242 c k s p B ec53842_1252_1_401 ec53842_1252_1_2813 (ec53842_1252_1_12704 s) (ec53842_1252_1_21929 c k s p B))) (ec53842_1252_1_21258 c k s p B (nat_lit 70) (ec53842_1252_1_21950 c k s p B))

private theorem ec53842_1252_1_22267 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_6238 ec53842_1252_1_5962) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22266 c k s p B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec53842_1252_1_22272 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_19984 s B) (ec53842_1252_1_20005 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_9569 ec53842_1252_1_7168) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21254 c k s p B (ec53842_1252_1_20005 s B) (ec53842_1252_1_19984 s B) ec53842_1252_1_9569 ec53842_1252_1_7168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_21241 c k s p B) (ec53842_1252_1_19811 s B) (ec53842_1252_1_12419 s) ec53842_1252_1_7318 ec53842_1252_1_7406 (ec53842_1252_1_21242 c k s p B ec53842_1252_1_3171 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20230 c k s B) (ec53842_1252_1_21805 c k s p B)) (ec53842_1252_1_21242 c k s p B ec53842_1252_1_3522 (ec53842_1252_1_12419 s) (ec53842_1252_1_20386 c k s B) (ec53842_1252_1_21787 c k s p B))) (ec53842_1252_1_21246 c k s p B ec53842_1252_1_3044 (ec53842_1252_1_19984 s B) (ec53842_1252_1_19778 c k s) (ec53842_1252_1_21820 c k s p B))

private theorem ec53842_1252_1_22280 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_9569 ec53842_1252_1_7168) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22272 c k s p B (ec53842_1252_1_20543 s B hB)

private theorem ec53842_1252_1_22288 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.mul (Nat.succ (nat_lit 34359738367)) ec53842_1252_1_8755) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21250 c k s p B ec53842_1252_1_8755 Bool.true (nat_lit 34359738367) (ec53842_1252_1_22267 c k s p B)

private theorem ec53842_1252_1_22289 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_20332 s p))) (Nat.mul (nat_lit 65536) ec53842_1252_1_8542) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21421 c k s p B (ec53842_1252_1_20332 s p) ec53842_1252_1_8542 (nat_lit 65536) (ec53842_1252_1_22245 c k s p B)

private theorem ec53842_1252_1_22293 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec53842_1252_1_10488) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21250 c k s p B ec53842_1252_1_10488 Bool.false (nat_lit 858993459199) (ec53842_1252_1_22280 c k s p B hB)

private theorem ec53842_1252_1_22296 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19811 s B) (ec53842_1252_1_12419 s))) (Nat.add ec53842_1252_1_6796 ec53842_1252_1_6902) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_21329 c k s p B) (ec53842_1252_1_19811 s B) (ec53842_1252_1_12419 s) ec53842_1252_1_6796 ec53842_1252_1_6902 (ec53842_1252_1_21330 c k s p B ec53842_1252_1_2491 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20232 c k s B) (ec53842_1252_1_21949 c k s p B)) (ec53842_1252_1_21330 c k s p B ec53842_1252_1_2705 (ec53842_1252_1_12419 s) (ec53842_1252_1_20390 c k s B) (ec53842_1252_1_21941 c k s p B))

private theorem ec53842_1252_1_22302 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_9791 ec53842_1252_1_9981) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_9791 ec53842_1252_1_9981 Bool.false Bool.false (ec53842_1252_1_21250 c k s p B ec53842_1252_1_9756 Bool.false (nat_lit 858993459199) (ec53842_1252_1_21254 c k s p B (ec53842_1252_1_12370 s) (ec53842_1252_1_12419 s) ec53842_1252_1_7782 ec53842_1252_1_7380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_21241 c k s p B) (ec53842_1252_1_12278 s) ec53842_1252_1_7782 (ec53842_1252_1_21246 c k s p B ec53842_1252_1_4243 (ec53842_1252_1_12278 s) (ec53842_1252_1_20890 c k s p B) (ec53842_1252_1_21711 c k s p B))) (ec53842_1252_1_21246 c k s p B ec53842_1252_1_3522 (ec53842_1252_1_12419 s) (ec53842_1252_1_20386 c k s B) (ec53842_1252_1_21787 c k s p B)) (ec53842_1252_1_12341 s))) (ec53842_1252_1_21250 c k s p B ec53842_1252_1_9952 Bool.false (nat_lit 858993459199) (ec53842_1252_1_21252 c k s p B (ec53842_1252_1_12278 s) (ec53842_1252_1_11881 s) ec53842_1252_1_7761 ec53842_1252_1_7962 (ec53842_1252_1_21242 c k s p B ec53842_1252_1_4243 (ec53842_1252_1_12278 s) (ec53842_1252_1_20890 c k s p B) (ec53842_1252_1_21711 c k s p B)) (ec53842_1252_1_21644 c k s p B) (ec53842_1252_1_12064 s)))

private theorem ec53842_1252_1_22307 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_20150 c s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_4099) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_4099 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_21122 c k s p B) (ec53842_1252_1_22247 c k s p B)

private theorem ec53842_1252_1_22308 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_20150 c s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_4099) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_4099 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_21122 c k s p B) (ec53842_1252_1_22247 c k s p B)

private theorem ec53842_1252_1_22309 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4099 (ec53842_1252_1_21122 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4099 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_21122 c k s p B) (ec53842_1252_1_22247 c k s p B)

private theorem ec53842_1252_1_22321 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (ec53842_1252_1_19984 s B) ec53842_1252_1_6691 → @Eq Real (ec53842_1252_1_19984 s B) (ec53842_1252_1_20005 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_9316 ec53842_1252_1_6691) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21336 c k s p B (ec53842_1252_1_20005 s B) (ec53842_1252_1_19984 s B) ec53842_1252_1_9316 ec53842_1252_1_6691 (ec53842_1252_1_22296 c k s p B)

private theorem ec53842_1252_1_22330 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20288 s p) ec53842_1252_1_965) ec53842_1252_1_9951 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_20332 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20288 s p) ec53842_1252_1_965) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8593 ec53842_1252_1_9951) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21417 c k s p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_20332 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20288 s p) ec53842_1252_1_965) ec53842_1252_1_8593 ec53842_1252_1_9951 (ec53842_1252_1_22289 c k s p B)

private theorem ec53842_1252_1_22335 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12410 s) (ec53842_1252_1_12230 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_8254 ec53842_1252_1_9444) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21340 c k s p B (ec53842_1252_1_12410 s) (ec53842_1252_1_12230 s) ec53842_1252_1_8254 ec53842_1252_1_9444 (ec53842_1252_1_21334 c k s p B (ec53842_1252_1_12120 s) ec53842_1252_1_8204 (nat_lit 65536) (ec53842_1252_1_21330 c k s p B ec53842_1252_1_5204 (ec53842_1252_1_12120 s) (ec53842_1252_1_21272 c k s p B) (ec53842_1252_1_21536 c k s p B))) (ec53842_1252_1_22095 c k s p B)

private theorem ec53842_1252_1_22336 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_8254 ec53842_1252_1_9444) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22335 c k s p B (ec53842_1252_1_13000 s)

private theorem ec53842_1252_1_22347 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_20136 c s B) ec53842_1252_1_10551 → @Eq Real (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20136 c s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8491 ec53842_1252_1_10551) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20136 c s B) ec53842_1252_1_8491 ec53842_1252_1_10551 (ec53842_1252_1_22307 c k s p B)

private theorem ec53842_1252_1_22348 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_20332 s p) ec53842_1252_1_8554 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20332 s p)) (Nat.add ec53842_1252_1_8483 ec53842_1252_1_8554) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21404 c k s p B (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20332 s p) ec53842_1252_1_8483 ec53842_1252_1_8554 (ec53842_1252_1_22308 c k s p B)

private theorem ec53842_1252_1_22358 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_20493 c s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_3947) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_3947 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20935 c k s p B) (ec53842_1252_1_22309 c k s p B)

private theorem ec53842_1252_1_22359 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_20493 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_3947) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_3947 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20935 c k s p B) (ec53842_1252_1_22309 c k s p B)

private theorem ec53842_1252_1_22360 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3947 (ec53842_1252_1_20935 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3947 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20935 c k s p B) (ec53842_1252_1_22309 c k s p B)

private theorem ec53842_1252_1_22364 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.mul (Nat.succ (nat_lit 6684671999)) ec53842_1252_1_10587) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21337 c k s p B ec53842_1252_1_10587 Bool.true (nat_lit 6684671999) (ec53842_1252_1_22336 c k s p B)

private theorem ec53842_1252_1_22388 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_20525 c s p B) ec53842_1252_1_10335 → @Eq Real (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20525 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8417 ec53842_1252_1_10335) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20525 c s p B) ec53842_1252_1_8417 ec53842_1252_1_10335 (ec53842_1252_1_22358 c k s p B)

private theorem ec53842_1252_1_22390 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_20288 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_3758) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_3758 (ec53842_1252_1_20288 s p) (ec53842_1252_1_20851 c k s p B) (ec53842_1252_1_22360 c k s p B)

private theorem ec53842_1252_1_22391 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3758 (ec53842_1252_1_20851 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3758 (ec53842_1252_1_20288 s p) (ec53842_1252_1_20851 c k s p B) (ec53842_1252_1_22360 c k s p B)

private theorem ec53842_1252_1_22395 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20019 s p) ec53842_1252_1_2992) (Nat.add ec53842_1252_1_7140 ec53842_1252_1_6211) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21339 c k s p B (ec53842_1252_1_20019 s p) ec53842_1252_1_2992 ec53842_1252_1_7140 ec53842_1252_1_6211 (ec53842_1252_1_21331 c k s p B ec53842_1252_1_2946 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20552 c k s p B) (ec53842_1252_1_21915 c k s p B)) (ec53842_1252_1_21344 c k s p B (nat_lit 2) (ec53842_1252_1_21999 c k s p B))

private theorem ec53842_1252_1_22448 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_20332 s p)) (ec53842_1252_1_5763 ec53842_1252_1_3898) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (Nat.add (Nat.add ec53842_1252_1_11642 ec53842_1252_1_11671) (Nat.mul (Nat.succ n) (Nat.add (ec53842_1252_1_5763 ec53842_1252_1_3898) (Nat.add ec53842_1252_1_7140 ec53842_1252_1_6211))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) (Nat.add ec53842_1252_1_11642 ec53842_1252_1_11671) Bool.true → @LT.lt Real Real.instLT (ec53842_1252_1_20104 s p) (ec53842_1252_1_20332 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) (Nat.add ec53842_1252_1_11642 ec53842_1252_1_11671) (ec53842_1252_1_20104 s p) (ec53842_1252_1_20332 s p) (Nat.add ec53842_1252_1_7140 ec53842_1252_1_6211) (ec53842_1252_1_5763 ec53842_1252_1_3898) (ec53842_1252_1_22395 c k s p B)

private theorem ec53842_1252_1_22457 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_965 ec53842_1252_1_7324 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20288 s p) ec53842_1252_1_965) (Nat.add ec53842_1252_1_8323 ec53842_1252_1_7324) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21404 c k s p B (ec53842_1252_1_20288 s p) ec53842_1252_1_965 ec53842_1252_1_8323 ec53842_1252_1_7324 (ec53842_1252_1_22390 c k s p B)

private theorem ec53842_1252_1_22462 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_19923 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_3441) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_3441 (ec53842_1252_1_19923 s p) (ec53842_1252_1_20785 c k s p B) (ec53842_1252_1_22391 c k s p B)

private theorem ec53842_1252_1_22464 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3441 (ec53842_1252_1_20785 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3441 (ec53842_1252_1_19923 s p) (ec53842_1252_1_20785 c k s p B) (ec53842_1252_1_22391 c k s p B)

private theorem ec53842_1252_1_22495 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21329 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19857 p) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7092 ec53842_1252_1_5934) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21339 c k s p B (ec53842_1252_1_19857 p) ec53842_1252_1_965 ec53842_1252_1_7092 ec53842_1252_1_5934 (ec53842_1252_1_21331 c k s p B ec53842_1252_1_2853 (ec53842_1252_1_19857 p) (ec53842_1252_1_20467 c k s B) (ec53842_1252_1_21930 c k s p B)) (ec53842_1252_1_22010 c k s p B)

private theorem ec53842_1252_1_22498 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_1252_1_19923 s p))) (Nat.mul (nat_lit 4) ec53842_1252_1_8253) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21421 c k s p B (ec53842_1252_1_19923 s p) ec53842_1252_1_8253 (nat_lit 4) (ec53842_1252_1_22462 c k s p B)

private theorem ec53842_1252_1_22504 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3209 (ec53842_1252_1_20749 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3209 (ec53842_1252_1_12419 s) (ec53842_1252_1_20749 c k s p B) (ec53842_1252_1_22464 c k s p B)

private theorem ec53842_1252_1_22505 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12419 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_3209) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_3209 (ec53842_1252_1_12419 s) (ec53842_1252_1_20749 c k s p B) (ec53842_1252_1_22464 c k s p B)

private theorem ec53842_1252_1_22528 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_20288 s p) ec53842_1252_1_8323 → @LT.lt Real Real.instLT (ec53842_1252_1_20038 s p) (ec53842_1252_1_20288 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8363 ec53842_1252_1_8323) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21417 c k s p B (ec53842_1252_1_20038 s p) (ec53842_1252_1_20288 s p) ec53842_1252_1_8363 ec53842_1252_1_8323 (ec53842_1252_1_22498 c k s p B)

private theorem ec53842_1252_1_22533 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) (ec53842_1252_1_11895 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_6187 ec53842_1252_1_6342) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21340 c k s p B (ec53842_1252_1_6461 c) (ec53842_1252_1_11895 k) ec53842_1252_1_6187 ec53842_1252_1_6342 (ec53842_1252_1_21330 c k s p B ec53842_1252_1_662 (ec53842_1252_1_6461 c) (ec53842_1252_1_13116 s) (ec53842_1252_1_21988 c k s p B)) (ec53842_1252_1_21989 c k s p B)

private theorem ec53842_1252_1_22534 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_6187 ec53842_1252_1_6342) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22533 c k s p B (ec53842_1252_1_19959 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_22541 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_19973 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_3052) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_3052 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20681 c k s p B) (ec53842_1252_1_22504 c k s p B)

private theorem ec53842_1252_1_22542 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3052 (ec53842_1252_1_20681 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3052 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20681 c k s p B) (ec53842_1252_1_22504 c k s p B)

private theorem ec53842_1252_1_22552 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (Nat.add (Nat.add ec53842_1252_1_11635 ec53842_1252_1_11678) (Nat.mul (Nat.succ n) (Nat.add (ec53842_1252_1_5768 ec53842_1252_1_4019) (Nat.add ec53842_1252_1_6275 ec53842_1252_1_6176))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) (Nat.add ec53842_1252_1_11635 ec53842_1252_1_11678) Bool.true → @LT.lt Real Real.instLT (ec53842_1252_1_12675 s) (ec53842_1252_1_20332 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22204 c k s p B (ec53842_1252_1_21242 c k s p B ec53842_1252_1_4019 (ec53842_1252_1_20332 s p) (ec53842_1252_1_20776 c k s p B) (ec53842_1252_1_21734 c k s p B))

private theorem ec53842_1252_1_22553 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (Nat.add (Nat.add ec53842_1252_1_11635 ec53842_1252_1_11678) (Nat.mul (Nat.succ (nat_lit 858993459199)) (Nat.add (ec53842_1252_1_5768 ec53842_1252_1_4019) (Nat.add ec53842_1252_1_6275 ec53842_1252_1_6176))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) (Nat.add ec53842_1252_1_11635 ec53842_1252_1_11678) Bool.true → @LT.lt Real Real.instLT (ec53842_1252_1_12675 s) (ec53842_1252_1_20332 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22552 c k s p B (nat_lit 858993459199)

private theorem ec53842_1252_1_22554 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) (Nat.add ec53842_1252_1_11635 ec53842_1252_1_11678) Bool.true → @LT.lt Real Real.instLT (ec53842_1252_1_12675 s) (ec53842_1252_1_20332 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22553 c k s p B (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_22559 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12288 s) (ec53842_1252_1_11868 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_6506 ec53842_1252_1_5955) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21336 c k s p B (ec53842_1252_1_11868 s) (ec53842_1252_1_12288 s) ec53842_1252_1_6506 ec53842_1252_1_5955 (ec53842_1252_1_21330 c k s p B ec53842_1252_1_1376 (ec53842_1252_1_11868 s) (ec53842_1252_1_19790 c k s) (ec53842_1252_1_21975 c k s p B)) (ec53842_1252_1_21331 c k s p B ec53842_1252_1_76 (ec53842_1252_1_12288 s) ec53842_1252_1_1692 (ec53842_1252_1_22000 c k s p B))

private theorem ec53842_1252_1_22560 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_6506 ec53842_1252_1_5955) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22559 c k s p B (ec53842_1252_1_12054 s)

private theorem ec53842_1252_1_22561 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_1252_1_8931) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21337 c k s p B ec53842_1252_1_8931 Bool.true (nat_lit 24) (ec53842_1252_1_22534 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_22574 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_5980 ec53842_1252_1_6566) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21340 c k s p B ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_5980 ec53842_1252_1_6566 (ec53842_1252_1_21334 c k s p B ec53842_1252_1_576 ec53842_1252_1_5792 (nat_lit 18446744073709551616) (ec53842_1252_1_21330 c k s p B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 190658605344196358897279427811492541235300)) (ec53842_1252_1_22003 c k s p B))) (ec53842_1252_1_21331 c k s p B ec53842_1252_1_1833 (ec53842_1252_1_12169 k) (ec53842_1252_1_19789 c k s) (ec53842_1252_1_21968 c k s p B))

private theorem ec53842_1252_1_22575 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.mul (Nat.succ (nat_lit 26214399)) ec53842_1252_1_8891) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21337 c k s p B ec53842_1252_1_8891 Bool.false (nat_lit 26214399) (ec53842_1252_1_22560 c k s p B)

private theorem ec53842_1252_1_22576 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_5980 ec53842_1252_1_6566) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22574 c k s p B (ec53842_1252_1_19994 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_22577 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_19811 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_2897) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_2897 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20643 c k s p B) (ec53842_1252_1_22542 c k s p B)

private theorem ec53842_1252_1_22578 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_2897 (ec53842_1252_1_20643 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_2897 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20643 c k s p B) (ec53842_1252_1_22542 c k s p B)

private theorem ec53842_1252_1_22579 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_19811 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_2897) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_2897 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20643 c k s p B) (ec53842_1252_1_22542 c k s p B)

private theorem ec53842_1252_1_22580 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) ec53842_1252_1_9921 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_8989 ec53842_1252_1_9921) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_8989 ec53842_1252_1_9921 Bool.true Bool.true (ec53842_1252_1_22561 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_22581 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20525 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_7270 ec53842_1252_1_9680) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21333 c k s p B (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20525 c s p B) ec53842_1252_1_7270 ec53842_1252_1_9680 (ec53842_1252_1_21330 c k s p B ec53842_1252_1_3317 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20619 c k s p B) (ec53842_1252_1_21896 c k s p B)) (ec53842_1252_1_21339 c k s p B (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20332 s p) ec53842_1252_1_7400 ec53842_1252_1_7588 (ec53842_1252_1_21331 c k s p B ec53842_1252_1_3479 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20804 c k s p B) (ec53842_1252_1_21873 c k s p B)) (ec53842_1252_1_21331 c k s p B ec53842_1252_1_3898 (ec53842_1252_1_20332 s p) (ec53842_1252_1_20927 c k s p B) (ec53842_1252_1_21824 c k s p B)))

private theorem ec53842_1252_1_22584 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12406 s) (ec53842_1252_1_20288 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9407 ec53842_1252_1_8323) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21417 c k s p B (ec53842_1252_1_12406 s) (ec53842_1252_1_20288 s p) ec53842_1252_1_9407 ec53842_1252_1_8323 (ec53842_1252_1_21421 c k s p B (ec53842_1252_1_12135 s) ec53842_1252_1_9374 (nat_lit 8) (ec53842_1252_1_21398 c k s p B ec53842_1252_1_6893 (ec53842_1252_1_12135 s) (ec53842_1252_1_21385 c k s p B) (ec53842_1252_1_21391 c k s p B))) (ec53842_1252_1_22390 c k s p B)

private theorem ec53842_1252_1_22597 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) ec53842_1252_1_10027 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_8943 ec53842_1252_1_10027) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_8943 ec53842_1252_1_10027 Bool.false Bool.false (ec53842_1252_1_22575 c k s p B)

private theorem ec53842_1252_1_22598 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.mul (Nat.succ (nat_lit 2583905926465426227199)) ec53842_1252_1_8914) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21337 c k s p B ec53842_1252_1_8914 Bool.true (nat_lit 2583905926465426227199) (ec53842_1252_1_22576 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_22610 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12419 s)) ec53842_1252_1_8181 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19811 s B) (ec53842_1252_1_12419 s))) (Nat.add ec53842_1252_1_8087 ec53842_1252_1_8181) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_19811 s B) (ec53842_1252_1_12419 s) ec53842_1252_1_8087 ec53842_1252_1_8181 (ec53842_1252_1_22579 c k s p B)

private theorem ec53842_1252_1_22611 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_12342 s) ec53842_1252_1_9184 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19811 s B) (ec53842_1252_1_12342 s)) (Nat.add ec53842_1252_1_8041 ec53842_1252_1_9184) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21404 c k s p B (ec53842_1252_1_19811 s B) (ec53842_1252_1_12342 s) ec53842_1252_1_8041 ec53842_1252_1_9184 (ec53842_1252_1_22577 c k s p B)

private theorem ec53842_1252_1_22615 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_2573 (ec53842_1252_1_20589 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_2573 (ec53842_1252_1_19984 s B) (ec53842_1252_1_20589 c k s p) (ec53842_1252_1_22578 c k s p B)

private theorem ec53842_1252_1_22616 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_19984 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_2573) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_2573 (ec53842_1252_1_19984 s B) (ec53842_1252_1_20589 c k s p) (ec53842_1252_1_22578 c k s p B)

private theorem ec53842_1252_1_22617 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_19984 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_2573) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_2573 (ec53842_1252_1_19984 s B) (ec53842_1252_1_20589 c k s p) (ec53842_1252_1_22578 c k s p B)

private theorem ec53842_1252_1_22639 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12608 k) (ec53842_1252_1_12417 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_7089 ec53842_1252_1_8993) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21248 c k s p B (ec53842_1252_1_12608 k) (ec53842_1252_1_12417 k) ec53842_1252_1_7089 ec53842_1252_1_8993 (ec53842_1252_1_21249 c k s p B (ec53842_1252_1_12414 k) ec53842_1252_1_6979 (nat_lit 65536) (ec53842_1252_1_21242 c k s p B ec53842_1252_1_2589 (ec53842_1252_1_12414 k) (ec53842_1252_1_19771 c k s) (ec53842_1252_1_21845 c k s p B))) (ec53842_1252_1_22097 c k s p B)

private theorem ec53842_1252_1_22641 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_2432 (ec53842_1252_1_20549 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_2432 (ec53842_1252_1_11868 s) (ec53842_1252_1_20549 c k s p) (ec53842_1252_1_22615 c k s p B)

private theorem ec53842_1252_1_22643 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_20493 c s p B) ec53842_1252_1_8409 → @LT.lt Real Real.instLT (ec53842_1252_1_19984 s B) (ec53842_1252_1_20493 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8000 ec53842_1252_1_8409) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21417 c k s p B (ec53842_1252_1_19984 s B) (ec53842_1252_1_20493 c s p B) ec53842_1252_1_8000 ec53842_1252_1_8409 (ec53842_1252_1_22616 c k s p B)

private theorem ec53842_1252_1_22644 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_7089 ec53842_1252_1_8993) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22639 c k s p B (ec53842_1252_1_12538 k (ec53842_1252_1_12380 k (ec53842_1252_1_14384 ι ec_h0 C c S k genericMarker)))

private theorem ec53842_1252_1_22653 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_1252_1_10189) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21250 c k s p B ec53842_1252_1_10189 Bool.true (nat_lit 24) (ec53842_1252_1_22644 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_22665 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT ec53842_1252_1_3016 ec53842_1252_1_956 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_6230 ec53842_1252_1_5968) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21340 c k s p B ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_6230 ec53842_1252_1_5968 (ec53842_1252_1_21334 c k s p B ec53842_1252_1_2813 ec53842_1252_1_6058 (nat_lit 100) (ec53842_1252_1_21330 c k s p B ec53842_1252_1_357 ec53842_1252_1_2813 (ec53842_1252_1_12802 s) (ec53842_1252_1_21995 c k s p B))) (ec53842_1252_1_21342 c k s p B (nat_lit 70) (ec53842_1252_1_22008 c k s p B))

private theorem ec53842_1252_1_22666 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_6230 ec53842_1252_1_5968) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22665 c k s p B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec53842_1252_1_22669 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) ec53842_1252_1_11130 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_10221 ec53842_1252_1_11130) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_10221 ec53842_1252_1_11130 Bool.true Bool.true (ec53842_1252_1_22653 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_22673 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_2178 (ec53842_1252_1_20517 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_2178 (ec53842_1252_1_12169 k) (ec53842_1252_1_20517 c k s p) (ec53842_1252_1_22641 c k s p B)

private theorem ec53842_1252_1_22689 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.mul (Nat.succ (nat_lit 786431)) ec53842_1252_1_8777) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21337 c k s p B ec53842_1252_1_8777 Bool.true (nat_lit 786431) (ec53842_1252_1_22666 c k s p B)

private theorem ec53842_1252_1_22703 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_1848 (ec53842_1252_1_20437 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_1848 (ec53842_1252_1_11895 k) (ec53842_1252_1_20437 c s p) (ec53842_1252_1_22673 c k s p B)

private theorem ec53842_1252_1_22724 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_1790 (ec53842_1252_1_20368 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_1790 (ec53842_1252_1_6461 c) (ec53842_1252_1_20368 s p) (ec53842_1252_1_22703 c k s p B)

private theorem ec53842_1252_1_22739 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_1115 (ec53842_1252_1_20261 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_1115 (ec53842_1252_1_12512 s) (ec53842_1252_1_20261 s p) (ec53842_1252_1_22724 c k s p B)

private theorem ec53842_1252_1_22740 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_12512 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_1115) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_1115 (ec53842_1252_1_12512 s) (ec53842_1252_1_20261 s p) (ec53842_1252_1_22724 c k s p B)

private theorem ec53842_1252_1_22751 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_614 c) (ec53842_1252_1_20054 s B)) (Nat.add ec53842_1252_1_8873 ec53842_1252_1_8917) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21404 c k s p B (ec53842_1252_1_614 c) (ec53842_1252_1_20054 s B) ec53842_1252_1_8873 ec53842_1252_1_8917 (ec53842_1252_1_21395 c k s p B ec53842_1252_1_5282 (ec53842_1252_1_614 c) (ec53842_1252_1_21326 c k s p B) (ec53842_1252_1_22013 c k s p B)) (ec53842_1252_1_21395 c k s p B ec53842_1252_1_5442 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21343 c k s p B) (ec53842_1252_1_22005 c k s p B))

private theorem ec53842_1252_1_22756 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_19973 s p) ec53842_1252_1_8156 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12512 s) (ec53842_1252_1_19973 s p)) (Nat.add ec53842_1252_1_7570 ec53842_1252_1_8156) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21404 c k s p B (ec53842_1252_1_12512 s) (ec53842_1252_1_19973 s p) ec53842_1252_1_7570 ec53842_1252_1_8156 (ec53842_1252_1_22740 c k s p B)

private theorem ec53842_1252_1_22757 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_729 (ec53842_1252_1_13127 s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_729 (ec53842_1252_1_20096 s p) (ec53842_1252_1_13127 s) (ec53842_1252_1_22739 c k s p B)

private theorem ec53842_1252_1_22758 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_20096 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_729) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_729 (ec53842_1252_1_20096 s p) (ec53842_1252_1_13127 s) (ec53842_1252_1_22739 c k s p B)

private theorem ec53842_1252_1_22771 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_9655 ec53842_1252_1_9028) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_9655 ec53842_1252_1_9028 Bool.false Bool.false (ec53842_1252_1_21250 c k s p B ec53842_1252_1_9599 Bool.false (nat_lit 858993459199) (ec53842_1252_1_21252 c k s p B (ec53842_1252_1_12342 s) (ec53842_1252_1_12462 s) ec53842_1252_1_8362 ec53842_1252_1_5999 (ec53842_1252_1_21242 c k s p B ec53842_1252_1_5537 (ec53842_1252_1_12342 s) (ec53842_1252_1_21194 c k s p B) (ec53842_1252_1_21243 c k s p B)) (ec53842_1252_1_21242 c k s p B ec53842_1252_1_240 (ec53842_1252_1_12288 s) ec53842_1252_1_1504 (ec53842_1252_1_21936 c k s p B)) (ec53842_1252_1_12340 s))) (ec53842_1252_1_22102 c k s p B)

private theorem ec53842_1252_1_22777 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_460 (ec53842_1252_1_12773 s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_460 ec53842_1252_1_2813 (ec53842_1252_1_12773 s) (ec53842_1252_1_22757 c k s p B)

private theorem ec53842_1252_1_22789 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (Nat.add (Nat.add ec53842_1252_1_11642 ec53842_1252_1_11671) (Nat.mul (Nat.succ n) (Nat.add (ec53842_1252_1_5763 ec53842_1252_1_3898) (Nat.add ec53842_1252_1_7140 ec53842_1252_1_6211))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) (Nat.add ec53842_1252_1_11642 ec53842_1252_1_11671) Bool.true → @LT.lt Real Real.instLT (ec53842_1252_1_20104 s p) (ec53842_1252_1_20332 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22448 c k s p B (ec53842_1252_1_21330 c k s p B ec53842_1252_1_3898 (ec53842_1252_1_20332 s p) (ec53842_1252_1_20927 c k s p B) (ec53842_1252_1_21824 c k s p B))

private theorem ec53842_1252_1_22790 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (Nat.add (Nat.add ec53842_1252_1_11642 ec53842_1252_1_11671) (Nat.mul (Nat.succ (nat_lit 26214399)) (Nat.add (ec53842_1252_1_5763 ec53842_1252_1_3898) (Nat.add ec53842_1252_1_7140 ec53842_1252_1_6211))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) (Nat.add ec53842_1252_1_11642 ec53842_1252_1_11671) Bool.true → @LT.lt Real Real.instLT (ec53842_1252_1_20104 s p) (ec53842_1252_1_20332 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22789 c k s p B (nat_lit 26214399)

private theorem ec53842_1252_1_22791 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) (Nat.add ec53842_1252_1_11642 ec53842_1252_1_11671) Bool.true → @LT.lt Real Real.instLT (ec53842_1252_1_20104 s p) (ec53842_1252_1_20332 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22790 c k s p B (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_22798 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_171 ec53842_1252_1_1379 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_171 (ec53842_1252_1_12288 s) ec53842_1252_1_1379 (ec53842_1252_1_22777 c k s p B)

private theorem ec53842_1252_1_22816 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 (nat_lit 1)) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1951035452224365405039452209157621699911154500)) (ec53842_1252_1_22798 c k s p B)

private theorem ec53842_1252_1_22822 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_9572 ec53842_1252_1_9104) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_9572 ec53842_1252_1_9104 Bool.false Bool.false (ec53842_1252_1_21250 c k s p B ec53842_1252_1_9530 Bool.false (nat_lit 858993459199) (ec53842_1252_1_21252 c k s p B (ec53842_1252_1_12411 s) (ec53842_1252_1_12299 s) ec53842_1252_1_6215 ec53842_1252_1_8096 (ec53842_1252_1_21242 c k s p B ec53842_1252_1_641 (ec53842_1252_1_12411 s) (ec53842_1252_1_13186 s) (ec53842_1252_1_21919 c k s p B)) (ec53842_1252_1_21246 c k s p B ec53842_1252_1_4919 (ec53842_1252_1_12299 s) (ec53842_1252_1_21044 c k s p B) (ec53842_1252_1_21580 c k s p B)) (ec53842_1252_1_15423 s))) (ec53842_1252_1_22104 c k s p B)

private theorem ec53842_1252_1_22829 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_7195) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21424 c k s p B (nat_lit 1048576) (ec53842_1252_1_22816 c k s p B)

private theorem ec53842_1252_1_22835 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_6166 ec53842_1252_1_8853) (Bool.or Bool.true Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_6166 ec53842_1252_1_8853 Bool.true Bool.true (ec53842_1252_1_21250 c k s p B ec53842_1252_1_5947 Bool.true (nat_lit 1561884641114018769321387013313657306942013439) (ec53842_1252_1_21248 c k s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_5837 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_21241 c k s p B)) (ec53842_1252_1_21950 c k s p B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_1252_1_22288 c k s p B)

private theorem ec53842_1252_1_22841 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_19984 s B) (ec53842_1252_1_20005 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_9316 ec53842_1252_1_6691) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22321 c k s p B (ec53842_1252_1_21331 c k s p B ec53842_1252_1_2215 (ec53842_1252_1_19984 s B) (ec53842_1252_1_19777 c k s) (ec53842_1252_1_21961 c k s p B))

private theorem ec53842_1252_1_22842 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_9316 ec53842_1252_1_6691) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22841 c k s p B (ec53842_1252_1_20543 s B hB)

private theorem ec53842_1252_1_22845 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_20034 p) (ec53842_1252_1_19925 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_7591 ec53842_1252_1_9099) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21340 c k s p B (ec53842_1252_1_20034 p) (ec53842_1252_1_19925 p) ec53842_1252_1_7591 ec53842_1252_1_9099 (ec53842_1252_1_21334 c k s p B (ec53842_1252_1_19943 p) ec53842_1252_1_7485 (nat_lit 65536) (ec53842_1252_1_21330 c k s p B ec53842_1252_1_3653 (ec53842_1252_1_19943 p) (ec53842_1252_1_20885 c k s p B) (ec53842_1252_1_21849 c k s p B))) (ec53842_1252_1_22495 c k s p B)

private theorem ec53842_1252_1_22848 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_7591 ec53842_1252_1_9099) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22845 c k s p B (ec53842_1252_1_20539 p)

private theorem ec53842_1252_1_22853 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.mul (Nat.succ (nat_lit 26214399)) ec53842_1252_1_10280) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21337 c k s p B ec53842_1252_1_10280 Bool.false (nat_lit 26214399) (ec53842_1252_1_22842 c k s p B hB)

private theorem ec53842_1252_1_22862 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.mul (Nat.succ (nat_lit 399)) ec53842_1252_1_10311) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21337 c k s p B ec53842_1252_1_10311 Bool.true (nat_lit 399) (ec53842_1252_1_22848 c k s p B)

private theorem ec53842_1252_1_22864 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19811 s B) (ec53842_1252_1_12342 s)) (Nat.add ec53842_1252_1_8041 ec53842_1252_1_9184) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22611 c k s p B (ec53842_1252_1_21395 c k s p B ec53842_1252_1_6381 (ec53842_1252_1_12342 s) (ec53842_1252_1_21369 c k s p B) (ec53842_1252_1_21788 c k s p B))

private theorem ec53842_1252_1_22865 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12743 s) (ec53842_1252_1_20096 s p)) (Nat.add ec53842_1252_1_9347 ec53842_1252_1_7495) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21404 c k s p B (ec53842_1252_1_12743 s) (ec53842_1252_1_20096 s p) ec53842_1252_1_9347 ec53842_1252_1_7495 (ec53842_1252_1_21395 c k s p B ec53842_1252_1_6851 (ec53842_1252_1_12743 s) (ec53842_1252_1_21383 c k s p B) (ec53842_1252_1_21530 c k s p B)) (ec53842_1252_1_22758 c k s p B)

private theorem ec53842_1252_1_22868 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) ec53842_1252_1_11053 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_10343 ec53842_1252_1_11053) (Bool.or Bool.true Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_10343 ec53842_1252_1_11053 Bool.true Bool.true (ec53842_1252_1_22862 c k s p B)

private theorem ec53842_1252_1_22918 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_10212 ec53842_1252_1_10818) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_10212 ec53842_1252_1_10818 Bool.false Bool.false (ec53842_1252_1_21250 c k s p B ec53842_1252_1_10171 Bool.false (nat_lit 14355223812243455999) (ec53842_1252_1_21254 c k s p B (ec53842_1252_1_12198 s) (ec53842_1252_1_12120 s) ec53842_1252_1_8222 ec53842_1252_1_8194 (ec53842_1252_1_21249 c k s p B (ec53842_1252_1_11878 s) ec53842_1252_1_8140 (nat_lit 90) (ec53842_1252_1_21242 c k s p B ec53842_1252_1_5089 (ec53842_1252_1_11878 s) (ec53842_1252_1_21096 c k s p B) (ec53842_1252_1_21549 c k s p B))) (ec53842_1252_1_21246 c k s p B ec53842_1252_1_5226 (ec53842_1252_1_12120 s) (ec53842_1252_1_21109 c k s p B) (ec53842_1252_1_21504 c k s p B)) (ec53842_1252_1_12570 s))) (ec53842_1252_1_22771 c k s p B)

private theorem ec53842_1252_1_22990 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) ec53842_1252_1_11235 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_11260 ec53842_1252_1_11235) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_11260 ec53842_1252_1_11235 Bool.false Bool.false (ec53842_1252_1_22918 c k s p B)

private theorem ec53842_1252_1_22991 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_9646 ec53842_1252_1_11114) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22045 c k s p B (ec53842_1252_1_22070 c k s p B)

private theorem ec53842_1252_1_23005 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_8943 ec53842_1252_1_10027) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22597 c k s p B (ec53842_1252_1_21337 c k s p B ec53842_1252_1_9997 Bool.false (nat_lit 26214399) (ec53842_1252_1_21333 c k s p B (ec53842_1252_1_12098 s) (ec53842_1252_1_12194 s) ec53842_1252_1_7630 ec53842_1252_1_8227 (ec53842_1252_1_21330 c k s p B ec53842_1252_1_4000 (ec53842_1252_1_12098 s) (ec53842_1252_1_21062 c k s p B) (ec53842_1252_1_21795 c k s p B)) (ec53842_1252_1_21335 c k s p B (ec53842_1252_1_11878 s) ec53842_1252_1_8138 (nat_lit 20000) (ec53842_1252_1_21623 c k s p B)) (ec53842_1252_1_12577 s)))

private theorem ec53842_1252_1_23035 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_9262 ec53842_1252_1_11034) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_9262 ec53842_1252_1_11034 Bool.true Bool.false (ec53842_1252_1_21250 c k s p B ec53842_1252_1_9209 Bool.true (nat_lit 1638399) (ec53842_1252_1_21248 c k s p B (ec53842_1252_1_6461 c) (ec53842_1252_1_12414 k) ec53842_1252_1_6428 ec53842_1252_1_6981 (ec53842_1252_1_21242 c k s p B ec53842_1252_1_1613 (ec53842_1252_1_6461 c) (ec53842_1252_1_13901 s) (ec53842_1252_1_21898 c k s p B)) (ec53842_1252_1_21246 c k s p B ec53842_1252_1_2589 (ec53842_1252_1_12414 k) (ec53842_1252_1_19771 c k s) (ec53842_1252_1_21845 c k s p B)) (ec53842_1252_1_14390 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_22302 c k s p B)

private theorem ec53842_1252_1_23046 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20183 s p) (ec53842_1252_1_20194 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9290 ec53842_1252_1_10417) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_20183 s p) (ec53842_1252_1_20194 s p) ec53842_1252_1_9290 ec53842_1252_1_10417 (ec53842_1252_1_21398 c k s p B ec53842_1252_1_6599 (ec53842_1252_1_20183 s p) (ec53842_1252_1_21373 c k s p B) (ec53842_1252_1_21683 c k s p B)) (ec53842_1252_1_22865 c k s p B)

private theorem ec53842_1252_1_23051 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9290 ec53842_1252_1_10417) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23046 c k s p B (ec53842_1252_1_20320 s p (ec53842_1252_1_20250 s p (ec53842_1252_1_20339 s p (ec53842_1252_1_20523 s p) (ec53842_1252_1_21317 s p))))

private theorem ec53842_1252_1_23062 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 8191999)) ec53842_1252_1_11075) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_11075 Bool.false (nat_lit 8191999) (ec53842_1252_1_23051 c k s p B)

private theorem ec53842_1252_1_23092 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_9501 ec53842_1252_1_10616) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22172 c k s p B (ec53842_1252_1_22364 c k s p B)

private theorem ec53842_1252_1_23102 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_19956 s B) (ec53842_1252_1_20008 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9153 ec53842_1252_1_10475) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_19956 s B) (ec53842_1252_1_20008 s B) ec53842_1252_1_9153 ec53842_1252_1_10475 (ec53842_1252_1_21398 c k s p B ec53842_1252_1_6220 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21366 c k s p B) (ec53842_1252_1_21836 c k s p B)) (ec53842_1252_1_22864 c k s p B)

private theorem ec53842_1252_1_23104 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9153 ec53842_1252_1_10475) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23102 c k s p B (ec53842_1252_1_20522 s B hB)

private theorem ec53842_1252_1_23109 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20332 s p)) (Nat.add ec53842_1252_1_8483 ec53842_1252_1_8554) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22348 c k s p B (ec53842_1252_1_22246 c k s p B)

private theorem ec53842_1252_1_23120 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 268251955199)) ec53842_1252_1_11074) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_11074 Bool.false (nat_lit 268251955199) (ec53842_1252_1_23104 c k s p B hB)

private theorem ec53842_1252_1_23121 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_6160 ec53842_1252_1_8852) (Bool.or Bool.true Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_6160 ec53842_1252_1_8852 Bool.true Bool.true (ec53842_1252_1_21337 c k s p B ec53842_1252_1_6008 Bool.true (nat_lit 47664651336049089680393369900404621967359) (ec53842_1252_1_21340 c k s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_5867 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_21329 c k s p B)) (ec53842_1252_1_22008 c k s p B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_1252_1_22689 c k s p B)

private theorem ec53842_1252_1_23122 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_9889 ec53842_1252_1_10817) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_9889 ec53842_1252_1_10817 Bool.false Bool.false (ec53842_1252_1_21250 c k s p B ec53842_1252_1_9850 Bool.false (nat_lit 858993459199) (ec53842_1252_1_21252 c k s p B (ec53842_1252_1_12082 s) (ec53842_1252_1_12203 s) ec53842_1252_1_7064 ec53842_1252_1_8210 (ec53842_1252_1_21242 c k s p B ec53842_1252_1_2756 (ec53842_1252_1_12082 s) (ec53842_1252_1_19784 c k s) (ec53842_1252_1_21832 c k s p B)) (ec53842_1252_1_21257 c k s p B (ec53842_1252_1_11878 s) ec53842_1252_1_8136 (nat_lit 11000) (ec53842_1252_1_21581 c k s p B)) (ec53842_1252_1_12579 s))) (ec53842_1252_1_22822 c k s p B)

private theorem ec53842_1252_1_23150 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_9577 ec53842_1252_1_9925) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_9577 ec53842_1252_1_9925 Bool.false Bool.true (ec53842_1252_1_21250 c k s p B ec53842_1252_1_9528 Bool.false (nat_lit 819199) (ec53842_1252_1_21255 c k s p B (ec53842_1252_1_939 c) (ec53842_1252_1_6461 c) ec53842_1252_1_7926 ec53842_1252_1_6501 (ec53842_1252_1_21249 c k s p B (ec53842_1252_1_614 c) ec53842_1252_1_7851 (nat_lit 1048576) (ec53842_1252_1_21242 c k s p B ec53842_1252_1_4347 (ec53842_1252_1_614 c) (ec53842_1252_1_20908 c k s p B) (ec53842_1252_1_21682 c k s p B))) (ec53842_1252_1_21910 c k s p B) (ec53842_1252_1_11045 c))) (ec53842_1252_1_22835 c k s p B)

private theorem ec53842_1252_1_23153 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) ec53842_1252_1_11263 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_10993 ec53842_1252_1_11263) (Bool.or Bool.true Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_10993 ec53842_1252_1_11263 Bool.true Bool.true (ec53842_1252_1_23150 c k s p B)

private theorem ec53842_1252_1_23156 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_20038 s p) (ec53842_1252_1_20288 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8363 ec53842_1252_1_8323) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22528 c k s p B (ec53842_1252_1_22390 c k s p B)

private theorem ec53842_1252_1_23164 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_19984 s B) (ec53842_1252_1_20493 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8000 ec53842_1252_1_8409) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22643 c k s p B (ec53842_1252_1_22359 c k s p B)

private theorem ec53842_1252_1_23182 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19811 s B) (ec53842_1252_1_12419 s))) (Nat.add ec53842_1252_1_8087 ec53842_1252_1_8181) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22610 c k s p B (ec53842_1252_1_22505 c k s p B)

private theorem ec53842_1252_1_23188 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_19984 s B) ec53842_1252_1_7974 → @Eq Real (ec53842_1252_1_19984 s B) (ec53842_1252_1_20005 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10113 ec53842_1252_1_7974) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21413 c k s p B (ec53842_1252_1_20005 s B) (ec53842_1252_1_19984 s B) ec53842_1252_1_10113 ec53842_1252_1_7974 (ec53842_1252_1_23182 c k s p B)

private theorem ec53842_1252_1_23197 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20136 c s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8491 ec53842_1252_1_10551) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22347 c k s p B (ec53842_1252_1_22751 c k s p B)

private theorem ec53842_1252_1_23204 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_9658 ec53842_1252_1_10903) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_9658 ec53842_1252_1_10903 Bool.false Bool.false (ec53842_1252_1_21337 c k s p B ec53842_1252_1_9598 Bool.false (nat_lit 26214399) (ec53842_1252_1_21333 c k s p B (ec53842_1252_1_12342 s) (ec53842_1252_1_12462 s) ec53842_1252_1_8320 ec53842_1252_1_6004 (ec53842_1252_1_21330 c k s p B ec53842_1252_1_5555 (ec53842_1252_1_12342 s) (ec53842_1252_1_21321 c k s p B) (ec53842_1252_1_21328 c k s p B)) (ec53842_1252_1_21330 c k s p B ec53842_1252_1_76 (ec53842_1252_1_12288 s) ec53842_1252_1_1692 (ec53842_1252_1_22000 c k s p B)) (ec53842_1252_1_12340 s))) (ec53842_1252_1_23005 c k s p B)

private theorem ec53842_1252_1_23206 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) ec53842_1252_1_11364 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_11240 ec53842_1252_1_11364) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_11240 ec53842_1252_1_11364 Bool.false Bool.true (ec53842_1252_1_23204 c k s p B)

private theorem ec53842_1252_1_23221 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12512 s) (ec53842_1252_1_19973 s p)) (Nat.add ec53842_1252_1_7570 ec53842_1252_1_8156) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22756 c k s p B (ec53842_1252_1_22541 c k s p B)

private theorem ec53842_1252_1_23229 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20288 s p) ec53842_1252_1_965) (Nat.add ec53842_1252_1_8323 ec53842_1252_1_7324) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22457 c k s p B (ec53842_1252_1_22829 c k s p B)

private theorem ec53842_1252_1_23236 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_9860 ec53842_1252_1_11150) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_9860 ec53842_1252_1_11150 Bool.false Bool.true (ec53842_1252_1_21337 c k s p B ec53842_1252_1_9819 Bool.false (nat_lit 26214399) (ec53842_1252_1_21333 c k s p B (ec53842_1252_1_20019 s p) (ec53842_1252_1_20065 s p) ec53842_1252_1_7176 ec53842_1252_1_8061 (ec53842_1252_1_21330 c k s p B ec53842_1252_1_2946 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20552 c k s p B) (ec53842_1252_1_21915 c k s p B)) (ec53842_1252_1_21331 c k s p B ec53842_1252_1_4965 (ec53842_1252_1_20065 s p) (ec53842_1252_1_21247 c k s p B) (ec53842_1252_1_21624 c k s p B)) (ec53842_1252_1_21320 s p))) (ec53842_1252_1_23092 c k s p B)

private theorem ec53842_1252_1_23297 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20525 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8417 ec53842_1252_1_10335) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22388 c k s p B (ec53842_1252_1_23109 c k s p B)

private theorem ec53842_1252_1_23310 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20061 s p) (ec53842_1252_1_20069 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9037 ec53842_1252_1_9947) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_20061 s p) (ec53842_1252_1_20069 s p) ec53842_1252_1_9037 ec53842_1252_1_9947 (ec53842_1252_1_21398 c k s p B ec53842_1252_1_5841 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21355 c k s p B) (ec53842_1252_1_21953 c k s p B)) (ec53842_1252_1_23221 c k s p B)

private theorem ec53842_1252_1_23311 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9037 ec53842_1252_1_9947) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23310 c k s p B (ec53842_1252_1_20604 s p)

private theorem ec53842_1252_1_23316 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 8191999)) ec53842_1252_1_10900) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10900 Bool.false (nat_lit 8191999) (ec53842_1252_1_23311 c k s p B)

private theorem ec53842_1252_1_23324 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11426 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10905 ec53842_1252_1_11426) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_10905 ec53842_1252_1_11426 Bool.false Bool.false (ec53842_1252_1_23316 c k s p B)

private theorem ec53842_1252_1_23328 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_8989 ec53842_1252_1_9921) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22580 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_23121 c k s p B)

private theorem ec53842_1252_1_23331 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) ec53842_1252_1_11327 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_10883 ec53842_1252_1_11327) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_10883 ec53842_1252_1_11327 Bool.true Bool.false (ec53842_1252_1_23328 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23355 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_19984 s B) (ec53842_1252_1_20005 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10113 ec53842_1252_1_7974) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23188 c k s p B (ec53842_1252_1_22617 c k s p B)

private theorem ec53842_1252_1_23356 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10113 ec53842_1252_1_7974) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23355 c k s p B (ec53842_1252_1_20543 s B hB)

private theorem ec53842_1252_1_23357 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_20332 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20288 s p) ec53842_1252_1_965) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8593 ec53842_1252_1_9951) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22330 c k s p B (ec53842_1252_1_23229 c k s p B)

private theorem ec53842_1252_1_23359 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 268251955199)) ec53842_1252_1_10808) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10808 Bool.false (nat_lit 268251955199) (ec53842_1252_1_23356 c k s p B hB)

private theorem ec53842_1252_1_23360 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11084 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10824 ec53842_1252_1_11084) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_10824 ec53842_1252_1_11084 Bool.false Bool.false (ec53842_1252_1_23359 c k s p B hB)

private theorem ec53842_1252_1_23361 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_11260 ec53842_1252_1_11235) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22990 c k s p B (ec53842_1252_1_23122 c k s p B)

private theorem ec53842_1252_1_23379 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_10993 ec53842_1252_1_11263) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23153 c k s p B (ec53842_1252_1_23035 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23382 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) ec53842_1252_1_11518 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_11488 ec53842_1252_1_11518) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_11488 ec53842_1252_1_11518 Bool.true Bool.false (ec53842_1252_1_23379 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23421 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_10883 ec53842_1252_1_11327) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23331 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_22991 c k s p B)

private theorem ec53842_1252_1_23423 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) ec53842_1252_1_11548 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_11493 ec53842_1252_1_11548) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_11493 ec53842_1252_1_11548 Bool.true Bool.true (ec53842_1252_1_23421 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23428 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_11240 ec53842_1252_1_11364) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23206 c k s p B (ec53842_1252_1_23236 c k s p B)

private theorem ec53842_1252_1_23445 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10824 ec53842_1252_1_11084) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23360 c k s p B hB (ec53842_1252_1_23120 c k s p B hB)

private theorem ec53842_1252_1_23447 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11528 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11411 ec53842_1252_1_11528) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_11411 ec53842_1252_1_11528 Bool.false Bool.false (ec53842_1252_1_23445 c k s p B hB)

private theorem ec53842_1252_1_23504 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_11488 ec53842_1252_1_11518) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23382 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_23361 c k s p B)

private theorem ec53842_1252_1_23506 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) ec53842_1252_1_11678 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add ec53842_1252_1_11635 ec53842_1252_1_11678) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B ec53842_1252_1_11635 ec53842_1252_1_11678 Bool.true Bool.true (ec53842_1252_1_23504 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23530 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_11493 ec53842_1252_1_11548) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23423 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_23428 c k s p B)

private theorem ec53842_1252_1_23532 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) ec53842_1252_1_11671 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add ec53842_1252_1_11642 ec53842_1252_1_11671) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B ec53842_1252_1_11642 ec53842_1252_1_11671 Bool.true Bool.true (ec53842_1252_1_23530 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23868 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Real), (@LE.le Real Real.instLE (ec53842_1252_1_20288 s p) b → False) → @LT.lt Real Real.instLT b (ec53842_1252_1_20288 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20313 s p

private theorem ec53842_1252_1_23877 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20522 s B hB

private theorem ec53842_1252_1_23878 :
    ∀ (c s : Nat) (B : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)))))))))) :=
  fun (c s : Nat) (B : Real) ↦ ec53842_1252_1_20152 c s B

private theorem ec53842_1252_1_23881 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), And (@LE.le Real Real.instLE (ec53842_1252_1_20076 c s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20268 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_20076 c s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_20268 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20076 c s B) → @LE.le Real Real.instLE (ec53842_1252_1_20076 c s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20268 s p) → @LE.le Real Real.instLE (ec53842_1252_1_20268 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20076 c s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20268 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20076 c s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20268 s p)))))))) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20519 c s p B

private theorem ec53842_1252_1_23883 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21251 c k s p B

private theorem ec53842_1252_1_23884 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_12166 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_6696) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21684 c k s p B

private theorem ec53842_1252_1_23885 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21253 c k s p B

private theorem ec53842_1252_1_23886 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21250 c k s p B

private theorem ec53842_1252_1_23887 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21241 c k s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21241 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21252 c k s p B

private theorem ec53842_1252_1_23888 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5732 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21242 c k s p B

private theorem ec53842_1252_1_23889 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B

private theorem ec53842_1252_1_23890 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5732 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21246 c k s p B

private theorem ec53842_1252_1_23891 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21337 c k s p B

private theorem ec53842_1252_1_23892 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5708 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21331 c k s p B

private theorem ec53842_1252_1_23893 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21329 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21332 c k s p B

private theorem ec53842_1252_1_23894 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B

private theorem ec53842_1252_1_23895 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B)) → @LT.lt Real Real.instLT (ec53842_1252_1_19907 s B) (ec53842_1252_1_23882 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (h : Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_1252_1_23882 c s p B) (ec53842_1252_1_19907 s B) h

private theorem ec53842_1252_1_23896 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23882 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B))) ↦ ec53842_1252_1_20009 s B (ec53842_1252_1_23882 c s p B) (ec53842_1252_1_20508 s B hB) (ec53842_1252_1_23895 c s p B h)

private theorem ec53842_1252_1_23897 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19899 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_23882 c s p B)) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B))) ↦ ec53842_1252_1_19965 s B (ec53842_1252_1_23882 c s p B) (ec53842_1252_1_23895 c s p B h) (ec53842_1252_1_20382 s B hB)

private theorem ec53842_1252_1_23898 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20076 c s B) (ec53842_1252_1_20268 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20076 c s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20268 s p))) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B))) ↦ (ec53842_1252_1_23881 c s p B).2.2.2.2.1 (ec53842_1252_1_23896 c s p B hB h)

private theorem ec53842_1252_1_23899 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_20288 s p) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B))) ↦ ec53842_1252_1_23868 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec53842_1252_1_23871 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_1252_1_23882 c s p B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec53842_1252_1_20507 c s p B).1 ((ec53842_1252_1_23878 c s B).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules c).1 (ec53842_1252_1_20016 s B))) (ec53842_1252_1_23896 c s p B hB h))

private theorem ec53842_1252_1_23900 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B)) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23872 s p) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23872 s p) (ec53842_1252_1_23899 c s p B hB h)

private theorem ec53842_1252_1_23901 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B))) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B))) ↦ (ec53842_1252_1_23878 c s B).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_23876 c s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_23876 c s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_1252_1_23882 c s p B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_23876 c s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23872 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_23882 c s p B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_1252_1_23881 c s p B).1 (ec53842_1252_1_23900 c s p B hB h)) (ec53842_1252_1_23896 c s p B hB h)))

private theorem ec53842_1252_1_23902 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B)) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) (Nat.add ec53842_1252_1_11691 ec53842_1252_1_11697) (ec53842_1252_1_23720_s841 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_23894 c k s p B ec53842_1252_1_11675 ec53842_1252_1_11670 Bool.true Bool.true (ec53842_1252_1_23894 c k s p B ec53842_1252_1_11556 ec53842_1252_1_11626 Bool.true Bool.false (ec53842_1252_1_23482_s841 ι ec_h0 C c S k genericMarker d s hs p B (ec53842_1252_1_23894 c k s p B ec53842_1252_1_11184 ec53842_1252_1_10209 Bool.false Bool.true (ec53842_1252_1_23889 c k s p B ec53842_1252_1_11180 Bool.false (nat_lit 8191999) (ec53842_1252_1_21419 c k s p B (ec53842_1252_1_12743 s) (ec53842_1252_1_12958 s) ec53842_1252_1_9362 ec53842_1252_1_10791 (ec53842_1252_1_21398 c k s p B ec53842_1252_1_6851 (ec53842_1252_1_12743 s) (ec53842_1252_1_21383 c k s p B) (ec53842_1252_1_21530 c k s p B)) (ec53842_1252_1_21404 c k s p B (ec53842_1252_1_12166 s) (ec53842_1252_1_12166 s) ec53842_1252_1_9329 ec53842_1252_1_9329 (ec53842_1252_1_23884 c k s p B) (ec53842_1252_1_23884 c k s p B)) (ec53842_1252_1_14155 s))) (ec53842_1252_1_23889 c k s p B ec53842_1252_1_10165 Bool.true (nat_lit 268251955199) (ec53842_1252_1_23164 c k s p B (ec53842_1252_1_23897 c s p B hB h))))) (ec53842_1252_1_23447 c k s p B hB (ec53842_1252_1_23324 c k s p B (ec53842_1252_1_23894 c k s p B ec53842_1252_1_10947 ec53842_1252_1_11031 Bool.false Bool.false (ec53842_1252_1_23889 c k s p B ec53842_1252_1_10941 Bool.false (nat_lit 268251955199) (ec53842_1252_1_23297 c k s p B (ec53842_1252_1_23898 c s p B hB h))) (ec53842_1252_1_23889 c k s p B ec53842_1252_1_11027 Bool.false (nat_lit 268251955199) (ec53842_1252_1_23197 c k s p B (ec53842_1252_1_23901 c s p B hB h))))))) (ec53842_1252_1_23894 c k s p B ec53842_1252_1_11598 ec53842_1252_1_11585 Bool.true Bool.true (ec53842_1252_1_23894 c k s p B ec53842_1252_1_11413 ec53842_1252_1_11440 Bool.true Bool.true (ec53842_1252_1_23894 c k s p B ec53842_1252_1_10841 ec53842_1252_1_11083 Bool.true Bool.false (ec53842_1252_1_23889 c k s p B ec53842_1252_1_10832 Bool.true (nat_lit 4093199) (ec53842_1252_1_23357 c k s p B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_23872 s p)).2.1 (ec53842_1252_1_23900 c s p B hB h)))) (ec53842_1252_1_23062 c k s p B)) (ec53842_1252_1_23509_s841 ι ec_h0 C c S k genericMarker d s hs p B)) (ec53842_1252_1_23531_s841 ι ec_h0 C c S k genericMarker d s hs p B hB (ec53842_1252_1_22211_s841 ι ec_h0 C c S k genericMarker d s hs p B (ec53842_1252_1_23894 c k s p B ec53842_1252_1_10619 ec53842_1252_1_10272 Bool.true Bool.true (ec53842_1252_1_23889 c k s p B ec53842_1252_1_10594 Bool.true (nat_lit 2050799) (ec53842_1252_1_22584 c k s p B (ec53842_1252_1_23868 s p (ec53842_1252_1_12406 s) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec53842_1252_1_23871 s p (ec53842_1252_1_12406 s)) (ec53842_1252_1_23869 s p) (ec53842_1252_1_12675 s) (ec53842_1252_1_622 (ec53842_1252_1_23872 s p) (ec53842_1252_1_12135 s) (ec53842_1252_1_23899 c s p B hB h)) (ec53842_1252_1_22554 c k s p B (ec53842_1252_1_23506 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_23885 c k s p B ec53842_1252_1_11571 ec53842_1252_1_11620 Bool.true Bool.true (ec53842_1252_1_23251_s841 ι ec_h0 C c S k genericMarker d s hs p B (ec53842_1252_1_22669 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_23885 c k s p B ec53842_1252_1_9613 ec53842_1252_1_10513 Bool.true Bool.false (ec53842_1252_1_23886 c k s p B ec53842_1252_1_9554 Bool.true (nat_lit 858993459199) (ec53842_1252_1_21248 c k s p B (ec53842_1252_1_23870 s B) (ec53842_1252_1_23880 c s p B) ec53842_1252_1_7194 ec53842_1252_1_7452 (ec53842_1252_1_23888 c k s p B ec53842_1252_1_3044 (ec53842_1252_1_23870 s B) (ec53842_1252_1_19778 c k s) (ec53842_1252_1_21820 c k s p B)) (ec53842_1252_1_23890 c k s p B ec53842_1252_1_3621 (ec53842_1252_1_23880 c s p B) (ec53842_1252_1_20475 c k s B) (ec53842_1252_1_21774 c k s p B)) (ec53842_1252_1_23897 c s p B hB h))) (ec53842_1252_1_22293 c k s p B hB)))) (ec53842_1252_1_23885 c k s p B ec53842_1252_1_11471 ec53842_1252_1_11485 Bool.false Bool.true (ec53842_1252_1_23885 c k s p B ec53842_1252_1_10794 ec53842_1252_1_11257 Bool.false Bool.false (ec53842_1252_1_23886 c k s p B ec53842_1252_1_10786 Bool.false (nat_lit 858993459199) (ec53842_1252_1_23887 c k s p B (ec53842_1252_1_23866 s B) (ec53842_1252_1_23874 s B) ec53842_1252_1_8250 ec53842_1252_1_9957 (ec53842_1252_1_23888 c k s p B ec53842_1252_1_5436 (ec53842_1252_1_23866 s B) (ec53842_1252_1_21132 c k s p B) (ec53842_1252_1_21453 c k s p B)) (ec53842_1252_1_23883 c k s p B (ec53842_1252_1_23867 s B) (ec53842_1252_1_12342 s) ec53842_1252_1_7260 ec53842_1252_1_8374 (ec53842_1252_1_23890 c k s p B ec53842_1252_1_3171 (ec53842_1252_1_23867 s B) (ec53842_1252_1_20230 c k s B) (ec53842_1252_1_21805 c k s p B)) (ec53842_1252_1_23890 c k s p B ec53842_1252_1_5537 (ec53842_1252_1_12342 s) (ec53842_1252_1_21194 c k s p B) (ec53842_1252_1_21243 c k s p B))) (ec53842_1252_1_23877 s B hB))) (ec53842_1252_1_23885 c k s p B ec53842_1252_1_10623 ec53842_1252_1_10492 Bool.false Bool.false (ec53842_1252_1_23886 c k s p B ec53842_1252_1_10588 Bool.false (nat_lit 858993459199) (ec53842_1252_1_22038 c k s p B (ec53842_1252_1_23898 c s p B hB h))) (ec53842_1252_1_22229_s841 ι ec_h0 C c S k genericMarker d s hs p B))) (ec53842_1252_1_23885 c k s p B ec53842_1252_1_11131 ec53842_1252_1_11171 Bool.true Bool.true (ec53842_1252_1_23885 c k s p B ec53842_1252_1_10718 ec53842_1252_1_9066 Bool.false Bool.true (ec53842_1252_1_23886 c k s p B ec53842_1252_1_10698 Bool.false (nat_lit 858993459199) (ec53842_1252_1_23887 c k s p B (ec53842_1252_1_23879 c s B) (ec53842_1252_1_20136 c s B) ec53842_1252_1_7597 ec53842_1252_1_9961 (ec53842_1252_1_23888 c k s p B ec53842_1252_1_3909 (ec53842_1252_1_23879 c s B) (ec53842_1252_1_20683 c k s p B) (ec53842_1252_1_21757 c k s p B)) (ec53842_1252_1_23883 c k s p B (ec53842_1252_1_614 c) (ec53842_1252_1_23873 s B) ec53842_1252_1_7866 ec53842_1252_1_7887 (ec53842_1252_1_23890 c k s p B ec53842_1252_1_4347 (ec53842_1252_1_614 c) (ec53842_1252_1_20908 c k s p B) (ec53842_1252_1_21682 c k s p B)) (ec53842_1252_1_23890 c k s p B ec53842_1252_1_4671 (ec53842_1252_1_23873 s B) (ec53842_1252_1_20940 c k s p B) (ec53842_1252_1_21645 c k s p B))) (ec53842_1252_1_23901 c s p B hB h))) (ec53842_1252_1_22132 ι ec_h0 C c S k genericMarker s p B)) (ec53842_1252_1_23492_s841 ι ec_h0 C c S k genericMarker d s hs p B hB)))))))))) (ec53842_1252_1_23889 c k s p B ec53842_1252_1_10251 Bool.true (nat_lit 2047999) (ec53842_1252_1_23156 c k s p B (ec53842_1252_1_23868 s p (ec53842_1252_1_23875 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec53842_1252_1_23871 s p (ec53842_1252_1_23875 s p)) (ec53842_1252_1_23869 s p) (ec53842_1252_1_20104 s p) (ec53842_1252_1_616 (ec53842_1252_1_23872 s p) (ec53842_1252_1_19923 s p) (ec53842_1252_1_23899 c s p B hB h)) (ec53842_1252_1_22791 c k s p B (ec53842_1252_1_23532 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_23893 c k s p B ec53842_1252_1_11555 ec53842_1252_1_11621 Bool.true Bool.true (ec53842_1252_1_23335_s841 ι ec_h0 C c S k genericMarker d s hs p hp B (ec53842_1252_1_22868 c k s p B (ec53842_1252_1_23893 c k s p B ec53842_1252_1_9418 ec53842_1252_1_10297 Bool.true Bool.false (ec53842_1252_1_23891 c k s p B ec53842_1252_1_9382 Bool.true (nat_lit 26214399) (ec53842_1252_1_22238 c k s p B (ec53842_1252_1_23897 c s p B hB h))) (ec53842_1252_1_22853 c k s p B hB)))) (ec53842_1252_1_23893 c k s p B ec53842_1252_1_11475 ec53842_1252_1_11480 Bool.false Bool.true (ec53842_1252_1_23893 c k s p B ec53842_1252_1_10765 ec53842_1252_1_11280 Bool.false Bool.false (ec53842_1252_1_23891 c k s p B ec53842_1252_1_10755 Bool.false (nat_lit 26214399) (ec53842_1252_1_21333 c k s p B (ec53842_1252_1_23866 s B) (ec53842_1252_1_23874 s B) ec53842_1252_1_8247 ec53842_1252_1_9843 (ec53842_1252_1_21330 c k s p B ec53842_1252_1_5359 (ec53842_1252_1_23866 s B) (ec53842_1252_1_21289 c k s p B) (ec53842_1252_1_21473 c k s p B)) (ec53842_1252_1_21339 c k s p B (ec53842_1252_1_23867 s B) (ec53842_1252_1_12342 s) ec53842_1252_1_6819 ec53842_1252_1_8355 (ec53842_1252_1_23892 c k s p B ec53842_1252_1_2491 (ec53842_1252_1_23867 s B) (ec53842_1252_1_20232 c k s B) (ec53842_1252_1_21949 c k s p B)) (ec53842_1252_1_23892 c k s p B ec53842_1252_1_5555 (ec53842_1252_1_12342 s) (ec53842_1252_1_21321 c k s p B) (ec53842_1252_1_21328 c k s p B))) (ec53842_1252_1_23877 s B hB))) (ec53842_1252_1_22218_s841 ι ec_h0 C c S k genericMarker d s hs p B (ec53842_1252_1_23891 c k s p B ec53842_1252_1_10540 Bool.false (nat_lit 26214399) (ec53842_1252_1_22581 c k s p B (ec53842_1252_1_23898 c s p B hB h))))) (ec53842_1252_1_23893 c k s p B ec53842_1252_1_11119 ec53842_1252_1_11166 Bool.true Bool.true (ec53842_1252_1_23893 c k s p B ec53842_1252_1_10692 ec53842_1252_1_8983 Bool.false Bool.true (ec53842_1252_1_23891 c k s p B ec53842_1252_1_10677 Bool.false (nat_lit 26214399) (ec53842_1252_1_22198 c k s p B (ec53842_1252_1_23901 c s p B hB h))) (ec53842_1252_1_22598 ι ec_h0 C c S k genericMarker s p B)) (ec53842_1252_1_23499_s841 ι ec_h0 C c S k genericMarker d s hs p B hB)))))))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_23903_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ @Classical.byContradiction (ec53842_1252_1_20468 c s p B (ec53842_1252_1_19907 s B)) (ec53842_1252_1_23902 ι ec_h0 C c S k genericMarker d s hs p hp B hB)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23903_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23903_s841_oai
