-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24113_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:55:19.796042+00:00
-- url     : https://prove2.me/submissions/43dd6cfa-611a-49a2-a0df-53b5c3efd6a4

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
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_48.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard_s841
import Theorems.hex_0d.hex_68.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_18552_s841
import Theorems.hex_87.hex_f8.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_18721_s841
import Theorems.hex_03.hex_b5.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_22049_s841
import Theorems.hex_4a.hex_14.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_22230_s841
import Theorems.hex_c0.hex_2d.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_22716_s841
import Theorems.hex_e0.hex_ae.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23017_s841
import Theorems.hex_ef.hex_0b.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23028_s841
import Theorems.hex_f4.hex_54.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23084_s841
import Theorems.hex_d3.hex_6d.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23380_s841
import Theorems.hex_71.hex_5d.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23416_s841
import Theorems.hex_26.hex_66.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23422_s841
import Theorems.hex_8e.hex_36.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23449_s841
import Theorems.hex_d3.hex_bf.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23451_s841
import Theorems.hex_2f.hex_77.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23494_s841
import Theorems.hex_59.hex_f2.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23508_s841
import Theorems.hex_08.hex_60.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23521_s841
import Theorems.hex_ac.hex_6a.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23535_s841
import Theorems.hex_46.hex_3a.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23540_s841
import Theorems.hex_e4.hex_29.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23602_s841
import Theorems.hex_e0.hex_2a.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23637_s841
import Theorems.hex_65.hex_e7.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_24097_s841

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

private theorem L_lt (hx : 0 < x) (h : x < y) : L b x < L b y := by
  rw [L_eq, L_eq]
  exact (div_lt_div_iff_of_pos_right (den_pos b)).mpr (Real.log_lt_log hx h)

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

theorem compareLt (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) < swell n (sgn sy y)) :
    amount b m x < amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans h))]
  exact L_lt h0 h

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
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..

theorem nat_ceil (x : ℝ) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) < (max x 0) +ₗ 1 ∧
    (x ≤ 0 → (⌈x⌉₊ : ℝ) = 0) := by
  refine ⟨Nat.le_ceil _, ?_, fun h => by simp [Nat.ceil_eq_zero.mpr h]⟩
  rcases le_total x 0 with h|h
  · simp [Nat.ceil_eq_zero.mpr h, max_eq_right h, RealTerm.add]
  · rw [max_eq_left h]; exact Nat.ceil_lt_add_one h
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

theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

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

section
variable (P : Prop) (a b : ℝ)

theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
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

theorem posLe (p : 0 < d) (h : x ≤ y) : a ≤ b := by rw [← e, ← f]; gcongr
theorem posLt (p : 0 < d) (h : x < y) : a < b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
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

private theorem ec53842_1252_1_4 :
    ∀ {f₁ f₂ : Nat → Nat} {a₁ a₂ : Nat}, @Eq (Nat → Nat) f₁ f₂ → @Eq Nat a₁ a₂ → @Eq Nat (f₁ a₁) (f₂ a₂) :=
  @congr Nat Nat

private theorem ec53842_1252_1_25 :
    ∀ {f g : Nat → Real}, @Eq (Nat → Real) f g → ∀ (a : Nat), @Eq Real (f a) (g a) :=
  @congrFun' Nat Real

private theorem ec53842_1252_1_28 :
    ∀ {f g : Real → Real}, @Eq (Real → Real) f g → ∀ (a : Real), @Eq Real (f a) (g a) :=
  @congrFun' Real Real

private theorem ec53842_1252_1_155 :
    ∀ {f₁ f₂ : Real → Prop} {a₁ a₂ : Real}, @Eq (Real → Prop) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Prop (f₁ a₁) (f₂ a₂) :=
  @congr Real Prop

private theorem ec53842_1252_1_208 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Real), @Eq Nat a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Nat Real

private theorem ec53842_1252_1_273 :
    ∀ {a₁ a₂ : Real} (f : Real → Real), @Eq Real a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Real Real

private theorem ec53842_1252_1_283 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Nat), @Eq Nat a₁ a₂ → @Eq Nat (f a₁) (f a₂) :=
  @congrArg Nat Nat

private theorem ec53842_1252_1_305 :
    ∀ {f₁ f₂ : Real → Real} {a₁ a₂ : Real}, @Eq (Real → Real) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Real (f₁ a₁) (f₂ a₂) :=
  @congr Real Real

private theorem ec53842_1252_1_332 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_1252_1_334 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Real), @Eq Real a₁ a₂ → @Eq (Real → Real) (f a₁) (f a₂) :=
  @congrArg Real (Real → Real)

private theorem ec53842_1252_1_337 :
    ∀ {a₁ a₂ : Real} (f : Real → Nat → Real), @Eq Real a₁ a₂ → @Eq (Nat → Real) (f a₁) (f a₂) :=
  @congrArg Real (Nat → Real)

private theorem ec53842_1252_1_339 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Prop), @Eq Real a₁ a₂ → @Eq (Real → Prop) (f a₁) (f a₂) :=
  @congrArg Real (Real → Prop)

private theorem ec53842_1252_1_341 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Nat → Nat), @Eq Nat a₁ a₂ → @Eq (Nat → Nat) (f a₁) (f a₂) :=
  @congrArg Nat (Nat → Nat)

private theorem ec53842_1252_1_366 :
    ∀ (c n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec53842_1252_1_344 c)

private theorem ec53842_1252_1_368 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_1252_1_332 (nat_lit 0)

private theorem ec53842_1252_1_458 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec53842_1252_1_484 :
    ∀ (c : Nat), @Eq Real (ec53842_1252_1_344 c) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_344 c)

private theorem ec53842_1252_1_568 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_1252_1_513

private theorem ec53842_1252_1_593 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_1252_1_368 (nat_lit 1)

private theorem ec53842_1252_1_598 :
    ∀ (c : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_344 c)

private theorem ec53842_1252_1_601 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_1252_1_458 (nat_lit 1)

private theorem ec53842_1252_1_616 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  ec53842_1252_1_368 (nat_lit 2)

private theorem ec53842_1252_1_739 :
    @Eq Real ec53842_1252_1_576 ec53842_1252_1_576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec53842_1252_1_576

private theorem ec53842_1252_1_910 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_1252_1_576 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec53842_1252_1_576

private theorem ec53842_1252_1_976 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → @LE.le Real Real.instLE ec53842_1252_1_576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576

private theorem ec53842_1252_1_1050 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_647 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1096 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s ec53842_1252_1_647 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1173 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1238 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec53842_1252_1_921 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec53842_1252_1_921 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec53842_1252_1_921

private theorem ec53842_1252_1_1310 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 → @LE.le Real Real.instLE ec53842_1252_1_984 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984

private theorem ec53842_1252_1_1335 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_1252_1_886

private theorem ec53842_1252_1_1795 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_1252_1_1829 :
    @LE.le Real Real.instLE ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_1252_1_11736 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_1252_1_457)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_1252_1_457) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_1252_1_457

private theorem ec53842_1252_1_11738 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (@LT.lt Real Real.instLT (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11776 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_1252_1_537)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_1252_1_537) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_1252_1_537

private theorem ec53842_1252_1_11915 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 (ec53842_1252_1_11765 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (ec53842_1252_1_11765 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_568 (ec53842_1252_1_11765 s)

private theorem ec53842_1252_1_11919 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11926 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11723 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11723 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11723 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11723 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11723 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11723 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11723 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_1335 (ec53842_1252_1_11723 s)).2

private theorem ec53842_1252_1_11931 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_1335 (ec53842_1252_1_11765 s)).2

private theorem ec53842_1252_1_11978 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11886 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11886 s))) (ec53842_1252_1_11886 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11886 s)

private theorem ec53842_1252_1_11983 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11923 s)

private theorem ec53842_1252_1_11996 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11868 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11868 s))) (ec53842_1252_1_11868 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11868 s)

private theorem ec53842_1252_1_12053 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).2

private theorem ec53842_1252_1_12054 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11868 s))) (ec53842_1252_1_11868 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11996 s).2

private theorem ec53842_1252_1_12059 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).1

private theorem ec53842_1252_1_12061 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11931 s).2.1

private theorem ec53842_1252_1_12066 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11886 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11978 s).1

private theorem ec53842_1252_1_12067 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11723 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11723 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11926 s).2.1

private theorem ec53842_1252_1_12223 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_12021 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_12021 s)

private theorem ec53842_1252_1_12256 :
    ∀ (s : Nat) (y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) ec53842_1252_1_576) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) b → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE ec53842_1252_1_576 y → @LE.le Real Real.instLE a b :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec53842_1252_1_12021 s) ec53842_1252_1_576

private theorem ec53842_1252_1_12293 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11970 s)

private theorem ec53842_1252_1_12321 :
    ∀ (s : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11962 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11962 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11962 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (@LE.le Real Real.instLE (ec53842_1252_1_11962 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_1252_1_11962 s)

private theorem ec53842_1252_1_12328 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12021 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12021 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_12021 s)

private theorem ec53842_1252_1_12336 :
    ∀ (k : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_239 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_239 k)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules k).1

private theorem ec53842_1252_1_12340 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12321 s).1

private theorem ec53842_1252_1_12384 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_12322 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12450 :
    ∀ (s : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) b → @Eq Real x y → @Eq Real a b :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12461 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_12322 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12569 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_499)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_499 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_499 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_1252_1_12581 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_239 (OAI.NumberTheory.Transcendence.LoopD.Engine.large s)) (ec53842_1252_1_239 (ec53842_1252_1_11817 s)) :=
  fun (s : Nat) ↦ @ec53842_1252_1_208 (OAI.NumberTheory.Transcendence.LoopD.Engine.large s) (ec53842_1252_1_11817 s) ec53842_1252_1_239 (OAI.NumberTheory.Transcendence.LoopD.Engine.large_def s)

private theorem ec53842_1252_1_12647 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12496 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_12496 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12496 s)

private theorem ec53842_1252_1_12663 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_12496 s)) (ec53842_1252_1_12496 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12496 s)

private theorem ec53842_1252_1_12998 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12321 s).2.1 (ec53842_1252_1_11996 s).1

private theorem ec53842_1252_1_12999 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11886 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11886 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11886 s)).2.1 (ec53842_1252_1_11738 s ec53842_1252_1_499 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 12500))).1

private theorem ec53842_1252_1_13137 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) (ec53842_1252_1_11915 s)

private theorem ec53842_1252_1_14718 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_12248 s) (ec53842_1252_1_12021 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_12248 s) (ec53842_1252_1_12021 s) (ec53842_1252_1_12248 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12021 s) ec53842_1252_1_576 (ec53842_1252_1_12248 s) ec53842_1252_1_576 (ec53842_1252_1_12248 s) (ec53842_1252_1_12223 s) ec53842_1252_1_739 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12248 s))) (ec53842_1252_1_12223 s)

private theorem ec53842_1252_1_19684 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12293 s B

private theorem ec53842_1252_1_19702 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12021 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12021 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12328 s B

private theorem ec53842_1252_1_19746 :
    ∀ (s : Nat) (B : Real), @Eq Real (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 25000) (instOfNatNat (nat_lit 25000))))) B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.overhead_def s B

private theorem ec53842_1252_1_19763 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_19734 s B))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_19734 s B))) (ec53842_1252_1_19734 s B)) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_19734 s B)

private theorem ec53842_1252_1_19766 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_910 B hB OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_19786 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_976 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_1252_1_19791 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_19734 s B)) :=
  fun (s : Nat) (B : Real) ↦ (ec53842_1252_1_19763 s B).1

private theorem ec53842_1252_1_19792 :
    ∀ (s : Nat) (B : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_19734 s B))) (ec53842_1252_1_19734 s B) :=
  fun (s : Nat) (B : Real) ↦ (ec53842_1252_1_19763 s B).2

private theorem ec53842_1252_1_19872 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_533 p) (ec53842_1252_1_11713 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_533 p)) (ec53842_1252_1_11713 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_533 p) (ec53842_1252_1_11713 s)

private theorem ec53842_1252_1_19879 :
    ∀ (s : Nat) (B y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_19703 s B)

private theorem ec53842_1252_1_19934 :
    ∀ (s : Nat) (B : Real), And (@LE.le Real Real.instLE (ec53842_1252_1_19914 s B) (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B)))) (And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@LE.le Real Real.instLE (ec53842_1252_1_19914 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (ec53842_1252_1_19914 s B)

private theorem ec53842_1252_1_19935 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_19883 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_19883 s p)

private theorem ec53842_1252_1_19940 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LE.le Real Real.instLE (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19879 s B (ec53842_1252_1_12204 s)

private theorem ec53842_1252_1_19950 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19737 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19737 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19737 p) → @LE.le Real Real.instLE (ec53842_1252_1_19737 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)).2

private theorem ec53842_1252_1_19963 :
    ∀ (s : Nat) (B : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_19922 s B)

private theorem ec53842_1252_1_19983 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_1252_1_19813 s p) (ec53842_1252_1_12160 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19813 s p)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12160 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_1252_1_19813 s p) (ec53842_1252_1_12160 s)

private theorem ec53842_1252_1_20003 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (B : Real) ↦ (ec53842_1252_1_19934 s B).2.1

private theorem ec53842_1252_1_20014 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19737 p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_1252_1_19950 s p).2.1

private theorem ec53842_1252_1_20016 :
    ∀ (s : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B)) :=
  fun (s : Nat) (B : Real) ↦ (ec53842_1252_1_19963 s B).1

private theorem ec53842_1252_1_20031 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_19953 s B)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_19953 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_601 (ec53842_1252_1_19953 s B)

private theorem ec53842_1252_1_20037 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19754 B) :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_1310 (ec53842_1252_1_19754 B) ec53842_1252_1_1795 (ec53842_1252_1_19766 B hB)

private theorem ec53842_1252_1_20043 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19702 s B).1 (ec53842_1252_1_12066 s) (ec53842_1252_1_19786 B hB)

private theorem ec53842_1252_1_20044 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).1 (ec53842_1252_1_12059 s) (ec53842_1252_1_19786 B hB)

private theorem ec53842_1252_1_20050 :
    ∀ (s : Nat) (B : Real), (@LE.le Real Real.instLE (ec53842_1252_1_19953 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19953 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_19953 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec53842_1252_1_20124 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_1252_1_20099 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20099 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_20099 s p)

private theorem ec53842_1252_1_20154 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20099 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_20099 s p)

private theorem ec53842_1252_1_20168 :
    ∀ (c s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20099 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20099 s p)))))))))))))) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_598 c (ec53842_1252_1_20099 s p)

private theorem ec53842_1252_1_20199 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20164 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_20164 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_20164 s p)

private theorem ec53842_1252_1_20208 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_1252_1_11728 s B) (ec53842_1252_1_12085 s B) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_1252_1_28 (ec53842_1252_1_11728 s) (ec53842_1252_1_12085 s) (@ec53842_1252_1_334 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) (ec53842_1252_1_11970 s) ec53842_1252_1_800 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision_def s)) B

private theorem ec53842_1252_1_20210 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12496 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) ec53842_1252_1_576)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) (ec53842_1252_1_12496 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_19883 s p) (ec53842_1252_1_12496 s) ec53842_1252_1_576 (ec53842_1252_1_12496 s) (ec53842_1252_1_12647 s)

private theorem ec53842_1252_1_20228 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_483 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B)

private theorem ec53842_1252_1_20234 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_483 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B)

private theorem ec53842_1252_1_20245 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B)

private theorem ec53842_1252_1_20255 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20222 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20222 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20222 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_20222 s B)

private theorem ec53842_1252_1_20274 :
    ∀ (c s : Nat) (p : Nat.Primes), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_20129 s p) c)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20129 s p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_20129 s p) c) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20129 s p) → @LE.le Real Real.instLE (ec53842_1252_1_20129 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast c) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_20129 s p) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_1252_1_20129 s p) c).2.2

private theorem ec53842_1252_1_20293 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (ec53842_1252_1_12021 s) (ec53842_1252_1_19734 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_12256 s B (ec53842_1252_1_12021 s) (ec53842_1252_1_19734 s B) (ec53842_1252_1_14718 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_19734 s B)) (ec53842_1252_1_12066 s) hB

private theorem ec53842_1252_1_20299 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817973080068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_812 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)

private theorem ec53842_1252_1_20309 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)

private theorem ec53842_1252_1_20315 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12021 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19702 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_20043 s B hB)

private theorem ec53842_1252_1_20317 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817973080068) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)

private theorem ec53842_1252_1_20318 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817973080068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_812 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)

private theorem ec53842_1252_1_20322 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20306 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_20306 s B)

private theorem ec53842_1252_1_20325 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018462732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1099 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B)

private theorem ec53842_1252_1_20329 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018462732) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B)

private theorem ec53842_1252_1_20335 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B)

private theorem ec53842_1252_1_20341 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018462732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1099 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B)

private theorem ec53842_1252_1_20342 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_20306 s B)

private theorem ec53842_1252_1_20344 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19940 s B).1 (ec53842_1252_1_20044 s B hB) (ec53842_1252_1_12998 s)

private theorem ec53842_1252_1_20347 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_647 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1050 (ec53842_1252_1_20327 s B)

private theorem ec53842_1252_1_20350 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) d t :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1173 (ec53842_1252_1_20327 s B)

private theorem ec53842_1252_1_20352 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1096 (ec53842_1252_1_20327 s B)

private theorem ec53842_1252_1_20356 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20330 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20330 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20330 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_20330 s B)

private theorem ec53842_1252_1_20361 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1112 (ec53842_1252_1_20327 s B)

private theorem ec53842_1252_1_20367 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19734 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19734 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_19734 s B)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19734 s B) (ec53842_1252_1_20043 s B hB))

private theorem ec53842_1252_1_20371 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) ec53842_1252_1_576 ec53842_1252_1_1090 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_1090) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_20306 s B) ec53842_1252_1_576 ec53842_1252_1_1090

private theorem ec53842_1252_1_20440 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)

private theorem ec53842_1252_1_20445 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103880) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)

private theorem ec53842_1252_1_20449 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_743 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)

private theorem ec53842_1252_1_20450 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_743 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)

private theorem ec53842_1252_1_20457 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20442 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20442 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20442 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_20442 s B)

private theorem ec53842_1252_1_20461 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391717560324) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_763 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)

private theorem ec53842_1252_1_20463 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391717560324) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_763 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)

private theorem ec53842_1252_1_20464 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)

private theorem ec53842_1252_1_20466 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), Not (@LE.le Real Real.instLE (ec53842_1252_1_20387 c s p B) (ec53842_1252_1_19787 s B)) → @LT.lt Real Real.instLT (ec53842_1252_1_19787 s B) (ec53842_1252_1_20387 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_1252_1_20387 c s p B) (ec53842_1252_1_19787 s B)

private theorem ec53842_1252_1_20471 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391717560324) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)

private theorem ec53842_1252_1_20474 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20025 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20028 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_20025 s p) (ec53842_1252_1_20028 s p) (ec53842_1252_1_19983 s p)

private theorem ec53842_1252_1_20476 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20197 c s p) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20197 c s p) (ec53842_1252_1_19953 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20197 c s p) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20197 c s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20197 c s p) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20197 c s p) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20197 c s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B))))) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_20197 c s p) (ec53842_1252_1_19953 s B)).2.2.2.2.2.2.2.2.2

private theorem ec53842_1252_1_20482 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20473 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_20473 s B)

private theorem ec53842_1252_1_20490 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_20473 s B)

private theorem ec53842_1252_1_20491 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_19787 s B) (ec53842_1252_1_20387 c s p B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19787 s B) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19787 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20387 c s p B)) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec53842_1252_1_19787 s B) (ec53842_1252_1_20387 c s p B)

private theorem ec53842_1252_1_20496 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20197 c s p) (ec53842_1252_1_19953 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20197 c s p) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20197 c s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B))) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ (ec53842_1252_1_20476 c s p B).2.1

private theorem ec53842_1252_1_20511 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) ec53842_1252_1_576 ec53842_1252_1_1148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_1148) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_20473 s B) ec53842_1252_1_576 ec53842_1252_1_1148

private theorem ec53842_1252_1_20521 :
    ∀ (s : Nat) (B a : Real), @Eq Real (ec53842_1252_1_19776 s B a) (ec53842_1252_1_19769 s B a) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_1252_1_28 (ec53842_1252_1_19776 s B) (ec53842_1252_1_19769 s B) (@ec53842_1252_1_334 (ec53842_1252_1_19687 s B) (ec53842_1252_1_19703 s B) ec53842_1252_1_1280 (ec53842_1252_1_20208 s B))

private theorem ec53842_1252_1_20522 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19940 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_20344 s B hB)

private theorem ec53842_1252_1_20562 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_1252_1_689 (ec53842_1252_1_19755 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s)) (ec53842_1252_1_19882 s p (ec53842_1252_1_12160 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_1252_1_4 (ec53842_1252_1_689 (ec53842_1252_1_19755 s p)) (ec53842_1252_1_19882 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s) (ec53842_1252_1_12160 s) (@ec53842_1252_1_341 (ec53842_1252_1_19755 s p) (ec53842_1252_1_19813 s p) ec53842_1252_1_689 (@ec53842_1252_1_283 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s) (ec53842_1252_1_11713 s) (ec53842_1252_1_19712 p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits_def s))) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra_def s)

private theorem ec53842_1252_1_20578 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_19787 s B) (ec53842_1252_1_20387 c s p B) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_20387 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19787 s B) (ec53842_1252_1_20387 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19787 s B) (ec53842_1252_1_19791 s B))

private theorem ec53842_1252_1_20580 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) ec53842_1252_1_193 ec53842_1252_1_1526 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) ec53842_1252_1_193 (ec53842_1252_1_19968 s B) ec53842_1252_1_1526 (ec53842_1252_1_20245 s B)

private theorem ec53842_1252_1_20626 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) ec53842_1252_1_551 (ec53842_1252_1_19944 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20317 s B ec53842_1252_1_551 (ec53842_1252_1_19837 s B) (ec53842_1252_1_19944 s B) (ec53842_1252_1_20309 s B)

private theorem ec53842_1252_1_20631 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) (ec53842_1252_1_12322 s)) (ec53842_1252_1_20040 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_19883 s p) (ec53842_1252_1_12322 s) (ec53842_1252_1_19978 s p) (ec53842_1252_1_12496 s) (ec53842_1252_1_20040 s p) (ec53842_1252_1_19935 s p) (ec53842_1252_1_12461 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_19883 s p) ec53842_1252_1_576 (ec53842_1252_1_12496 s) (ec53842_1252_1_12496 s) (ec53842_1252_1_12663 s))

private theorem ec53842_1252_1_20651 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) ec53842_1252_1_783 (ec53842_1252_1_20062 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20329 s B ec53842_1252_1_783 (ec53842_1252_1_19754 B) (ec53842_1252_1_20062 s B) (ec53842_1252_1_20335 s B)

private theorem ec53842_1252_1_20676 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) ec53842_1252_1_464 (ec53842_1252_1_20073 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20350 s B ec53842_1252_1_464 (ec53842_1252_1_19953 s B) (ec53842_1252_1_20073 s B) (ec53842_1252_1_20361 s B)

private theorem ec53842_1252_1_20678 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_483 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20234 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4642394470355423590391713103872)) (ec53842_1252_1_20580 s B)

private theorem ec53842_1252_1_20696 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817968623628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) d t :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B)

private theorem ec53842_1252_1_20698 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817968623628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1081 d) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B)

private theorem ec53842_1252_1_20699 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B)

private theorem ec53842_1252_1_20701 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817968623628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1081 d) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B)

private theorem ec53842_1252_1_20708 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20694 c s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20694 c s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20694 c s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_20694 c s p B)

private theorem ec53842_1252_1_20748 :
    ∀ (s : Nat) (B : Real), @Eq Nat (ec53842_1252_1_19724 s B) (ec53842_1252_1_19922 s B) :=
  fun (s : Nat) (B : Real) ↦ @Eq.trans Nat (ec53842_1252_1_19724 s B) (ec53842_1252_1_1098 (ec53842_1252_1_19894 s B)) (ec53842_1252_1_19922 s B) (OAI.NumberTheory.Transcendence.LoopD.Engine.jets_def s B) (@congrArg Real Nat (ec53842_1252_1_19894 s B) (ec53842_1252_1_19914 s B) ec53842_1252_1_1098 (ec53842_1252_1_20521 s B (ec53842_1252_1_11962 s)))

private theorem ec53842_1252_1_20756 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) ec53842_1252_1_258 ec53842_1252_1_1712 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20317 s B ec53842_1252_1_258 (ec53842_1252_1_19734 s B) ec53842_1252_1_1712 (ec53842_1252_1_20626 s B)

private theorem ec53842_1252_1_20761 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_20387 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_19953 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_19953 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_1252_1_20387 c s p B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec53842_1252_1_20476 c s p B).1 (ec53842_1252_1_20016 s B))

private theorem ec53842_1252_1_20762 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) ec53842_1252_1_487 (ec53842_1252_1_20146 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20445 s B ec53842_1252_1_487 (ec53842_1252_1_19953 s B) (ec53842_1252_1_20146 s B) (ec53842_1252_1_20440 s B)

private theorem ec53842_1252_1_20794 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) ec53842_1252_1_383 (ec53842_1252_1_12713 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20329 s B ec53842_1252_1_383 (ec53842_1252_1_19837 s B) (ec53842_1252_1_12713 s) (ec53842_1252_1_20651 s B)

private theorem ec53842_1252_1_20796 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) ec53842_1252_1_372 (ec53842_1252_1_20156 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20471 s B ec53842_1252_1_372 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20156 s B) (ec53842_1252_1_20464 s B)

private theorem ec53842_1252_1_20827 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_1252_1_239 (ec53842_1252_1_19724 s B)) (ec53842_1252_1_239 (ec53842_1252_1_19922 s B)) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_1252_1_208 (ec53842_1252_1_19724 s B) (ec53842_1252_1_19922 s B) ec53842_1252_1_239 (ec53842_1252_1_20748 s B)

private theorem ec53842_1252_1_20856 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_19835 s p (ec53842_1252_1_11747 s)) (ec53842_1252_1_20082 s p (ec53842_1252_1_12025 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_1252_1_305 (ec53842_1252_1_19835 s p) (ec53842_1252_1_20082 s p) (ec53842_1252_1_11747 s) (ec53842_1252_1_12025 s) (@ec53842_1252_1_334 (ec53842_1252_1_19780 s p) (ec53842_1252_1_20025 s p) ec53842_1252_1_800 (@ec53842_1252_1_208 (ec53842_1252_1_19738 s p) (ec53842_1252_1_19996 s p) ec53842_1252_1_239 (ec53842_1252_1_20562 s p))) (ec53842_1252_1_12581 s)

private theorem ec53842_1252_1_20864 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) ec53842_1252_1_69 ec53842_1252_1_1555 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20350 s B ec53842_1252_1_69 (ec53842_1252_1_19968 s B) ec53842_1252_1_1555 (ec53842_1252_1_20676 s B)

private theorem ec53842_1252_1_20865 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B)) (ec53842_1252_1_19968 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 ec53842_1252_1_69) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20352 s B ec53842_1252_1_69 (ec53842_1252_1_19968 s B) ec53842_1252_1_1555 (ec53842_1252_1_20676 s B)

private theorem ec53842_1252_1_20882 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_812 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20299 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70837317968069817973080068)) (ec53842_1252_1_20756 s B)

private theorem ec53842_1252_1_20906 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) ec53842_1252_1_323 ec53842_1252_1_1368 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20329 s B ec53842_1252_1_323 (ec53842_1252_1_12320 s) ec53842_1252_1_1368 (ec53842_1252_1_20794 s B)

private theorem ec53842_1252_1_20948 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) ec53842_1252_1_95 ec53842_1252_1_1532 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20445 s B ec53842_1252_1_95 (ec53842_1252_1_19968 s B) ec53842_1252_1_1532 (ec53842_1252_1_20762 s B)

private theorem ec53842_1252_1_20979 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) ec53842_1252_1_19 ec53842_1252_1_1430 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20471 s B ec53842_1252_1_19 (ec53842_1252_1_19953 s B) ec53842_1252_1_1430 (ec53842_1252_1_20796 s B)

private theorem ec53842_1252_1_21127 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_743 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20449 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4642394470355423590391713103880)) (ec53842_1252_1_20948 s B)

private theorem ec53842_1252_1_21178 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_763 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20463 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4642394470355423590391717560324)) (ec53842_1252_1_20979 s B)

private theorem ec53842_1252_1_21182 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5119 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)

private theorem ec53842_1252_1_21184 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)

private theorem ec53842_1252_1_21186 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5119 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)

private theorem ec53842_1252_1_21187 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) d t :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)

private theorem ec53842_1252_1_21188 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21190 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21191 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21193 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21195 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21199 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21204 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) ec53842_1252_1_2813 ec53842_1252_1_5523 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2813) (Nat.mul n ec53842_1252_1_5523) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21190 c k s p B ec53842_1252_1_2813 ec53842_1252_1_5523

private theorem ec53842_1252_1_21224 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) d t :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)

private theorem ec53842_1252_1_21225 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5827 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)

private theorem ec53842_1252_1_21226 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)

private theorem ec53842_1252_1_21227 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5827 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)

private theorem ec53842_1252_1_21229 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21228 c k s p B)

private theorem ec53842_1252_1_21230 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21228 c k s p B)

private theorem ec53842_1252_1_21232 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21228 c k s p B)

private theorem ec53842_1252_1_21233 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21228 c k s p B)

private theorem ec53842_1252_1_21234 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21228 c k s p B)

private theorem ec53842_1252_1_21235 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21228 c k s p B)

private theorem ec53842_1252_1_21236 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21228 c k s p B)

private theorem ec53842_1252_1_21237 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21228 c k s p B)

private theorem ec53842_1252_1_21238 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21228 c k s p B)

private theorem ec53842_1252_1_21256 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) ec53842_1252_1_576 ec53842_1252_1_5927 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_5927) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21234 c k s p B ec53842_1252_1_576 ec53842_1252_1_5927

private theorem ec53842_1252_1_21264 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12450 s (ec53842_1252_1_19883 s p) (ec53842_1252_1_19911 s p) (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_12445 s (ec53842_1252_1_19883 s p)) (ec53842_1252_1_20028 s p) (ec53842_1252_1_20040 s p) (ec53842_1252_1_12384 s (ec53842_1252_1_19883 s p) (ec53842_1252_1_12496 s) (ec53842_1252_1_19978 s p) (ec53842_1252_1_20040 s p) (ec53842_1252_1_12461 s) (ec53842_1252_1_19935 s p) (ec53842_1252_1_20210 s p)) (ec53842_1252_1_20631 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_19999 s p)) (ec53842_1252_1_19872 s p)

private theorem ec53842_1252_1_21299 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) ec53842_1252_1_703 (ec53842_1252_1_20617 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20696 c s p B ec53842_1252_1_703 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20617 c s p B) (ec53842_1252_1_20699 c s p B)

private theorem ec53842_1252_1_21318 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20028 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19999 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) (ec53842_1252_1_21264 s p)

private theorem ec53842_1252_1_21377 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) ec53842_1252_1_352 (ec53842_1252_1_20479 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20696 c s p B ec53842_1252_1_352 (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20479 c s p B) (ec53842_1252_1_21299 c s p B)

private theorem ec53842_1252_1_21392 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)

private theorem ec53842_1252_1_21394 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)

private theorem ec53842_1252_1_21396 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)

private theorem ec53842_1252_1_21399 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) d t :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)

private theorem ec53842_1252_1_21400 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21402 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21403 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21409 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21410 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21412 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21414 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21415 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21420 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21423 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_576 ec53842_1252_1_7678 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_7678) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21409 c k s p B ec53842_1252_1_576 ec53842_1252_1_7678

private theorem ec53842_1252_1_21435 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) ec53842_1252_1_233 ec53842_1252_1_1373 :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20696 c s p B ec53842_1252_1_233 (ec53842_1252_1_20409 c s p B) ec53842_1252_1_1373 (ec53842_1252_1_21377 c s p B)

private theorem ec53842_1252_1_21447 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_5008 (ec53842_1252_1_21149 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_5008 (ec53842_1252_1_19754 B) (ec53842_1252_1_21149 c k s p B) (ec53842_1252_1_21184 c k s p B)

private theorem ec53842_1252_1_21451 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_5678 (ec53842_1252_1_21180 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_5678 (ec53842_1252_1_11868 s) (ec53842_1252_1_21180 c k s p B) (ec53842_1252_1_21226 c k s p B)

private theorem ec53842_1252_1_21495 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_4809 (ec53842_1252_1_21104 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_4809 (ec53842_1252_1_19837 s B) (ec53842_1252_1_21104 c k s p) (ec53842_1252_1_21447 c k s p B)

private theorem ec53842_1252_1_21501 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_5510 (ec53842_1252_1_21156 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_5510 (ec53842_1252_1_11923 s) (ec53842_1252_1_21156 c k s p B) (ec53842_1252_1_21451 c k s p B)

private theorem ec53842_1252_1_21529 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_7484 (ec53842_1252_1_21384 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_7484 (ec53842_1252_1_11868 s) (ec53842_1252_1_21384 c k s p B) (ec53842_1252_1_21396 c k s p B)

private theorem ec53842_1252_1_21532 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_11868 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_7484) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_7484 (ec53842_1252_1_11868 s) (ec53842_1252_1_21384 c k s p B) (ec53842_1252_1_21396 c k s p B)

private theorem ec53842_1252_1_21537 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_4649 (ec53842_1252_1_21071 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_4649 (ec53842_1252_1_12215 s) (ec53842_1252_1_21071 c k s p) (ec53842_1252_1_21495 c k s p B)

private theorem ec53842_1252_1_21547 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_5376 (ec53842_1252_1_21100 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_5376 (ec53842_1252_1_20078 s B) (ec53842_1252_1_21100 c k s p B) (ec53842_1252_1_21501 c k s p B)

private theorem ec53842_1252_1_21573 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_4483 (ec53842_1252_1_21019 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_4483 (ec53842_1252_1_12098 s) (ec53842_1252_1_21019 c k s p) (ec53842_1252_1_21537 c k s p B)

private theorem ec53842_1252_1_21579 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_5258 (ec53842_1252_1_21052 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_5258 (ec53842_1252_1_12288 s) (ec53842_1252_1_21052 c k s p B) (ec53842_1252_1_21547 c k s p B)

private theorem ec53842_1252_1_21598 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_4200 (ec53842_1252_1_20981 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_4200 (ec53842_1252_1_11886 s) (ec53842_1252_1_20981 c k s p) (ec53842_1252_1_21573 c k s p B)

private theorem ec53842_1252_1_21605 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_7345 (ec53842_1252_1_21382 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_7345 (ec53842_1252_1_11923 s) (ec53842_1252_1_21382 c k s p B) (ec53842_1252_1_21529 c k s p B)

private theorem ec53842_1252_1_21611 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_5115 (ec53842_1252_1_20995 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_5115 (ec53842_1252_1_12272 s) (ec53842_1252_1_20995 c k s p B) (ec53842_1252_1_21579 c k s p B)

private theorem ec53842_1252_1_21632 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_4012 (ec53842_1252_1_20973 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_4012 (ec53842_1252_1_12320 s) (ec53842_1252_1_20973 c k s p) (ec53842_1252_1_21598 c k s p B)

private theorem ec53842_1252_1_21636 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_4935 (ec53842_1252_1_20978 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_4935 (ec53842_1252_1_12342 s) (ec53842_1252_1_20978 c k s p B) (ec53842_1252_1_21611 c k s p B)

private theorem ec53842_1252_1_21662 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_3807 (ec53842_1252_1_20942 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_3807 (ec53842_1252_1_11878 s) (ec53842_1252_1_20942 c k s p) (ec53842_1252_1_21632 c k s p B)

private theorem ec53842_1252_1_21677 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_4760 (ec53842_1252_1_20944 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_4760 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20944 c k s p B) (ec53842_1252_1_21636 c k s p B)

private theorem ec53842_1252_1_21685 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_7298 (ec53842_1252_1_21380 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_7298 (ec53842_1252_1_11835 s) (ec53842_1252_1_21380 c k s p B) (ec53842_1252_1_21605 c k s p B)

private theorem ec53842_1252_1_21697 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_3735 (ec53842_1252_1_20897 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_3735 (ec53842_1252_1_19943 p) (ec53842_1252_1_20897 c k s p) (ec53842_1252_1_21662 c k s p B)

private theorem ec53842_1252_1_21709 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_4590 (ec53842_1252_1_20891 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_4590 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20891 c k s p B) (ec53842_1252_1_21677 c k s p B)

private theorem ec53842_1252_1_21723 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_3408 (ec53842_1252_1_20880 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_3408 (ec53842_1252_1_12414 k) (ec53842_1252_1_20880 c k s p) (ec53842_1252_1_21697 c k s p B)

private theorem ec53842_1252_1_21730 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_4365 (ec53842_1252_1_20874 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_4365 (ec53842_1252_1_19754 B) (ec53842_1252_1_20874 c k s p B) (ec53842_1252_1_21709 c k s p B)

private theorem ec53842_1252_1_21731 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)) (ec53842_1252_1_19754 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5827 ec53842_1252_1_4365) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21227 c k s p B ec53842_1252_1_4365 (ec53842_1252_1_19754 B) (ec53842_1252_1_20874 c k s p B) (ec53842_1252_1_21709 c k s p B)

private theorem ec53842_1252_1_21739 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_3295 (ec53842_1252_1_20809 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_3295 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20809 c k s p) (ec53842_1252_1_21723 c k s p B)

private theorem ec53842_1252_1_21741 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_7173 (ec53842_1252_1_21378 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_7173 (ec53842_1252_1_12135 s) (ec53842_1252_1_21378 c k s p B) (ec53842_1252_1_21685 c k s p B)

private theorem ec53842_1252_1_21752 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_4306 (ec53842_1252_1_20829 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_4306 (ec53842_1252_1_19837 s B) (ec53842_1252_1_20829 c k s p B) (ec53842_1252_1_21730 c k s p B)

private theorem ec53842_1252_1_21762 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_3006 (ec53842_1252_1_20782 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_3006 (ec53842_1252_1_12169 k) (ec53842_1252_1_20782 c k s p) (ec53842_1252_1_21739 c k s p B)

private theorem ec53842_1252_1_21768 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_4083 (ec53842_1252_1_20793 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_4083 (ec53842_1252_1_12215 s) (ec53842_1252_1_20793 c k s p B) (ec53842_1252_1_21752 c k s p B)

private theorem ec53842_1252_1_21777 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_2775 (ec53842_1252_1_20693 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_2775 (ec53842_1252_1_20065 s p) (ec53842_1252_1_20693 c k s p) (ec53842_1252_1_21762 c k s p B)

private theorem ec53842_1252_1_21785 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_3824 (ec53842_1252_1_20707 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_3824 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20707 c k s p B) (ec53842_1252_1_21768 c k s p B)

private theorem ec53842_1252_1_21792 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_7045 (ec53842_1252_1_21376 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_7045 (ec53842_1252_1_12166 s) (ec53842_1252_1_21376 c k s p B) (ec53842_1252_1_21741 c k s p B)

private theorem ec53842_1252_1_21794 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_2664 (ec53842_1252_1_20674 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_2664 (ec53842_1252_1_11895 k) (ec53842_1252_1_20674 c s p) (ec53842_1252_1_21777 c k s p B)

private theorem ec53842_1252_1_21806 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_3620 (ec53842_1252_1_20609 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_3620 (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20609 c k s p B) (ec53842_1252_1_21785 c k s p B)

private theorem ec53842_1252_1_21812 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_2505 (ec53842_1252_1_20628 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_2505 (ec53842_1252_1_19857 p) (ec53842_1252_1_20628 c s p) (ec53842_1252_1_21794 c k s p B)

private theorem ec53842_1252_1_21822 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_3541 (ec53842_1252_1_20303 k s B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_3541 (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20303 k s B) (ec53842_1252_1_21806 c k s p B)

private theorem ec53842_1252_1_21827 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_2162 (ec53842_1252_1_20602 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_2162 (ec53842_1252_1_4353 c) (ec53842_1252_1_20602 c s p) (ec53842_1252_1_21812 c k s p B)

private theorem ec53842_1252_1_21833 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_3254 (ec53842_1252_1_20161 k s B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_3254 (ec53842_1252_1_19734 s B) (ec53842_1252_1_20161 k s B) (ec53842_1252_1_21822 c k s p B)

private theorem ec53842_1252_1_21840 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6892 (ec53842_1252_1_21374 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6892 (ec53842_1252_1_12512 s) (ec53842_1252_1_21374 c k s p B) (ec53842_1252_1_21792 c k s p B)

private theorem ec53842_1252_1_21841 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_1997 (ec53842_1252_1_20581 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_1997 (ec53842_1252_1_614 c) (ec53842_1252_1_20581 c s p) (ec53842_1252_1_21827 c k s p B)

private theorem ec53842_1252_1_21847 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_2975 (ec53842_1252_1_19742 k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_2975 (ec53842_1252_1_19900 s B) (ec53842_1252_1_19742 k s) (ec53842_1252_1_21833 c k s p B)

private theorem ec53842_1252_1_21854 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_1723 (ec53842_1252_1_20402 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_1723 (ec53842_1252_1_20174 s p) (ec53842_1252_1_20402 c s p) (ec53842_1252_1_21841 c k s p B)

private theorem ec53842_1252_1_21860 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_2754 (ec53842_1252_1_19711 k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_2754 (ec53842_1252_1_11886 s) (ec53842_1252_1_19711 k s) (ec53842_1252_1_21847 c k s p B)

private theorem ec53842_1252_1_21867 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_1210 (ec53842_1252_1_20328 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_1210 (ec53842_1252_1_344 c) (ec53842_1252_1_20328 c s p) (ec53842_1252_1_21854 c k s p B)

private theorem ec53842_1252_1_21875 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_2619 (ec53842_1252_1_19697 k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_2619 (ec53842_1252_1_12320 s) (ec53842_1252_1_19697 k s) (ec53842_1252_1_21860 c k s p B)

private theorem ec53842_1252_1_21881 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_712 ec53842_1252_1_5606 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_712 (ec53842_1252_1_20223 c s p) ec53842_1252_1_5606 (ec53842_1252_1_21867 c k s p B)

private theorem ec53842_1252_1_21886 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_2478 (ec53842_1252_1_19721 k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_2478 (ec53842_1252_1_11878 s) (ec53842_1252_1_19721 k s) (ec53842_1252_1_21875 c k s p B)

private theorem ec53842_1252_1_21887 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6823 (ec53842_1252_1_21368 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6823 (ec53842_1252_1_20096 s p) (ec53842_1252_1_21368 c k s p B) (ec53842_1252_1_21840 c k s p B)

private theorem ec53842_1252_1_21895 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5119 ec53842_1252_1_393) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21186 c k s p B ec53842_1252_1_393 ec53842_1252_1_2813 ec53842_1252_1_3112 (ec53842_1252_1_21881 c k s p B)

private theorem ec53842_1252_1_21899 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_2247 (ec53842_1252_1_19760 k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_2247 (ec53842_1252_1_12169 k) (ec53842_1252_1_19760 k s) (ec53842_1252_1_21886 c k s p B)

private theorem ec53842_1252_1_21912 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_1991 (ec53842_1252_1_19730 k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_1991 (ec53842_1252_1_11895 k) (ec53842_1252_1_19730 k s) (ec53842_1252_1_21899 c k s p B)

private theorem ec53842_1252_1_21913 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_11895 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5827 ec53842_1252_1_1991) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21225 c k s p B ec53842_1252_1_1991 (ec53842_1252_1_11895 k) (ec53842_1252_1_19730 k s) (ec53842_1252_1_21899 c k s p B)

private theorem ec53842_1252_1_21921 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_1425 (ec53842_1252_1_19745 k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_1425 (ec53842_1252_1_12021 s) (ec53842_1252_1_19745 k s) (ec53842_1252_1_21912 c k s p B)

private theorem ec53842_1252_1_21928 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6736 (ec53842_1252_1_21367 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6736 (ec53842_1252_1_12288 s) (ec53842_1252_1_21367 c k s p B) (ec53842_1252_1_21887 c k s p B)

private theorem ec53842_1252_1_21931 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_1015 (ec53842_1252_1_12184 k) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_1015 (ec53842_1252_1_11872 s) (ec53842_1252_1_12184 k) (ec53842_1252_1_21921 c k s p B)

private theorem ec53842_1252_1_21938 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_809 ec53842_1252_1_5614 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_809 (ec53842_1252_1_239 k) ec53842_1252_1_5614 (ec53842_1252_1_21931 c k s p B)

private theorem ec53842_1252_1_21943 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_525 ec53842_1252_1_3124 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_525 ec53842_1252_1_2813 ec53842_1252_1_3124 (ec53842_1252_1_21938 c k s p B)

private theorem ec53842_1252_1_21951 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) ec53842_1252_1_226 ec53842_1252_1_1681 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21224 c k s p B ec53842_1252_1_226 ec53842_1252_1_984 ec53842_1252_1_1681 (ec53842_1252_1_21943 c k s p B)

private theorem ec53842_1252_1_21952 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)) ec53842_1252_1_984 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5827 ec53842_1252_1_226) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21227 c k s p B ec53842_1252_1_226 ec53842_1252_1_984 ec53842_1252_1_1681 (ec53842_1252_1_21943 c k s p B)

private theorem ec53842_1252_1_21956 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6630 (ec53842_1252_1_21365 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6630 (ec53842_1252_1_12272 s) (ec53842_1252_1_21365 c k s p B) (ec53842_1252_1_21928 c k s p B)

private theorem ec53842_1252_1_21960 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5827 (nat_lit 1)) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21227 c k s p B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3310089766545638466850400064921246918579400)) (ec53842_1252_1_21951 c k s p B)

private theorem ec53842_1252_1_21963 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_5927) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21256 c k s p B (nat_lit 1048576) (ec53842_1252_1_21960 c k s p B)

private theorem ec53842_1252_1_21976 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6434 (ec53842_1252_1_21363 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6434 (ec53842_1252_1_12342 s) (ec53842_1252_1_21363 c k s p B) (ec53842_1252_1_21956 c k s p B)

private theorem ec53842_1252_1_21993 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6347 (ec53842_1252_1_21359 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6347 (ec53842_1252_1_19811 s B) (ec53842_1252_1_21359 c k s p B) (ec53842_1252_1_21976 c k s p B)

private theorem ec53842_1252_1_22006 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6185 (ec53842_1252_1_21352 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6185 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21352 c k s p B) (ec53842_1252_1_21993 c k s p B)

private theorem ec53842_1252_1_22014 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6051 (ec53842_1252_1_21350 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6051 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21350 c k s p B) (ec53842_1252_1_22006 c k s p B)

private theorem ec53842_1252_1_22020 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5904 (ec53842_1252_1_21348 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5904 (ec53842_1252_1_12324 s) (ec53842_1252_1_21348 c k s p B) (ec53842_1252_1_22014 c k s p B)

private theorem ec53842_1252_1_22025 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5811 (ec53842_1252_1_21345 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5811 (ec53842_1252_1_20099 s p) (ec53842_1252_1_21345 c k s p B) (ec53842_1252_1_22020 c k s p B)

private theorem ec53842_1252_1_22028 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5688 (ec53842_1252_1_21313 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5688 (ec53842_1252_1_20271 c s p) (ec53842_1252_1_21313 c k s p B) (ec53842_1252_1_22025 c k s p B)

private theorem ec53842_1252_1_22043 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec53842_1252_1_20271 c s p))) (Nat.mul (nat_lit 3) ec53842_1252_1_9210) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21403 c k s p B (ec53842_1252_1_20271 c s p) ec53842_1252_1_9210 (nat_lit 3) (ec53842_1252_1_21392 c k s p B ec53842_1252_1_5688 (ec53842_1252_1_20271 c s p) (ec53842_1252_1_21313 c k s p B) (ec53842_1252_1_22025 c k s p B))

private theorem ec53842_1252_1_22059 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5544 (ec53842_1252_1_21292 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5544 (ec53842_1252_1_19754 B) (ec53842_1252_1_21292 c k s p B) (ec53842_1252_1_22028 c k s p B)

private theorem ec53842_1252_1_22084 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_20233 c s p) ec53842_1252_1_9130 → @LT.lt Real Real.instLT (ec53842_1252_1_20312 c s p) (ec53842_1252_1_20233 c s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9220 ec53842_1252_1_9130) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21410 c k s p B (ec53842_1252_1_20312 c s p) (ec53842_1252_1_20233 c s p) ec53842_1252_1_9220 ec53842_1252_1_9130 (ec53842_1252_1_22043 c k s p B)

private theorem ec53842_1252_1_22108 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11886 s) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7185 ec53842_1252_1_6115) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21229 c k s p B (ec53842_1252_1_11886 s) ec53842_1252_1_965 ec53842_1252_1_7185 ec53842_1252_1_6115 (ec53842_1252_1_21227 c k s p B ec53842_1252_1_2754 (ec53842_1252_1_11886 s) (ec53842_1252_1_19711 k s) (ec53842_1252_1_21847 c k s p B)) (ec53842_1252_1_21963 c k s p B)

private theorem ec53842_1252_1_22111 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LE.le Real Real.instLE (ec53842_1252_1_19837 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20223 c s p) ec53842_1252_1_2992) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_7685 ec53842_1252_1_8441) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21195 c k s p B (ec53842_1252_1_19837 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20223 c s p) ec53842_1252_1_2992) ec53842_1252_1_7685 ec53842_1252_1_8441 (ec53842_1252_1_21182 c k s p B ec53842_1252_1_4809 (ec53842_1252_1_19837 s B) (ec53842_1252_1_21104 c k s p) (ec53842_1252_1_21447 c k s p B)) (ec53842_1252_1_21193 c k s p B (ec53842_1252_1_20223 c s p) ec53842_1252_1_2992 ec53842_1252_1_5629 ec53842_1252_1_5718 (ec53842_1252_1_21186 c k s p B ec53842_1252_1_712 (ec53842_1252_1_20223 c s p) ec53842_1252_1_5606 (ec53842_1252_1_21867 c k s p B)) (ec53842_1252_1_21204 c k s p B (nat_lit 2) (ec53842_1252_1_21895 c k s p B)))

private theorem ec53842_1252_1_22115 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_20054 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20078 s B) ec53842_1252_1_2947) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add ec53842_1252_1_7635 ec53842_1252_1_9713) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21236 c k s p B (ec53842_1252_1_20054 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20078 s B) ec53842_1252_1_2947) ec53842_1252_1_7635 ec53842_1252_1_9713 (ec53842_1252_1_21225 c k s p B ec53842_1252_1_3824 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20707 c k s p B) (ec53842_1252_1_21768 c k s p B)) (ec53842_1252_1_21229 c k s p B (ec53842_1252_1_20078 s B) ec53842_1252_1_2947 ec53842_1252_1_8378 ec53842_1252_1_6332 (ec53842_1252_1_21227 c k s p B ec53842_1252_1_5376 (ec53842_1252_1_20078 s B) (ec53842_1252_1_21100 c k s p B) (ec53842_1252_1_21501 c k s p B)) (ec53842_1252_1_21234 c k s p B ec53842_1252_1_2813 ec53842_1252_1_6174 (nat_lit 1) (ec53842_1252_1_21227 c k s p B ec53842_1252_1_525 ec53842_1252_1_2813 ec53842_1252_1_3124 (ec53842_1252_1_21938 c k s p B))))

private theorem ec53842_1252_1_22137 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5403 (ec53842_1252_1_21269 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5403 (ec53842_1252_1_19837 s B) (ec53842_1252_1_21269 c k s p B) (ec53842_1252_1_22059 c k s p B)

private theorem ec53842_1252_1_22188 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add ec53842_1252_1_10282 ec53842_1252_1_9477) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21232 c k s p B ec53842_1252_1_10282 ec53842_1252_1_9477 Bool.false Bool.false (ec53842_1252_1_21235 c k s p B ec53842_1252_1_10266 Bool.false (nat_lit 6399) (ec53842_1252_1_21237 c k s p B (ec53842_1252_1_11868 s) (ec53842_1252_1_12288 s) ec53842_1252_1_8463 ec53842_1252_1_8265 (ec53842_1252_1_21225 c k s p B ec53842_1252_1_5678 (ec53842_1252_1_11868 s) (ec53842_1252_1_21180 c k s p B) (ec53842_1252_1_21226 c k s p B)) (ec53842_1252_1_21227 c k s p B ec53842_1252_1_5258 (ec53842_1252_1_12288 s) (ec53842_1252_1_21052 c k s p B) (ec53842_1252_1_21547 c k s p B)) (ec53842_1252_1_12054 s))) (ec53842_1252_1_21235 c k s p B ec53842_1252_1_9429 Bool.false (nat_lit 417785599) (ec53842_1252_1_21238 c k s p B ec53842_1252_1_984 (ec53842_1252_1_19754 B) ec53842_1252_1_6062 ec53842_1252_1_7920 (ec53842_1252_1_21225 c k s p B ec53842_1252_1_226 ec53842_1252_1_984 ec53842_1252_1_1681 (ec53842_1252_1_21943 c k s p B)) (ec53842_1252_1_21731 c k s p B) (ec53842_1252_1_19766 B hB)))

private theorem ec53842_1252_1_22199 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5242 (ec53842_1252_1_21240 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5242 (ec53842_1252_1_20182 c s p) (ec53842_1252_1_21240 c k s p B) (ec53842_1252_1_22137 c k s p B)

private theorem ec53842_1252_1_22200 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_20182 c s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_5242) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_5242 (ec53842_1252_1_20182 c s p) (ec53842_1252_1_21240 c k s p B) (ec53842_1252_1_22137 c k s p B)

private theorem ec53842_1252_1_22201 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_20182 c s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_5242) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_5242 (ec53842_1252_1_20182 c s p) (ec53842_1252_1_21240 c k s p B) (ec53842_1252_1_22137 c k s p B)

private theorem ec53842_1252_1_22207 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20451 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add ec53842_1252_1_7506 ec53842_1252_1_9783) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21233 c k s p B (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20451 c s p B) ec53842_1252_1_7506 ec53842_1252_1_9783 (ec53842_1252_1_21225 c k s p B ec53842_1252_1_3541 (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20303 k s B) (ec53842_1252_1_21806 c k s p B)) (ec53842_1252_1_21229 c k s p B (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20054 s B) ec53842_1252_1_7575 ec53842_1252_1_7634 (ec53842_1252_1_21227 c k s p B ec53842_1252_1_3620 (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20609 c k s p B) (ec53842_1252_1_21785 c k s p B)) (ec53842_1252_1_21227 c k s p B ec53842_1252_1_3824 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20707 c k s p B) (ec53842_1252_1_21768 c k s p B)))

private theorem ec53842_1252_1_22208 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) ec53842_1252_1_11039 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add ec53842_1252_1_11067 ec53842_1252_1_11039) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21232 c k s p B ec53842_1252_1_11067 ec53842_1252_1_11039 Bool.false Bool.true (ec53842_1252_1_22188 c k s p B hB)

private theorem ec53842_1252_1_22249 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_1252_1_20182 c s p)) (Nat.mul (nat_lit 4) ec53842_1252_1_9078) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21409 c k s p B (ec53842_1252_1_20182 c s p) ec53842_1252_1_9078 (nat_lit 4) (ec53842_1252_1_22201 c k s p B)

private theorem ec53842_1252_1_22250 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53842_1252_1_20182 c s p))) (Nat.mul (nat_lit 4) ec53842_1252_1_9077) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21403 c k s p B (ec53842_1252_1_20182 c s p) ec53842_1252_1_9077 (nat_lit 4) (ec53842_1252_1_22200 c k s p B)

private theorem ec53842_1252_1_22268 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5086 (ec53842_1252_1_21216 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5086 (ec53842_1252_1_12215 s) (ec53842_1252_1_21216 c k s p B) (ec53842_1252_1_22199 c k s p B)

private theorem ec53842_1252_1_22270 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_12215 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_5086) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_5086 (ec53842_1252_1_12215 s) (ec53842_1252_1_21216 c k s p B) (ec53842_1252_1_22199 c k s p B)

private theorem ec53842_1252_1_22274 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_239 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_6308 ec53842_1252_1_6115) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21229 c k s p B (ec53842_1252_1_239 k) ec53842_1252_1_965 ec53842_1252_1_6308 ec53842_1252_1_6115 (ec53842_1252_1_21227 c k s p B ec53842_1252_1_809 (ec53842_1252_1_239 k) ec53842_1252_1_5614 (ec53842_1252_1_21931 c k s p B)) (ec53842_1252_1_21963 c k s p B)

private theorem ec53842_1252_1_22292 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_19734 s B) ec53842_1252_1_8810 → @LT.lt Real Real.instLT (ec53842_1252_1_20233 c s p) (ec53842_1252_1_19734 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9122 ec53842_1252_1_8810) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21410 c k s p B (ec53842_1252_1_20233 c s p) (ec53842_1252_1_19734 s B) ec53842_1252_1_9122 ec53842_1252_1_8810 (ec53842_1252_1_22250 c k s p B)

private theorem ec53842_1252_1_22303 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12342 s) (ec53842_1252_1_12462 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9397 ec53842_1252_1_9470) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21400 c k s p B (ec53842_1252_1_12342 s) (ec53842_1252_1_12462 s) ec53842_1252_1_9397 ec53842_1252_1_9470 (ec53842_1252_1_21392 c k s p B ec53842_1252_1_6434 (ec53842_1252_1_12342 s) (ec53842_1252_1_21363 c k s p B) (ec53842_1252_1_21956 c k s p B)) (ec53842_1252_1_21392 c k s p B ec53842_1252_1_6736 (ec53842_1252_1_12288 s) (ec53842_1252_1_21367 c k s p B) (ec53842_1252_1_21887 c k s p B))

private theorem ec53842_1252_1_22304 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9397 ec53842_1252_1_9470) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22303 c k s p B (ec53842_1252_1_12340 s)

private theorem ec53842_1252_1_22323 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_20054 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_4970) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_4970 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21140 c k s p B) (ec53842_1252_1_22268 c k s p B)

private theorem ec53842_1252_1_22324 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_20054 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_4970) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_4970 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21140 c k s p B) (ec53842_1252_1_22268 c k s p B)

private theorem ec53842_1252_1_22325 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_4970 (ec53842_1252_1_21140 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_4970 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21140 c k s p B) (ec53842_1252_1_22268 c k s p B)

private theorem ec53842_1252_1_22337 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 240844799)) ec53842_1252_1_10863) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10863 Bool.false (nat_lit 240844799) (ec53842_1252_1_22304 c k s p B)

private theorem ec53842_1252_1_22354 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12324 s) (ec53842_1252_1_12166 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9279 ec53842_1252_1_9561) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21400 c k s p B (ec53842_1252_1_12324 s) (ec53842_1252_1_12166 s) ec53842_1252_1_9279 ec53842_1252_1_9561 (ec53842_1252_1_21392 c k s p B ec53842_1252_1_5904 (ec53842_1252_1_12324 s) (ec53842_1252_1_21348 c k s p B) (ec53842_1252_1_22014 c k s p B)) (ec53842_1252_1_21394 c k s p B ec53842_1252_1_7045 (ec53842_1252_1_12166 s) (ec53842_1252_1_21376 c k s p B) (ec53842_1252_1_21741 c k s p B))

private theorem ec53842_1252_1_22355 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9279 ec53842_1252_1_9561) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22354 c k s p B (ec53842_1252_1_13137 s)

private theorem ec53842_1252_1_22362 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_20070 s B) ec53842_1252_1_10487 → @LE.le Real Real.instLE (ec53842_1252_1_20054 s B) (ec53842_1252_1_20070 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8999 ec53842_1252_1_10487) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21402 c k s p B (ec53842_1252_1_20054 s B) (ec53842_1252_1_20070 s B) ec53842_1252_1_8999 ec53842_1252_1_10487 (ec53842_1252_1_22323 c k s p B)

private theorem ec53842_1252_1_22369 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_20259 c s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_4755) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_4755 (ec53842_1252_1_20259 c s p) (ec53842_1252_1_21009 c k s p B) (ec53842_1252_1_22325 c k s p B)

private theorem ec53842_1252_1_22370 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_20259 c s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_4755) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_4755 (ec53842_1252_1_20259 c s p) (ec53842_1252_1_21009 c k s p B) (ec53842_1252_1_22325 c k s p B)

private theorem ec53842_1252_1_22371 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_4755 (ec53842_1252_1_21009 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_4755 (ec53842_1252_1_20259 c s p) (ec53842_1252_1_21009 c k s p B) (ec53842_1252_1_22325 c k s p B)

private theorem ec53842_1252_1_22374 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_10939 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10879 ec53842_1252_1_10939) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_10879 ec53842_1252_1_10939 Bool.false Bool.false (ec53842_1252_1_22337 c k s p B)

private theorem ec53842_1252_1_22383 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 233499391999)) ec53842_1252_1_10850) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10850 Bool.false (nat_lit 233499391999) (ec53842_1252_1_22355 c k s p B)

private theorem ec53842_1252_1_22399 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_20054 s B) ec53842_1252_1_8997 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20054 s B)) (Nat.add ec53842_1252_1_8967 ec53842_1252_1_8997) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21412 c k s p B (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20054 s B) ec53842_1252_1_8967 ec53842_1252_1_8997 (ec53842_1252_1_22370 c k s p B)

private theorem ec53842_1252_1_22400 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_20271 c s p) ec53842_1252_1_9190 → @Eq Real (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20271 c s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8961 ec53842_1252_1_9190) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21400 c k s p B (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20271 c s p) ec53842_1252_1_8961 ec53842_1252_1_9190 (ec53842_1252_1_22369 c k s p B)

private theorem ec53842_1252_1_22406 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_11914 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_4533) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_4533 (ec53842_1252_1_11914 s) (ec53842_1252_1_20980 c k s p B) (ec53842_1252_1_22371 c k s p B)

private theorem ec53842_1252_1_22408 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_4533 (ec53842_1252_1_20980 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_4533 (ec53842_1252_1_11914 s) (ec53842_1252_1_20980 c k s p B) (ec53842_1252_1_22371 c k s p B)

private theorem ec53842_1252_1_22441 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20096 s p) (ec53842_1252_1_20061 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9321 ec53842_1252_1_9495) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21415 c k s p B (ec53842_1252_1_20061 s p) (ec53842_1252_1_20096 s p) ec53842_1252_1_9321 ec53842_1252_1_9495 (ec53842_1252_1_21392 c k s p B ec53842_1252_1_6051 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21350 c k s p B) (ec53842_1252_1_22006 c k s p B)) (ec53842_1252_1_21394 c k s p B ec53842_1252_1_6823 (ec53842_1252_1_20096 s p) (ec53842_1252_1_21368 c k s p B) (ec53842_1252_1_21840 c k s p B))

private theorem ec53842_1252_1_22463 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20223 c s p) (ec53842_1252_1_853 c (ec53842_1252_1_20174 s p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_5634 ec53842_1252_1_8712) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21188 c k s p B (ec53842_1252_1_20223 c s p) (ec53842_1252_1_853 c (ec53842_1252_1_20174 s p)) ec53842_1252_1_5634 ec53842_1252_1_8712 (ec53842_1252_1_21182 c k s p B ec53842_1252_1_712 (ec53842_1252_1_20223 c s p) ec53842_1252_1_5606 (ec53842_1252_1_21867 c k s p B)) (ec53842_1252_1_21193 c k s p B (ec53842_1252_1_614 c) (ec53842_1252_1_20174 s p) ec53842_1252_1_6122 ec53842_1252_1_5960 (ec53842_1252_1_21186 c k s p B ec53842_1252_1_1997 (ec53842_1252_1_614 c) (ec53842_1252_1_20581 c s p) (ec53842_1252_1_21827 c k s p B)) (ec53842_1252_1_21186 c k s p B ec53842_1252_1_1723 (ec53842_1252_1_20174 s p) (ec53842_1252_1_20402 c s p) (ec53842_1252_1_21841 c k s p B)))

private theorem ec53842_1252_1_22467 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9321 ec53842_1252_1_9495) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22441 c k s p B (ec53842_1252_1_21318 s p)

private theorem ec53842_1252_1_22483 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_20409 c s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_4482) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_4482 (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20867 k s p B) (ec53842_1252_1_22408 c k s p B)

private theorem ec53842_1252_1_22484 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_4482 (ec53842_1252_1_20867 k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_4482 (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20867 k s p B) (ec53842_1252_1_22408 c k s p B)

private theorem ec53842_1252_1_22485 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_20409 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_4482) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_4482 (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20867 k s p B) (ec53842_1252_1_22408 c k s p B)

private theorem ec53842_1252_1_22500 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 638474899)) ec53842_1252_1_10843) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10843 Bool.false (nat_lit 638474899) (ec53842_1252_1_22467 c k s p B)

private theorem ec53842_1252_1_22518 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_20451 c s p B) ec53842_1252_1_10586 → @Eq Real (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20451 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8889 ec53842_1252_1_10586) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21400 c k s p B (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20451 c s p B) ec53842_1252_1_8889 ec53842_1252_1_10586 (ec53842_1252_1_22483 c k s p B)

private theorem ec53842_1252_1_22521 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_4233 (ec53842_1252_1_20830 k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_4233 (ec53842_1252_1_19734 s B) (ec53842_1252_1_20830 k s p B) (ec53842_1252_1_22484 c k s p B)

private theorem ec53842_1252_1_22522 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_19734 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_4233) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_4233 (ec53842_1252_1_19734 s B) (ec53842_1252_1_20830 k s p B) (ec53842_1252_1_22484 c k s p B)

private theorem ec53842_1252_1_22523 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_19734 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_4233) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_4233 (ec53842_1252_1_19734 s B) (ec53842_1252_1_20830 k s p B) (ec53842_1252_1_22484 c k s p B)

private theorem ec53842_1252_1_22527 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_11301 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10852 ec53842_1252_1_11301) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_10852 ec53842_1252_1_11301 Bool.false Bool.true (ec53842_1252_1_22500 c k s p B)

private theorem ec53842_1252_1_22539 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12453 s) (ec53842_1252_1_12159 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add ec53842_1252_1_7819 ec53842_1252_1_9169) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21236 c k s p B (ec53842_1252_1_12453 s) (ec53842_1252_1_12159 s) ec53842_1252_1_7819 ec53842_1252_1_9169 (ec53842_1252_1_21230 c k s p B (ec53842_1252_1_12215 s) ec53842_1252_1_7737 (nat_lit 65536) (ec53842_1252_1_21225 c k s p B ec53842_1252_1_4083 (ec53842_1252_1_12215 s) (ec53842_1252_1_20793 c k s p B) (ec53842_1252_1_21752 c k s p B))) (ec53842_1252_1_22108 c k s p B)

private theorem ec53842_1252_1_22543 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add ec53842_1252_1_7819 ec53842_1252_1_9169) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22539 c k s p B (ec53842_1252_1_12999 s)

private theorem ec53842_1252_1_22550 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20099 s p) (ec53842_1252_1_20096 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9488 ec53842_1252_1_9231) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21415 c k s p B (ec53842_1252_1_20096 s p) (ec53842_1252_1_20099 s p) ec53842_1252_1_9488 ec53842_1252_1_9231 (ec53842_1252_1_21392 c k s p B ec53842_1252_1_6823 (ec53842_1252_1_20096 s p) (ec53842_1252_1_21368 c k s p B) (ec53842_1252_1_21840 c k s p B)) (ec53842_1252_1_21394 c k s p B ec53842_1252_1_5811 (ec53842_1252_1_20099 s p) (ec53842_1252_1_21345 c k s p B) (ec53842_1252_1_22020 c k s p B))

private theorem ec53842_1252_1_22555 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9488 ec53842_1252_1_9231) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22550 c k s p B (ec53842_1252_1_20474 s p)

private theorem ec53842_1252_1_22557 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.mul (Nat.succ (nat_lit 417791999)) ec53842_1252_1_10396) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21235 c k s p B ec53842_1252_1_10396 Bool.true (nat_lit 417791999) (ec53842_1252_1_22543 c k s p B)

private theorem ec53842_1252_1_22558 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_19900 s B) ec53842_1252_1_8749 → @Eq Real (ec53842_1252_1_19900 s B) (ec53842_1252_1_19734 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8816 ec53842_1252_1_8749) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21415 c k s p B (ec53842_1252_1_19734 s B) (ec53842_1252_1_19900 s B) ec53842_1252_1_8816 ec53842_1252_1_8749 (ec53842_1252_1_22523 c k s p B)

private theorem ec53842_1252_1_22564 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_19900 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_4091) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_4091 (ec53842_1252_1_19900 s B) (ec53842_1252_1_20775 k s p) (ec53842_1252_1_22521 c k s p B)

private theorem ec53842_1252_1_22565 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_4091 (ec53842_1252_1_20775 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_4091 (ec53842_1252_1_19900 s B) (ec53842_1252_1_20775 k s p) (ec53842_1252_1_22521 c k s p B)

private theorem ec53842_1252_1_22566 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_19900 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_4091) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_4091 (ec53842_1252_1_19900 s B) (ec53842_1252_1_20775 k s p) (ec53842_1252_1_22521 c k s p B)

private theorem ec53842_1252_1_22571 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) ec53842_1252_1_11129 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add ec53842_1252_1_10427 ec53842_1252_1_11129) (Bool.or Bool.true Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21232 c k s p B ec53842_1252_1_10427 ec53842_1252_1_11129 Bool.true Bool.false (ec53842_1252_1_22557 c k s p B)

private theorem ec53842_1252_1_22589 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 638474899)) ec53842_1252_1_10828) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10828 Bool.false (nat_lit 638474899) (ec53842_1252_1_22555 c k s p B)

private theorem ec53842_1252_1_22599 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_20409 c s p B) ec53842_1252_1_8865 → @LT.lt Real Real.instLT (ec53842_1252_1_19900 s B) (ec53842_1252_1_20409 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8780 ec53842_1252_1_8865) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21410 c k s p B (ec53842_1252_1_19900 s B) (ec53842_1252_1_20409 c s p B) ec53842_1252_1_8780 ec53842_1252_1_8865 (ec53842_1252_1_22566 c k s p B)

private theorem ec53842_1252_1_22602 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_11838 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_3872) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_3872 (ec53842_1252_1_11838 s) (ec53842_1252_1_20741 k s p) (ec53842_1252_1_22565 c k s p B)

private theorem ec53842_1252_1_22603 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_3872 (ec53842_1252_1_20741 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_3872 (ec53842_1252_1_11838 s) (ec53842_1252_1_20741 k s p) (ec53842_1252_1_22565 c k s p B)

private theorem ec53842_1252_1_22621 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_10867 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10840 ec53842_1252_1_10867) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_10840 ec53842_1252_1_10867 Bool.false Bool.false (ec53842_1252_1_22589 c k s p B)

private theorem ec53842_1252_1_22624 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add ec53842_1252_1_9702 ec53842_1252_1_11149) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21232 c k s p B ec53842_1252_1_9702 ec53842_1252_1_11149 Bool.false Bool.false (ec53842_1252_1_21235 c k s p B ec53842_1252_1_9635 Bool.false (nat_lit 27380416511999) (ec53842_1252_1_21237 c k s p B (ec53842_1252_1_12124 s) (ec53842_1252_1_12215 s) ec53842_1252_1_7013 ec53842_1252_1_7774 (ec53842_1252_1_21230 c k s p B (ec53842_1252_1_11878 s) ec53842_1252_1_6929 (nat_lit 25000) (ec53842_1252_1_21225 c k s p B ec53842_1252_1_2478 (ec53842_1252_1_11878 s) (ec53842_1252_1_19721 k s) (ec53842_1252_1_21875 c k s p B))) (ec53842_1252_1_21227 c k s p B ec53842_1252_1_4083 (ec53842_1252_1_12215 s) (ec53842_1252_1_20793 c k s p B) (ec53842_1252_1_21752 c k s p B)) (ec53842_1252_1_12569 s))) (ec53842_1252_1_21232 c k s p B ec53842_1252_1_10202 ec53842_1252_1_10253 Bool.false Bool.false (ec53842_1252_1_21235 c k s p B ec53842_1252_1_10173 Bool.false (nat_lit 6399) (ec53842_1252_1_21233 c k s p B (ec53842_1252_1_12342 s) (ec53842_1252_1_12462 s) ec53842_1252_1_8151 ec53842_1252_1_8263 (ec53842_1252_1_21225 c k s p B ec53842_1252_1_4935 (ec53842_1252_1_12342 s) (ec53842_1252_1_20978 c k s p B) (ec53842_1252_1_21611 c k s p B)) (ec53842_1252_1_21225 c k s p B ec53842_1252_1_5258 (ec53842_1252_1_12288 s) (ec53842_1252_1_21052 c k s p B) (ec53842_1252_1_21547 c k s p B)) (ec53842_1252_1_12340 s))) (ec53842_1252_1_21235 c k s p B ec53842_1252_1_10237 Bool.false (nat_lit 6399) (ec53842_1252_1_21233 c k s p B (ec53842_1252_1_12272 s) (ec53842_1252_1_11923 s) ec53842_1252_1_8219 ec53842_1252_1_8405 (ec53842_1252_1_21225 c k s p B ec53842_1252_1_5115 (ec53842_1252_1_12272 s) (ec53842_1252_1_20995 c k s p B) (ec53842_1252_1_21579 c k s p B)) (ec53842_1252_1_21227 c k s p B ec53842_1252_1_5510 (ec53842_1252_1_11923 s) (ec53842_1252_1_21156 c k s p B) (ec53842_1252_1_21451 c k s p B)) (ec53842_1252_1_12053 s))))

private theorem ec53842_1252_1_22632 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_11914 s) ec53842_1252_1_8933 → @Eq Real (ec53842_1252_1_11838 s) (ec53842_1252_1_11914 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8701 ec53842_1252_1_8933) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21400 c k s p B (ec53842_1252_1_11838 s) (ec53842_1252_1_11914 s) ec53842_1252_1_8701 ec53842_1252_1_8933 (ec53842_1252_1_22602 c k s p B)

private theorem ec53842_1252_1_22635 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_3748 (ec53842_1252_1_20702 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_3748 (ec53842_1252_1_11886 s) (ec53842_1252_1_20702 k s p) (ec53842_1252_1_22603 c k s p B)

private theorem ec53842_1252_1_22636 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) ec53842_1252_1_11445 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add ec53842_1252_1_11356 ec53842_1252_1_11445) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21232 c k s p B ec53842_1252_1_11356 ec53842_1252_1_11445 Bool.false Bool.true (ec53842_1252_1_22624 c k s p B)

private theorem ec53842_1252_1_22663 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12219 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_3437) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_3437 (ec53842_1252_1_12219 s) (ec53842_1252_1_20679 k s p) (ec53842_1252_1_22635 c k s p B)

private theorem ec53842_1252_1_22664 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_3437 (ec53842_1252_1_20679 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_3437 (ec53842_1252_1_12219 s) (ec53842_1252_1_20679 k s p) (ec53842_1252_1_22635 c k s p B)

private theorem ec53842_1252_1_22692 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_12080 s) ec53842_1252_1_8492 → @Eq Real (ec53842_1252_1_12080 s) (ec53842_1252_1_12219 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8577 ec53842_1252_1_8492) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21415 c k s p B (ec53842_1252_1_12219 s) (ec53842_1252_1_12080 s) ec53842_1252_1_8577 ec53842_1252_1_8492 (ec53842_1252_1_22663 c k s p B)

private theorem ec53842_1252_1_22696 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_3194 (ec53842_1252_1_20660 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_3194 (ec53842_1252_1_12320 s) (ec53842_1252_1_20660 k s p) (ec53842_1252_1_22664 c k s p B)

private theorem ec53842_1252_1_22720 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_12080 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_2984) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_2984 (ec53842_1252_1_12080 s) (ec53842_1252_1_20625 k s p) (ec53842_1252_1_22696 c k s p B)

private theorem ec53842_1252_1_22721 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_2984 (ec53842_1252_1_20625 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_2984 (ec53842_1252_1_12080 s) (ec53842_1252_1_20625 k s p) (ec53842_1252_1_22696 c k s p B)

private theorem ec53842_1252_1_22741 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_2820 (ec53842_1252_1_20600 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_2820 (ec53842_1252_1_11878 s) (ec53842_1252_1_20600 k s p) (ec53842_1252_1_22721 c k s p B)

private theorem ec53842_1252_1_22743 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_11878 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_2820) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_2820 (ec53842_1252_1_11878 s) (ec53842_1252_1_20600 k s p) (ec53842_1252_1_22721 c k s p B)

private theorem ec53842_1252_1_22760 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25000) (ec53842_1252_1_11878 s))) (Nat.mul (nat_lit 25000) ec53842_1252_1_8418) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21403 c k s p B (ec53842_1252_1_11878 s) ec53842_1252_1_8418 (nat_lit 25000) (ec53842_1252_1_22743 c k s p B)

private theorem ec53842_1252_1_22763 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_2581 (ec53842_1252_1_20577 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_2581 (ec53842_1252_1_12169 k) (ec53842_1252_1_20577 k s p) (ec53842_1252_1_22741 c k s p B)

private theorem ec53842_1252_1_22765 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12211 k) (ec53842_1252_1_11841 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add ec53842_1252_1_6797 ec53842_1252_1_8875) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21236 c k s p B (ec53842_1252_1_12211 k) (ec53842_1252_1_11841 k) ec53842_1252_1_6797 ec53842_1252_1_8875 (ec53842_1252_1_21230 c k s p B (ec53842_1252_1_11895 k) ec53842_1252_1_6675 (nat_lit 65536) (ec53842_1252_1_21913 c k s p B)) (ec53842_1252_1_22274 c k s p B)

private theorem ec53842_1252_1_22766 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add ec53842_1252_1_6797 ec53842_1252_1_8875) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22765 c k s p B (ec53842_1252_1_12336 k)

private theorem ec53842_1252_1_22772 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_1252_1_10069) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21235 c k s p B ec53842_1252_1_10069 Bool.true (nat_lit 1638399) (ec53842_1252_1_22766 c k s p B)

private theorem ec53842_1252_1_22778 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_12215 s) ec53842_1252_1_9050 → @Eq Real (ec53842_1252_1_12215 s) (ec53842_1252_1_12124 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8508 ec53842_1252_1_9050) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21415 c k s p B (ec53842_1252_1_12124 s) (ec53842_1252_1_12215 s) ec53842_1252_1_8508 ec53842_1252_1_9050 (ec53842_1252_1_22760 c k s p B)

private theorem ec53842_1252_1_22782 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_11895 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_2413) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_2413 (ec53842_1252_1_11895 k) (ec53842_1252_1_20530 k s p) (ec53842_1252_1_22763 c k s p B)

private theorem ec53842_1252_1_22783 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_2413 (ec53842_1252_1_20530 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_2413 (ec53842_1252_1_11895 k) (ec53842_1252_1_20530 k s p) (ec53842_1252_1_22763 c k s p B)

private theorem ec53842_1252_1_22803 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_11895 k))) (Nat.mul (nat_lit 65536) ec53842_1252_1_8256) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21403 c k s p B (ec53842_1252_1_11895 k) ec53842_1252_1_8256 (nat_lit 65536) (ec53842_1252_1_22782 c k s p B)

private theorem ec53842_1252_1_22807 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12021 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_2336) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_2336 (ec53842_1252_1_12021 s) (ec53842_1252_1_20489 k s p) (ec53842_1252_1_22783 c k s p B)

private theorem ec53842_1252_1_22809 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_2336 (ec53842_1252_1_20489 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_2336 (ec53842_1252_1_12021 s) (ec53842_1252_1_20489 k s p) (ec53842_1252_1_22783 c k s p B)

private theorem ec53842_1252_1_22818 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_11841 k) ec53842_1252_1_9902 → @LT.lt Real Real.instLT (ec53842_1252_1_12211 k) (ec53842_1252_1_11841 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8373 ec53842_1252_1_9902) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21410 c k s p B (ec53842_1252_1_12211 k) (ec53842_1252_1_11841 k) ec53842_1252_1_8373 ec53842_1252_1_9902 (ec53842_1252_1_22803 c k s p B)

private theorem ec53842_1252_1_22821 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_19734 s B) ec53842_1252_1_8810 → @LE.le Real Real.instLE (ec53842_1252_1_12021 s) (ec53842_1252_1_19734 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8225 ec53842_1252_1_8810) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21402 c k s p B (ec53842_1252_1_12021 s) (ec53842_1252_1_19734 s B) ec53842_1252_1_8225 ec53842_1252_1_8810 (ec53842_1252_1_22807 c k s p B)

private theorem ec53842_1252_1_22824 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_19923 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_1985) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_1985 (ec53842_1252_1_19923 s p) (ec53842_1252_1_20340 k s p) (ec53842_1252_1_22809 c k s p B)

private theorem ec53842_1252_1_22825 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_1985 (ec53842_1252_1_20340 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_1985 (ec53842_1252_1_19923 s p) (ec53842_1252_1_20340 k s p) (ec53842_1252_1_22809 c k s p B)

private theorem ec53842_1252_1_22837 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_1722 (ec53842_1252_1_20206 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_1722 (ec53842_1252_1_11872 s) (ec53842_1252_1_20206 k s p) (ec53842_1252_1_22825 c k s p B)

private theorem ec53842_1252_1_22839 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_19973 s p) ec53842_1252_1_8002 → @Eq Real (ec53842_1252_1_19973 s p) (ec53842_1252_1_19923 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8153 ec53842_1252_1_8002) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21415 c k s p B (ec53842_1252_1_19923 s p) (ec53842_1252_1_19973 s p) ec53842_1252_1_8153 ec53842_1252_1_8002 (ec53842_1252_1_22824 c k s p B)

private theorem ec53842_1252_1_22857 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_1045 (ec53842_1252_1_19731 k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_1045 (ec53842_1252_1_19973 s p) (ec53842_1252_1_19731 k s) (ec53842_1252_1_22837 c k s p B)

private theorem ec53842_1252_1_22859 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_19973 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_1045) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_1045 (ec53842_1252_1_19973 s p) (ec53842_1252_1_19731 k s) (ec53842_1252_1_22837 c k s p B)

private theorem ec53842_1252_1_22870 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_11907 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_638) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_638 (ec53842_1252_1_11907 s) (ec53842_1252_1_12111 k) (ec53842_1252_1_22857 c k s p B)

private theorem ec53842_1252_1_22872 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_638 (ec53842_1252_1_12111 k) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_638 (ec53842_1252_1_11907 s) (ec53842_1252_1_12111 k) (ec53842_1252_1_22857 c k s p B)

private theorem ec53842_1252_1_22878 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_506 ec53842_1252_1_4428 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_506 (ec53842_1252_1_239 k) ec53842_1252_1_4428 (ec53842_1252_1_22872 c k s p B)

private theorem ec53842_1252_1_22879 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_239 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_506) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_506 (ec53842_1252_1_239 k) ec53842_1252_1_4428 (ec53842_1252_1_22872 c k s p B)

private theorem ec53842_1252_1_22886 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10879 ec53842_1252_1_10939) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22374 c k s p B (ec53842_1252_1_21414 c k s p B ec53842_1252_1_10923 Bool.false (nat_lit 233499391999) (ec53842_1252_1_21400 c k s p B (ec53842_1252_1_12166 s) (ec53842_1252_1_12135 s) ec53842_1252_1_9570 ec53842_1252_1_9595 (ec53842_1252_1_21392 c k s p B ec53842_1252_1_7045 (ec53842_1252_1_12166 s) (ec53842_1252_1_21376 c k s p B) (ec53842_1252_1_21741 c k s p B)) (ec53842_1252_1_21394 c k s p B ec53842_1252_1_7173 (ec53842_1252_1_12135 s) (ec53842_1252_1_21378 c k s p B) (ec53842_1252_1_21685 c k s p B)) (ec53842_1252_1_12061 s)))

private theorem ec53842_1252_1_22890 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_115) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_115 ec53842_1252_1_2813 ec53842_1252_1_1517 (ec53842_1252_1_22878 c k s p B)

private theorem ec53842_1252_1_22891 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_115 ec53842_1252_1_1517 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_115 ec53842_1252_1_2813 ec53842_1252_1_1517 (ec53842_1252_1_22878 c k s p B)

private theorem ec53842_1252_1_22893 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_965 ec53842_1252_1_7789 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_239 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7838 ec53842_1252_1_7789) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21412 c k s p B (ec53842_1252_1_239 k) ec53842_1252_1_965 ec53842_1252_1_7838 ec53842_1252_1_7789 (ec53842_1252_1_22879 c k s p B)

private theorem ec53842_1252_1_22901 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_11504 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_11390 ec53842_1252_1_11504) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_11390 ec53842_1252_1_11504 Bool.false Bool.false (ec53842_1252_1_22886 c k s p B)

private theorem ec53842_1252_1_22908 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 (nat_lit 1)) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1773580496000225252146077836982722630556514133200)) (ec53842_1252_1_22891 c k s p B)

private theorem ec53842_1252_1_22909 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_1252_1_2813) (Nat.mul (nat_lit 1) ec53842_1252_1_7743) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21409 c k s p B ec53842_1252_1_2813 ec53842_1252_1_7743 (nat_lit 1) (ec53842_1252_1_22890 c k s p B)

private theorem ec53842_1252_1_22987 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_7678) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21423 c k s p B (nat_lit 1048576) (ec53842_1252_1_22908 c k s p B)

private theorem ec53842_1252_1_22998 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add (nat_lit 0) ec53842_1252_1_7678) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21410 c k s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_7678 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_21390 c k s p B)) (ec53842_1252_1_22908 c k s p B)

private theorem ec53842_1252_1_22999 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add (nat_lit 0) ec53842_1252_1_7678) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22998 c k s p B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_23002 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (ec53842_1252_1_20182 c s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9232 ec53842_1252_1_9078) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21402 c k s p B (ec53842_1252_1_20099 s p) (ec53842_1252_1_20182 c s p) ec53842_1252_1_9232 ec53842_1252_1_9078 (ec53842_1252_1_21392 c k s p B ec53842_1252_1_5811 (ec53842_1252_1_20099 s p) (ec53842_1252_1_21345 c k s p B) (ec53842_1252_1_22020 c k s p B)) (ec53842_1252_1_22201 c k s p B)

private theorem ec53842_1252_1_23011 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 443395124000056312627892760988736669977059491839)) ec53842_1252_1_7741) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_7741 Bool.true (nat_lit 443395124000056312627892760988736669977059491839) (ec53842_1252_1_22999 c k s p B)

private theorem ec53842_1252_1_23024 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_11835 s) (ec53842_1252_1_11907 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9627 ec53842_1252_1_7902) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21400 c k s p B (ec53842_1252_1_11835 s) (ec53842_1252_1_11907 s) ec53842_1252_1_9627 ec53842_1252_1_7902 (ec53842_1252_1_21392 c k s p B ec53842_1252_1_7298 (ec53842_1252_1_11835 s) (ec53842_1252_1_21380 c k s p B) (ec53842_1252_1_21605 c k s p B)) (ec53842_1252_1_22870 c k s p B)

private theorem ec53842_1252_1_23025 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9627 ec53842_1252_1_7902) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23024 c k s p B (ec53842_1252_1_11776 s)

private theorem ec53842_1252_1_23036 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 163449574399)) ec53842_1252_1_10604) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10604 Bool.false (nat_lit 163449574399) (ec53842_1252_1_23025 c k s p B)

private theorem ec53842_1252_1_23043 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_20312 c s p) (ec53842_1252_1_20233 c s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9220 ec53842_1252_1_9130) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22084 c k s p B (ec53842_1252_1_22249 c k s p B)

private theorem ec53842_1252_1_23064 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20271 c s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8961 ec53842_1252_1_9190) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22400 c k s p B (ec53842_1252_1_21394 c k s p B ec53842_1252_1_5688 (ec53842_1252_1_20271 c s p) (ec53842_1252_1_21313 c k s p B) (ec53842_1252_1_22025 c k s p B))

private theorem ec53842_1252_1_23066 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8961 ec53842_1252_1_9190) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23064 c k s p B (ec53842_1252_1_20274 c s p).1

private theorem ec53842_1252_1_23073 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 240844799)) ec53842_1252_1_10673) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10673 Bool.false (nat_lit 240844799) (ec53842_1252_1_23066 c k s p B)

private theorem ec53842_1252_1_23086 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_11372 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10693 ec53842_1252_1_11372) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_10693 ec53842_1252_1_11372 Bool.false Bool.false (ec53842_1252_1_23073 c k s p B)

private theorem ec53842_1252_1_23135 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20054 s B)) (Nat.add ec53842_1252_1_8967 ec53842_1252_1_8997) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22399 c k s p B (ec53842_1252_1_22324 c k s p B)

private theorem ec53842_1252_1_23143 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_20233 c s p) (ec53842_1252_1_19734 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_9122 ec53842_1252_1_8810) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22292 c k s p B (ec53842_1252_1_22522 c k s p B)

private theorem ec53842_1252_1_23163 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10840 ec53842_1252_1_10867) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22621 c k s p B (ec53842_1252_1_22383 c k s p B)

private theorem ec53842_1252_1_23169 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19956 s B) ec53842_1252_1_2947) (Nat.add ec53842_1252_1_9346 ec53842_1252_1_7831) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21412 c k s p B (ec53842_1252_1_19956 s B) ec53842_1252_1_2947 ec53842_1252_1_9346 ec53842_1252_1_7831 (ec53842_1252_1_21394 c k s p B ec53842_1252_1_6185 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21352 c k s p B) (ec53842_1252_1_21993 c k s p B)) (ec53842_1252_1_22909 c k s p B)

private theorem ec53842_1252_1_23175 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_11838 s) (ec53842_1252_1_11914 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8701 ec53842_1252_1_8933) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22632 c k s p B (ec53842_1252_1_22406 c k s p B)

private theorem ec53842_1252_1_23176 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8701 ec53842_1252_1_8933) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23175 c k s p B (ec53842_1252_1_11736 s)

private theorem ec53842_1252_1_23178 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_19900 s B) (ec53842_1252_1_20409 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8780 ec53842_1252_1_8865) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22599 c k s p B (ec53842_1252_1_22485 c k s p B)

private theorem ec53842_1252_1_23181 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 59775844351999)) ec53842_1252_1_10514) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10514 Bool.false (nat_lit 59775844351999) (ec53842_1252_1_23176 c k s p B)

private theorem ec53842_1252_1_23183 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_19900 s B) (ec53842_1252_1_19734 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8816 ec53842_1252_1_8749) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22558 c k s p B (ec53842_1252_1_22564 c k s p B)

private theorem ec53842_1252_1_23184 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8816 ec53842_1252_1_8749) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23183 c k s p B (ec53842_1252_1_19792 s B)

private theorem ec53842_1252_1_23189 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 240844799)) ec53842_1252_1_10498) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10498 Bool.false (nat_lit 240844799) (ec53842_1252_1_23184 c k s p B)

private theorem ec53842_1252_1_23191 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12215 s) (ec53842_1252_1_12124 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8508 ec53842_1252_1_9050) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22778 c k s p B (ec53842_1252_1_22270 c k s p B)

private theorem ec53842_1252_1_23192 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8508 ec53842_1252_1_9050) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23191 c k s p B (ec53842_1252_1_12569 s)

private theorem ec53842_1252_1_23194 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10938 ec53842_1252_1_10634) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_10938 ec53842_1252_1_10634 Bool.false Bool.false (ec53842_1252_1_21414 c k s p B ec53842_1252_1_10925 Bool.false (nat_lit 240844799) (ec53842_1252_1_21415 c k s p B (ec53842_1252_1_11868 s) (ec53842_1252_1_12288 s) ec53842_1252_1_9708 ec53842_1252_1_9472 (ec53842_1252_1_21532 c k s p B) (ec53842_1252_1_21394 c k s p B ec53842_1252_1_6736 (ec53842_1252_1_12288 s) (ec53842_1252_1_21367 c k s p B) (ec53842_1252_1_21887 c k s p B)) (ec53842_1252_1_12054 s))) (ec53842_1252_1_23036 c k s p B)

private theorem ec53842_1252_1_23196 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_10520 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10521 ec53842_1252_1_10520) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_10521 ec53842_1252_1_10520 Bool.false Bool.false (ec53842_1252_1_23189 c k s p B)

private theorem ec53842_1252_1_23199 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 15784004812799)) ec53842_1252_1_10506) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10506 Bool.false (nat_lit 15784004812799) (ec53842_1252_1_23192 c k s p B)

private theorem ec53842_1252_1_23241 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LE.le Real Real.instLE (ec53842_1252_1_12021 s) (ec53842_1252_1_19734 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8225 ec53842_1252_1_8810) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22821 c k s p B (ec53842_1252_1_22522 c k s p B)

private theorem ec53842_1252_1_23242 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8225 ec53842_1252_1_8810) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23241 c k s p B (ec53842_1252_1_20293 s B hB)

private theorem ec53842_1252_1_23244 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12080 s) (ec53842_1252_1_12219 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8577 ec53842_1252_1_8492) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22692 c k s p B (ec53842_1252_1_22720 c k s p B)

private theorem ec53842_1252_1_23245 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8577 ec53842_1252_1_8492) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23244 c k s p B (ec53842_1252_1_12067 s)

private theorem ec53842_1252_1_23248 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 940799)) ec53842_1252_1_10347) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10347 Bool.false (nat_lit 940799) (ec53842_1252_1_23242 c k s p B hB)

private theorem ec53842_1252_1_23250 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 638474899)) ec53842_1252_1_10350) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10350 Bool.false (nat_lit 638474899) (ec53842_1252_1_23245 c k s p B)

private theorem ec53842_1252_1_23254 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_11057 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10373 ec53842_1252_1_11057) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_10373 ec53842_1252_1_11057 Bool.false Bool.false (ec53842_1252_1_23248 c k s p B hB)

private theorem ec53842_1252_1_23255 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_10535 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10377 ec53842_1252_1_10535) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_10377 ec53842_1252_1_10535 Bool.false Bool.false (ec53842_1252_1_23250 c k s p B)

private theorem ec53842_1252_1_23299 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_19973 s p) (ec53842_1252_1_19923 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8153 ec53842_1252_1_8002) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22839 c k s p B (ec53842_1252_1_22859 c k s p B)

private theorem ec53842_1252_1_23300 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8153 ec53842_1252_1_8002) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23299 c k s p B (ec53842_1252_1_20014 s p)

private theorem ec53842_1252_1_23302 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 638474899)) ec53842_1252_1_10067) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10067 Bool.false (nat_lit 638474899) (ec53842_1252_1_23300 c k s p B)

private theorem ec53842_1252_1_23303 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10919 ec53842_1252_1_11360) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_10919 ec53842_1252_1_11360 Bool.false Bool.false (ec53842_1252_1_21414 c k s p B ec53842_1252_1_10915 Bool.false (nat_lit 240844799) (ec53842_1252_1_21400 c k s p B (ec53842_1252_1_12272 s) (ec53842_1252_1_11923 s) ec53842_1252_1_9432 ec53842_1252_1_9688 (ec53842_1252_1_21392 c k s p B ec53842_1252_1_6630 (ec53842_1252_1_12272 s) (ec53842_1252_1_21365 c k s p B) (ec53842_1252_1_21928 c k s p B)) (ec53842_1252_1_21394 c k s p B ec53842_1252_1_7345 (ec53842_1252_1_11923 s) (ec53842_1252_1_21382 c k s p B) (ec53842_1252_1_21529 c k s p B)) (ec53842_1252_1_12053 s))) (ec53842_1252_1_23194 c k s p B)

private theorem ec53842_1252_1_23309 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_11226 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10105 ec53842_1252_1_11226) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_10105 ec53842_1252_1_11226 Bool.false Bool.false (ec53842_1252_1_23302 c k s p B)

private theorem ec53842_1252_1_23334 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20451 c s p B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8889 ec53842_1252_1_10586) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22518 c k s p B (ec53842_1252_1_23135 c k s p B)

private theorem ec53842_1252_1_23337 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_239 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7838 ec53842_1252_1_7789) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22893 c k s p B (ec53842_1252_1_22987 c k s p B)

private theorem ec53842_1252_1_23338 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LE.le Real Real.instLE (ec53842_1252_1_20054 s B) (ec53842_1252_1_20070 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8999 ec53842_1252_1_10487) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22362 c k s p B (ec53842_1252_1_23169 c k s p B)

private theorem ec53842_1252_1_23390 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10693 ec53842_1252_1_11372) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23086 c k s p B (ec53842_1252_1_23163 c k s p B)

private theorem ec53842_1252_1_23409 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_11390 ec53842_1252_1_11504) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22901 c k s p B (ec53842_1252_1_23303 c k s p B)

private theorem ec53842_1252_1_23410 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_11610 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_11616 ec53842_1252_1_11610) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_11616 ec53842_1252_1_11610 Bool.false Bool.true (ec53842_1252_1_23409 c k s p B)

private theorem ec53842_1252_1_23411 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12211 k) (ec53842_1252_1_11841 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8373 ec53842_1252_1_9902) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22818 c k s p B (ec53842_1252_1_23337 c k s p B)

private theorem ec53842_1252_1_23412 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8373 ec53842_1252_1_9902) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23411 c k s p B (ec53842_1252_1_12336 k)

private theorem ec53842_1252_1_23414 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 5596427241108275199)) ec53842_1252_1_10773) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10773 Bool.true (nat_lit 5596427241108275199) (ec53842_1252_1_23412 c k s p B)

private theorem ec53842_1252_1_23418 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10521 ec53842_1252_1_10520) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23196 c k s p B (ec53842_1252_1_23199 c k s p B)

private theorem ec53842_1252_1_23419 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_11494 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_11245 ec53842_1252_1_11494) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_11245 ec53842_1252_1_11494 Bool.false Bool.false (ec53842_1252_1_23418 c k s p B)

private theorem ec53842_1252_1_23427 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10377 ec53842_1252_1_10535) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23255 c k s p B (ec53842_1252_1_23181 c k s p B)

private theorem ec53842_1252_1_23513 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10105 ec53842_1252_1_11226) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23309 c k s p B (ec53842_1252_1_23427 c k s p B)

private theorem ec53842_1252_1_23514 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_11487 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_11406 ec53842_1252_1_11487) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_11406 ec53842_1252_1_11487 Bool.false Bool.true (ec53842_1252_1_23513 c k s p B)

private theorem ec53842_1252_1_23522 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_11245 ec53842_1252_1_11494) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23419 c k s p B (ec53842_1252_1_23390 c k s p B)

private theorem ec53842_1252_1_23905 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20306 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20322 s B

private theorem ec53842_1252_1_23906 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_743 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20449 s B

private theorem ec53842_1252_1_23907 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20361 s B

private theorem ec53842_1252_1_23908 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20473 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20482 s B

private theorem ec53842_1252_1_23909 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) ec53842_1252_1_551 (ec53842_1252_1_19944 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20626 s B

private theorem ec53842_1252_1_23910 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_483 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20228 s B

private theorem ec53842_1252_1_23911 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) ec53842_1252_1_372 (ec53842_1252_1_20156 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20796 s B

private theorem ec53842_1252_1_23912 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_647 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20347 s B

private theorem ec53842_1252_1_23914 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B)) (ec53842_1252_1_19968 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 ec53842_1252_1_69) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20865 s B

private theorem ec53842_1252_1_23917 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) ec53842_1252_1_783 (ec53842_1252_1_20062 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20651 s B

private theorem ec53842_1252_1_23918 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018462732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1099 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20341 s B

private theorem ec53842_1252_1_23919 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) ec53842_1252_1_323 ec53842_1252_1_1368 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20906 s B

private theorem ec53842_1252_1_23920 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) ec53842_1252_1_383 (ec53842_1252_1_12713 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20794 s B

private theorem ec53842_1252_1_23921 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20464 s B

private theorem ec53842_1252_1_23925 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391717560324) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_763 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20463 s B

private theorem ec53842_1252_1_23927 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20330 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20330 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20330 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20356 s B

private theorem ec53842_1252_1_23928 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) ec53842_1252_1_576 ec53842_1252_1_1090 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_1090) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20371 s B

private theorem ec53842_1252_1_23929 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20003 s B

private theorem ec53842_1252_1_23930 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20335 s B

private theorem ec53842_1252_1_23931 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20490 s B

private theorem ec53842_1252_1_23932 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20164 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_20164 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20199 s p

private theorem ec53842_1252_1_23934 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_743 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_21127 s B

private theorem ec53842_1252_1_23938 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20099 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20154 s p

private theorem ec53842_1252_1_23939 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391717560324) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_763 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20461 s B

private theorem ec53842_1252_1_23943 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_812 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20882 s B

private theorem ec53842_1252_1_23944 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_763 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_21178 s B

private theorem ec53842_1252_1_23945 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_743 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20450 s B

private theorem ec53842_1252_1_23947 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20440 s B

private theorem ec53842_1252_1_23949 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) ec53842_1252_1_69 ec53842_1252_1_1555 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20864 s B

private theorem ec53842_1252_1_23951 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_1252_1_20099 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20099 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20124 s p

private theorem ec53842_1252_1_23954 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20222 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20222 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20222 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20255 s B

private theorem ec53842_1252_1_23956 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20342 s B

private theorem ec53842_1252_1_23957 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20352 s B

private theorem ec53842_1252_1_23958 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817973080068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_812 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20318 s B

private theorem ec53842_1252_1_23959 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) ec53842_1252_1_487 (ec53842_1252_1_20146 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20762 s B

private theorem ec53842_1252_1_23961 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_483 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20678 s B

private theorem ec53842_1252_1_23962 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817973080068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_812 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20299 s B

private theorem ec53842_1252_1_23964 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20309 s B

private theorem ec53842_1252_1_23965 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018462732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1099 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20325 s B

private theorem ec53842_1252_1_23966 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20245 s B

private theorem ec53842_1252_1_23967 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20442 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20442 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20442 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20457 s B

private theorem ec53842_1252_1_23968 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) ec53842_1252_1_576 ec53842_1252_1_1148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_1148) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20511 s B

private theorem ec53842_1252_1_23972 :
    ∀ (c s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20099 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20099 s p)))))))))))))) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20168 c s p

private theorem ec53842_1252_1_23976 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) ec53842_1252_1_352 (ec53842_1252_1_20479 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21377 c s p B

private theorem ec53842_1252_1_23979 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20694 c s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20694 c s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20694 c s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20708 c s p B

private theorem ec53842_1252_1_23980 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817968623628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1081 d) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20701 c s p B

private theorem ec53842_1252_1_23982 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817968623628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1081 d) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20698 c s p B

private theorem ec53842_1252_1_23983 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) ec53842_1252_1_233 ec53842_1252_1_1373 :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21435 c s p B

private theorem ec53842_1252_1_23984 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20699 c s p B

private theorem ec53842_1252_1_23985 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) ec53842_1252_1_703 (ec53842_1252_1_20617 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21299 c s p B

private theorem ec53842_1252_1_23986 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21235 c k s p B

private theorem ec53842_1252_1_23987 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B

private theorem ec53842_1252_1_23988 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21236 c k s p B

private theorem ec53842_1252_1_23989 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21199 c k s p B

private theorem ec53842_1252_1_23990 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21233 c k s p B

private theorem ec53842_1252_1_23991 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B)) → @LT.lt Real Real.instLT (ec53842_1252_1_19787 s B) (ec53842_1252_1_20387 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (h : Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B))) ↦ ec53842_1252_1_20466 c s p B h

private theorem ec53842_1252_1_23992 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5827 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21227 c k s p B

private theorem ec53842_1252_1_23993 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21232 c k s p B

private theorem ec53842_1252_1_23994 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21191 c k s p B

private theorem ec53842_1252_1_23995 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B

private theorem ec53842_1252_1_23996 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5827 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21225 c k s p B

private theorem ec53842_1252_1_23997 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_20387 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (h : Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B))) ↦ ec53842_1252_1_20578 c s p B (ec53842_1252_1_23991 c s p B h)

private theorem ec53842_1252_1_23999 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19787 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20387 c s p B)) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (h : Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B))) ↦ ec53842_1252_1_20491 c s p B (ec53842_1252_1_23991 c s p B h) (ec53842_1252_1_19791 s B)

private theorem ec53842_1252_1_24000 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20197 c s p) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20197 c s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B))) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (h : Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B))) ↦ ec53842_1252_1_20496 c s p B (ec53842_1252_1_23997 c s p B h)

private theorem ec53842_1252_1_24001 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19953 s B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (h : Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B))) ↦ ec53842_1252_1_20050 s B (ec53842_1252_1_20761 c s p B (ec53842_1252_1_23997 c s p B h))

private theorem ec53842_1252_1_24004 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) ec53842_1252_1_576 ec53842_1252_1_1090 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_1090) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23928 s B

private theorem ec53842_1252_1_24005 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23964 s B

private theorem ec53842_1252_1_24007 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23930 s B

private theorem ec53842_1252_1_24009 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) ec53842_1252_1_487 (ec53842_1252_1_20146 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23959 s B

private theorem ec53842_1252_1_24010 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_483 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23910 s B

private theorem ec53842_1252_1_24013 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20473 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23908 s B

private theorem ec53842_1252_1_24014 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) ec53842_1252_1_372 (ec53842_1252_1_20156 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23911 s B

private theorem ec53842_1252_1_24015 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23956 s B

private theorem ec53842_1252_1_24016 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23947 s B

private theorem ec53842_1252_1_24019 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23957 s B

private theorem ec53842_1252_1_24020 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) ec53842_1252_1_383 (ec53842_1252_1_12713 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23920 s B

private theorem ec53842_1252_1_24022 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20222 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20222 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20222 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23954 s B

private theorem ec53842_1252_1_24023 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_743 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23906 s B

private theorem ec53842_1252_1_24025 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20442 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20442 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20442 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23967 s B

private theorem ec53842_1252_1_24026 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_647 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23912 s B

private theorem ec53842_1252_1_24027 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) ec53842_1252_1_783 (ec53842_1252_1_20062 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23917 s B

private theorem ec53842_1252_1_24028 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018462732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1099 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23965 s B

private theorem ec53842_1252_1_24029 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) ec53842_1252_1_576 ec53842_1252_1_1148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_1148) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23968 s B

private theorem ec53842_1252_1_24031 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_812 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23943 s B

private theorem ec53842_1252_1_24033 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23929 s B

private theorem ec53842_1252_1_24036 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_743 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23945 s B

private theorem ec53842_1252_1_24037 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391717560324) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_763 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23925 s B

private theorem ec53842_1252_1_24039 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_483 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23961 s B

private theorem ec53842_1252_1_24040 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20473 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23931 s B

private theorem ec53842_1252_1_24041 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) ec53842_1252_1_323 ec53842_1252_1_1368 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23919 s B

private theorem ec53842_1252_1_24042 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20330 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20330 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20330 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23927 s B

private theorem ec53842_1252_1_24043 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) ec53842_1252_1_551 (ec53842_1252_1_19944 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23909 s B

private theorem ec53842_1252_1_24044 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817973080068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_812 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23962 s B

private theorem ec53842_1252_1_24045 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_763 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23944 s B

private theorem ec53842_1252_1_24047 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_743 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23934 s B

private theorem ec53842_1252_1_24049 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23921 s B

private theorem ec53842_1252_1_24050 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391717560324) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_763 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23939 s B

private theorem ec53842_1252_1_24052 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) ec53842_1252_1_69 ec53842_1252_1_1555 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23949 s B

private theorem ec53842_1252_1_24054 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018462732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1099 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23918 s B

private theorem ec53842_1252_1_24055 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20306 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20306 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23905 s B

private theorem ec53842_1252_1_24056 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B)) (ec53842_1252_1_19968 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 ec53842_1252_1_69) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23914 s B

private theorem ec53842_1252_1_24057 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23966 s B

private theorem ec53842_1252_1_24058 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23907 s B

private theorem ec53842_1252_1_24060 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817973080068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_812 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23958 s B

private theorem ec53842_1252_1_24064 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20694 c s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20694 c s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20694 c s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23979 c s p B

private theorem ec53842_1252_1_24065 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) ec53842_1252_1_703 (ec53842_1252_1_20617 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23985 c s p B

private theorem ec53842_1252_1_24066 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23984 c s p B

private theorem ec53842_1252_1_24068 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817968623628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1081 d) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23980 c s p B

private theorem ec53842_1252_1_24069 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) ec53842_1252_1_352 (ec53842_1252_1_20479 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23976 c s p B

private theorem ec53842_1252_1_24070 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) ec53842_1252_1_233 ec53842_1252_1_1373 :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23983 c s p B

private theorem ec53842_1252_1_24071 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817968623628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1081 d) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23982 c s p B

private theorem ec53842_1252_1_24073 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23988 c k s p B

private theorem ec53842_1252_1_24074 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23993 c k s p B

private theorem ec53842_1252_1_24075 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19787 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20387 c s p B)) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (h : Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B))) ↦ ec53842_1252_1_23999 c s p B h

private theorem ec53842_1252_1_24076 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20197 c s p) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20197 c s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B))) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (h : Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B))) ↦ ec53842_1252_1_24000 c s p B h

private theorem ec53842_1252_1_24077 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5827 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23996 c k s p B

private theorem ec53842_1252_1_24078 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21228 c k s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23990 c k s p B

private theorem ec53842_1252_1_24079 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5827 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23992 c k s p B

private theorem ec53842_1252_1_24080 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21228 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23986 c k s p B

private theorem ec53842_1252_1_24081 :
    ∀ (c s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_344 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20197 c s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) :=
  fun (c s : Nat) (p : Nat.Primes) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_344 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_20197 c s p) ec53842_1252_1_576 ((ec53842_1252_1_20274 c s p).2.1 h)

private theorem ec53842_1252_1_24082 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_1252_1_20099 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20099 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23951 s p

private theorem ec53842_1252_1_24083 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20099 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23938 s p

private theorem ec53842_1252_1_24087 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20164 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_20164 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23932 s p

private theorem ec53842_1252_1_24090 :
    ∀ (c s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20099 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20099 s p)))))))))))))) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23972 c s p

private theorem ec53842_1252_1_24093 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23994 c k s p B

private theorem ec53842_1252_1_24094 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23987 c k s p B

private theorem ec53842_1252_1_24095 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23995 c k s p B

private theorem ec53842_1252_1_24096 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23989 c k s p B

private theorem ec53842_1252_1_24098 :
    ∀ (c s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20099 s p) → @LE.le Real Real.instLE (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20099 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) (ec53842_1252_1_20099 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20099 s p)))))))))))))) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_24090 c s p

private theorem ec53842_1252_1_24099 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_24096 c k s p B

private theorem ec53842_1252_1_24100 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_24093 c k s p B

private theorem ec53842_1252_1_24101 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20099 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20099 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_24083 s p

private theorem ec53842_1252_1_24102 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_1252_1_20099 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20099 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_24082 s p

private theorem ec53842_1252_1_24105 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20164 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_20164 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_24087 s p

private theorem ec53842_1252_1_24109 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_24095 c k s p B

private theorem ec53842_1252_1_24110 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_24094 c k s p B

private theorem ec53842_1252_1_24111 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B)) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_s841 (ec53842_1252_1_344 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_344 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B) (Nat.add ec53842_1252_1_11657 ec53842_1252_1_11681) (ec53842_1252_1_24074 c k s p B ec53842_1252_1_11657 ec53842_1252_1_11681 Bool.true Bool.true (ec53842_1252_1_23416_s841 ι ec_h0 C c S k genericMarker d s hs p B hB (ec53842_1252_1_22636 c k s p B (ec53842_1252_1_22208 c k s p B hB (ec53842_1252_1_24074 c k s p B ec53842_1252_1_9659 ec53842_1252_1_10102 Bool.true Bool.true (ec53842_1252_1_24080 c k s p B ec53842_1252_1_9589 Bool.true (nat_lit 6399) (ec53842_1252_1_24073 c k s p B (ec53842_1252_1_24051 s B) (ec53842_1252_1_24072 c s p B) ec53842_1252_1_7295 ec53842_1252_1_7467
    (ec53842_1252_1_24077 c k s p B ec53842_1252_1_2975 (ec53842_1252_1_24051 s B) (ec53842_1252_1_19742 k s) (ec53842_1252_1_21833 c k s p B)) (ec53842_1252_1_24079 c k s p B ec53842_1252_1_3541 (ec53842_1252_1_24072 c s p B) (ec53842_1252_1_20303 k s B) (ec53842_1252_1_21806 c k s p B)) (ec53842_1252_1_24075 c s p B h))) (ec53842_1252_1_22772 c k s p B))))) (ec53842_1252_1_24074 c k s p B ec53842_1252_1_11622 ec53842_1252_1_11589 Bool.true Bool.true (ec53842_1252_1_24074 c k s p B ec53842_1252_1_11392 ec53842_1252_1_11527 Bool.true Bool.true (ec53842_1252_1_22571 c k s p B (ec53842_1252_1_22049_s841 ι ec_h0 C c S k genericMarker d s hs p B (ec53842_1252_1_24080 c k s p B ec53842_1252_1_10597 Bool.false (nat_lit 6399) (ec53842_1252_1_22207 c k s p B (ec53842_1252_1_24076 c s p B h))))) (ec53842_1252_1_23380_s841 ι ec_h0 C c S k genericMarker s p B hB)) (ec53842_1252_1_24074 c k s p B ec53842_1252_1_11347 ec53842_1252_1_11461 Bool.true Bool.true (ec53842_1252_1_24074 c k s p B ec53842_1252_1_10813 ec53842_1252_1_10760 Bool.false Bool.true (ec53842_1252_1_24080 c k s p B ec53842_1252_1_10798 Bool.false (nat_lit 6399) (ec53842_1252_1_24078 c k s p B (ec53842_1252_1_24011 s B) (ec53842_1252_1_20008 s B) ec53842_1252_1_7955 ec53842_1252_1_10097 (ec53842_1252_1_24077 c k s p B ec53842_1252_1_4590 (ec53842_1252_1_24011 s B) (ec53842_1252_1_20891 c k s p B) (ec53842_1252_1_21677 c k s p B)) (ec53842_1252_1_21229 c k s p B (ec53842_1252_1_24018 s B) (ec53842_1252_1_12342 s) ec53842_1252_1_8082 ec53842_1252_1_8152
    (ec53842_1252_1_24079 c k s p B ec53842_1252_1_4760 (ec53842_1252_1_24018 s B) (ec53842_1252_1_20944 c k s p B) (ec53842_1252_1_21636 c k s p B)) (ec53842_1252_1_24079 c k s p B ec53842_1252_1_4935 (ec53842_1252_1_12342 s) (ec53842_1252_1_20978 c k s p B) (ec53842_1252_1_21611 c k s p B))) (ec53842_1252_1_20522 s B hB))) (ec53842_1252_1_22230_s841 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_24080 c k s p B ec53842_1252_1_9313 Bool.false (nat_lit 6399) (ec53842_1252_1_24078 c k s p B (ec53842_1252_1_24061 c s p) ec53842_1252_1_984 ec53842_1252_1_7563 ec53842_1252_1_6047 (ec53842_1252_1_24077 c k s p B ec53842_1252_1_3620 (ec53842_1252_1_24061 c s p) (ec53842_1252_1_20609 c k s p B) (ec53842_1252_1_21785 c k s p B)) (ec53842_1252_1_21952 c k s p B) (ec53842_1252_1_24081 c s p h_1))))) (ec53842_1252_1_24074 c k s p B ec53842_1252_1_11182 ec53842_1252_1_10946 Bool.true Bool.true (ec53842_1252_1_24074 c k s p B ec53842_1252_1_10624 ec53842_1252_1_9863 Bool.true Bool.true (ec53842_1252_1_24080 c k s p B ec53842_1252_1_10592 Bool.true (nat_lit 6399) (ec53842_1252_1_22115 c k s p B (ec53842_1252_1_20031 s B (ec53842_1252_1_24035 s B) (ec53842_1252_1_24001 c s p B h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_20327 s B) ec53842_1252_1_5909 (ec53842_1252_1_24038 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_24035 s B)) ec53842_1252_1_1983 ec53842_1252_1_2035 (ec53842_1252_1_24019 s B ec53842_1252_1_464
    (ec53842_1252_1_24038 s B) (ec53842_1252_1_24017 s B) (ec53842_1252_1_24058 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_24012 s B) (ec53842_1252_1_24035 s B) ec53842_1252_1_1652 (nat_lit 2) (ec53842_1252_1_24026 s B ec53842_1252_1_69 (ec53842_1252_1_24035 s B) ec53842_1252_1_1555 (ec53842_1252_1_20676 s B))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_24012 s B) ec53842_1252_1_4202 ec53842_1252_1_2892 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_24012 s B) (ec53842_1252_1_24038 s B) (ec53842_1252_1_24053 s B) ec53842_1252_1_1893 ec53842_1252_1_2832 (ec53842_1252_1_24026 s B ec53842_1252_1_464 (ec53842_1252_1_24038 s B) (ec53842_1252_1_24017 s B) (ec53842_1252_1_24058 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_24012 s B) (ec53842_1252_1_24035 s B) ec53842_1252_1_576 ec53842_1252_1_1447 ec53842_1252_1_1230 (ec53842_1252_1_24056 s B) (ec53842_1252_1_24019 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_1252_1_24052 s B))) (ec53842_1252_1_24033 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_24012 s B) ec53842_1252_1_576 (ec53842_1252_1_24035 s B) ec53842_1252_1_1231 ec53842_1252_1_1447 (ec53842_1252_1_24026 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 16)) (ec53842_1252_1_24052 s B)) (ec53842_1252_1_24056 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B) (Nat.add ec53842_1252_1_2672 ec53842_1252_1_1821) ec53842_1252_1_576 (ec53842_1252_1_24035 s B) ec53842_1252_1_840 (ec53842_1252_1_613 ec53842_1252_1_193) (ec53842_1252_1_24039 s B) (ec53842_1252_1_24010 s B ec53842_1252_1_193 (ec53842_1252_1_24035 s B) ec53842_1252_1_1526 (ec53842_1252_1_24057 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_24003 s B) ec53842_1252_1_2672 ec53842_1252_1_1821 Bool.true Bool.true (ec53842_1252_1_24022 s B ec53842_1252_1_999 (ec53842_1252_1_24035 s B) ec53842_1252_1_1072 ec53842_1252_1_1128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_24003 s B) ec53842_1252_1_576 ec53842_1252_1_680 (nat_lit 1160598617588855897597928275967) (ec53842_1252_1_24010 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4642394470355423590391713103872)) (ec53842_1252_1_20580 s B))) (ec53842_1252_1_20234 s B ec53842_1252_1_193 (ec53842_1252_1_24035 s B) ec53842_1252_1_1526 (ec53842_1252_1_24057 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B) (Nat.add ec53842_1252_1_3289 ec53842_1252_1_4263) ec53842_1252_1_999
    (ec53842_1252_1_24035 s B) (Nat.mul (nat_lit 1160598617588855897597928275967) ec53842_1252_1_1235) (ec53842_1252_1_929 ec53842_1252_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_24021 s B) ec53842_1252_1_576 ec53842_1252_1_1235 (nat_lit 1160598617588855897597928275967) (ec53842_1252_1_24047 s B)) (ec53842_1252_1_24036 s B ec53842_1252_1_95 (ec53842_1252_1_24035 s B) ec53842_1252_1_1532 (ec53842_1252_1_24009 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_24021 s B) ec53842_1252_1_3289 ec53842_1252_1_4263 Bool.true Bool.true (ec53842_1252_1_24025 s B ec53842_1252_1_959 (ec53842_1252_1_24038 s B) ec53842_1252_1_1453 ec53842_1252_1_1925 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_24021 s B) ec53842_1252_1_576 ec53842_1252_1_1082 (nat_lit 1160598617588855897597928275968) (ec53842_1252_1_24036 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4642394470355423590391713103880)) (ec53842_1252_1_20948 s B))) (ec53842_1252_1_24023 s B ec53842_1252_1_487 (ec53842_1252_1_24038 s B) (ec53842_1252_1_24048 s B) (ec53842_1252_1_24016 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B) (Nat.add ec53842_1252_1_3582 ec53842_1252_1_4592) ec53842_1252_1_959 (ec53842_1252_1_24038 s B) (Nat.mul (nat_lit 1160598617588855897597928275968) ec53842_1252_1_1148)
    (ec53842_1252_1_877 ec53842_1252_1_19) (ec53842_1252_1_24029 s B (nat_lit 1160598617588855897597928275968) (ec53842_1252_1_24045 s B)) (ec53842_1252_1_24050 s B ec53842_1252_1_19 (ec53842_1252_1_24038 s B) ec53842_1252_1_1430 (ec53842_1252_1_24014 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_24024 s B) ec53842_1252_1_3582 ec53842_1252_1_4592 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_24024 s B) ec53842_1252_1_3259 Bool.true (nat_lit 65535) (ec53842_1252_1_24013 s B ec53842_1252_1_921 (ec53842_1252_1_24002 s B) ec53842_1252_1_1545 ec53842_1252_1_1943 (ec53842_1252_1_24040 s B ec53842_1252_1_576 ec53842_1252_1_1136 (nat_lit 17709329492017454492155904) (ec53842_1252_1_24050 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4642394470355423590391717560324)) (ec53842_1252_1_20979 s B))) (ec53842_1252_1_24037 s B ec53842_1252_1_372 (ec53842_1252_1_24002 s B) (ec53842_1252_1_24006 s B) (ec53842_1252_1_24049 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B) (Nat.add ec53842_1252_1_2450 ec53842_1252_1_7061) ec53842_1252_1_921 (ec53842_1252_1_24002 s B) (Nat.mul (nat_lit 17709329492017454492155904) ec53842_1252_1_1669) (ec53842_1252_1_1346 ec53842_1252_1_703) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841
    (ec53842_1252_1_24062 c s p B) ec53842_1252_1_576 ec53842_1252_1_1669 (nat_lit 17709329492017454492155904) (ec53842_1252_1_24068 c s p B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70837317968069817968623628)) (ec53842_1252_1_24070 c s p B))) (ec53842_1252_1_24071 c s p B ec53842_1252_1_703 (ec53842_1252_1_24002 s B) (ec53842_1252_1_24067 c s p B) (ec53842_1252_1_24066 c s p B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_24064 c s p B ec53842_1252_1_2450 ec53842_1252_1_7061 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_24062 c s p B) (ec53842_1252_1_24061 c s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2289 (nat_lit 0) (ec53842_1252_1_24071 c s p B ec53842_1252_1_352 (ec53842_1252_1_24061 c s p) (ec53842_1252_1_24063 c s p B) (ec53842_1252_1_24065 c s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_24062 c s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 (ec53842_1252_1_24061 c s p) ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec53842_1252_1_24061 c s p) ec53842_1252_1_984 (ec53842_1252_1_24081 c s p h_1)) ec53842_1252_1_1829)) (ec53842_1252_1_24064 c s p B ec53842_1252_1_3381 ec53842_1252_1_5247 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_24062 c s p B) ec53842_1252_1_921
    (ec53842_1252_1_24072 c s p B) ec53842_1252_1_1930 ec53842_1252_1_1877 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_24062 c s p B) ec53842_1252_1_576 ec53842_1252_1_1786 (nat_lit 17709329492017454492155904) (ec53842_1252_1_24071 c s p B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70837317968069817968623628)) (ec53842_1252_1_24070 c s p B))) (ec53842_1252_1_24068 c s p B ec53842_1252_1_233 (ec53842_1252_1_24072 c s p B) ec53842_1252_1_1373 (ec53842_1252_1_24069 c s p B)) (ec53842_1252_1_1238 (ec53842_1252_1_24051 s B) (ec53842_1252_1_24072 c s p B) (ec53842_1252_1_1238 (ec53842_1252_1_24032 s B) (ec53842_1252_1_24051 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B) (Nat.add ec53842_1252_1_3588 ec53842_1252_1_4654) ec53842_1252_1_921 (ec53842_1252_1_24032 s B) (Nat.mul (nat_lit 17709329492017454492155904) ec53842_1252_1_1090) (ec53842_1252_1_991 ec53842_1252_1_258) (ec53842_1252_1_24004 s B (nat_lit 17709329492017454492155904) (ec53842_1252_1_24031 s B)) (ec53842_1252_1_24060 s B ec53842_1252_1_258 (ec53842_1252_1_24032 s B) ec53842_1252_1_1712 (ec53842_1252_1_24043 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_24008 s B) ec53842_1252_1_3588 ec53842_1252_1_4654 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841
    (ec53842_1252_1_24008 s B) ec53842_1252_1_3353 Bool.true (nat_lit 65535) (ec53842_1252_1_24055 s B ec53842_1252_1_1002 (ec53842_1252_1_24034 s B) ec53842_1252_1_1405 ec53842_1252_1_2010 (ec53842_1252_1_24015 s B ec53842_1252_1_576 ec53842_1252_1_1251 (nat_lit 270222923157004615680) (ec53842_1252_1_24060 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70837317968069817973080068)) (ec53842_1252_1_20756 s B))) (ec53842_1252_1_24044 s B ec53842_1252_1_551 (ec53842_1252_1_24034 s B) (ec53842_1252_1_24030 s B) (ec53842_1252_1_24005 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B) (Nat.add ec53842_1252_1_3480 ec53842_1252_1_6553) ec53842_1252_1_1002 (ec53842_1252_1_24034 s B) (Nat.mul (nat_lit 270222923157004615680) ec53842_1252_1_1402) (ec53842_1252_1_1328 ec53842_1252_1_383) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_24059 s B) ec53842_1252_1_576 ec53842_1252_1_1402 (nat_lit 270222923157004615680) (ec53842_1252_1_24028 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1080891692628018462732)) (ec53842_1252_1_24041 s B))) (ec53842_1252_1_24054 s B ec53842_1252_1_383 (ec53842_1252_1_24034 s B) (ec53842_1252_1_12713 s) (ec53842_1252_1_24027 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_24042 s B ec53842_1252_1_3480 ec53842_1252_1_6553 Bool.true Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_24059 s B) ec53842_1252_1_1002 (ec53842_1252_1_12320 s) ec53842_1252_1_1944 ec53842_1252_1_2071 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_24059 s B) ec53842_1252_1_576 ec53842_1252_1_1764 (nat_lit 270222923157004615680) (ec53842_1252_1_24054 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1080891692628018462732)) (ec53842_1252_1_24041 s B))) (ec53842_1252_1_24028 s B ec53842_1252_1_323 (ec53842_1252_1_12320 s) ec53842_1252_1_1368 (ec53842_1252_1_24020 s B)) (ec53842_1252_1_18721_s841 ι ec_h0 C c S k genericMarker d s hs)) (ec53842_1252_1_24042 s B ec53842_1252_1_2649 ec53842_1252_1_5208 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_24059 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19754 B) (nat_lit 0) ec53842_1252_1_2447 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_24059 s B)) (ec53842_1252_1_24028 s B ec53842_1252_1_783 (ec53842_1252_1_19754 B) (ec53842_1252_1_24046 s B) (ec53842_1252_1_24007 s B)) (ec53842_1252_1_20037 B hB)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_24059 s B) (ec53842_1252_1_19867 s B) (ec53842_1252_1_24034 s B) ec53842_1252_1_3842 ec53842_1252_1_2192 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_24059 s B) (ec53842_1252_1_12320 s)
    (ec53842_1252_1_19754 B) ec53842_1252_1_1936 ec53842_1252_1_2536 (ec53842_1252_1_24054 s B ec53842_1252_1_323 (ec53842_1252_1_12320 s) ec53842_1252_1_1368 (ec53842_1252_1_24020 s B)) (ec53842_1252_1_24054 s B ec53842_1252_1_783 (ec53842_1252_1_19754 B) (ec53842_1252_1_24046 s B) (ec53842_1252_1_24007 s B))) (ec53842_1252_1_24028 s B ec53842_1252_1_383 (ec53842_1252_1_24034 s B) (ec53842_1252_1_12713 s) (ec53842_1252_1_24027 s B)) (ec53842_1252_1_20315 s B hB))))))) (ec53842_1252_1_24055 s B (ec53842_1252_1_19928 s B) (ec53842_1252_1_19832 s B) ec53842_1252_1_2227 ec53842_1252_1_3098 (ec53842_1252_1_24015 s B (ec53842_1252_1_24034 s B) ec53842_1252_1_1859 (nat_lit 65536) (ec53842_1252_1_24060 s B ec53842_1252_1_551 (ec53842_1252_1_24034 s B) (ec53842_1252_1_24030 s B) (ec53842_1252_1_24005 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_24008 s B) (ec53842_1252_1_24032 s B) ec53842_1252_1_965 ec53842_1252_1_1610 ec53842_1252_1_1644 (ec53842_1252_1_24044 s B ec53842_1252_1_258 (ec53842_1252_1_24032 s B) ec53842_1252_1_1712 (ec53842_1252_1_24043 s B)) (ec53842_1252_1_24004 s B (nat_lit 1048576) (ec53842_1252_1_24031 s B))) (ec53842_1252_1_20367 s B hB)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_24051 s B) (ec53842_1252_1_24032 s B) (ec53842_1252_1_19792 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 (ec53842_1252_1_24051 s B) (ec53842_1252_1_24072 c s p B) (ec53842_1252_1_24075 c s p B h))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_24062 c s p B) (ec53842_1252_1_24072 c s p B) (ec53842_1252_1_20451 c s p B) ec53842_1252_1_2060 ec53842_1252_1_4121 (ec53842_1252_1_24071 c s p B ec53842_1252_1_233 (ec53842_1252_1_24072 c s p B) ec53842_1252_1_1373 (ec53842_1252_1_24069 c s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_24062 c s p B) (ec53842_1252_1_24061 c s p) (ec53842_1252_1_24002 s B) ec53842_1252_1_2140 ec53842_1252_1_2503 (ec53842_1252_1_24068 c s p B ec53842_1252_1_352 (ec53842_1252_1_24061 c s p) (ec53842_1252_1_24063 c s p B) (ec53842_1252_1_24065 c s p B)) (ec53842_1252_1_24068 c s p B ec53842_1252_1_703 (ec53842_1252_1_24002 s B) (ec53842_1252_1_24067 c s p B) (ec53842_1252_1_24066 c s p B))) (ec53842_1252_1_24076 c s p B h))))))) (ec53842_1252_1_24013 s B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_24002 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_24038 s B) ec53842_1252_1_965) ec53842_1252_1_2195 ec53842_1252_1_2999 (ec53842_1252_1_24040 s B (ec53842_1252_1_24002 s B) ec53842_1252_1_1934 (nat_lit 65536) (ec53842_1252_1_24050 s B ec53842_1252_1_372 (ec53842_1252_1_24002 s B) (ec53842_1252_1_24006 s B) (ec53842_1252_1_24049 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_24024 s B) (ec53842_1252_1_24038 s B) ec53842_1252_1_965 ec53842_1252_1_1536 ec53842_1252_1_1742 (ec53842_1252_1_24037 s B ec53842_1252_1_19
    (ec53842_1252_1_24038 s B) ec53842_1252_1_1430 (ec53842_1252_1_24014 s B)) (ec53842_1252_1_24029 s B (nat_lit 1048576) (ec53842_1252_1_24045 s B))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_24038 s B)).2.1 (ec53842_1252_1_20016 s B)))))) (ec53842_1252_1_24025 s B (ec53842_1252_1_24038 s B) (ec53842_1252_1_24053 s B) ec53842_1252_1_2087 ec53842_1252_1_2873 (ec53842_1252_1_24036 s B ec53842_1252_1_487 (ec53842_1252_1_24038 s B) (ec53842_1252_1_24048 s B) (ec53842_1252_1_24016 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_24021 s B) (ec53842_1252_1_24035 s B) ec53842_1252_1_576 ec53842_1252_1_1733 ec53842_1252_1_1235 (ec53842_1252_1_24023 s B ec53842_1252_1_95 (ec53842_1252_1_24035 s B) ec53842_1252_1_1532 (ec53842_1252_1_24009 s B)) (ec53842_1252_1_24047 s B)) (ec53842_1252_1_24033 s B))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_24003 s B) ec53842_1252_1_1232 Bool.true (nat_lit 1160598617588855897597928275965) (ec53842_1252_1_24022 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_840 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_24003 s B)) (ec53842_1252_1_24039 s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))))))))) (ec53842_1252_1_24080 c k s p B ec53842_1252_1_9817 Bool.true (nat_lit 6399) (ec53842_1252_1_24073 c k s p B (ec53842_1252_1_11816 k) (ec53842_1252_1_11868 s) ec53842_1252_1_6427 ec53842_1252_1_8479
    (ec53842_1252_1_21230 c k s p B (ec53842_1252_1_239 k) ec53842_1252_1_6352 (nat_lit 256) (ec53842_1252_1_24077 c k s p B ec53842_1252_1_809 (ec53842_1252_1_239 k) ec53842_1252_1_5614 (ec53842_1252_1_21931 c k s p B))) (ec53842_1252_1_24079 c k s p B ec53842_1252_1_5678 (ec53842_1252_1_11868 s) (ec53842_1252_1_21180 c k s p B) (ec53842_1252_1_21226 c k s p B)) (ec53842_1252_1_18552_s841 ι ec_h0 C c S k genericMarker d s hs)))) (ec53842_1252_1_22716_s841 ι ec_h0 C c S k genericMarker d s hs p B hB))))) (@Eq.refl Bool Bool.true)) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_344 c)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_s841 (ec53842_1252_1_24085 s B) (ec53842_1252_1_24092 c s p) (fun (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_24085 s B) (ec53842_1252_1_24092 c s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) (Nat.add ec53842_1252_1_11594 ec53842_1252_1_11661) (ec53842_1252_1_23451_s841 ι ec_h0 C c S k genericMarker d s hs p B (ec53842_1252_1_23422_s841 ι ec_h0 C c S k genericMarker s p hp B hB (ec53842_1252_1_23084_s841 ι ec_h0 C c S k genericMarker d s hs p B hB (ec53842_1252_1_24099 c k s p B ec53842_1252_1_9799 ec53842_1252_1_11098 Bool.false Bool.false (ec53842_1252_1_24100 c k s p B ec53842_1252_1_9755 Bool.false (nat_lit 5902958103587056517119)
    (ec53842_1252_1_22463 c k s p B ((ec53842_1252_1_24098 c s p).2.2.2.2.2.2.2.2.2.2.1 ((ec53842_1252_1_24098 c s p).1 h_1 (ec53842_1252_1_24097_s841 ι ec_h0 C c S k genericMarker d s hs p))))) (ec53842_1252_1_24099 c k s p B ec53842_1252_1_10109 ec53842_1252_1_9965 Bool.false Bool.false (ec53842_1252_1_24100 c k s p B ec53842_1252_1_10061 Bool.false (nat_lit 5902958103587056517119) (ec53842_1252_1_22111 c k s p B (ec53842_1252_1_616 (ec53842_1252_1_24085 s B) (ec53842_1252_1_24088 c s p) (ec53842_1252_1_20043 s B hB) h))) (ec53842_1252_1_23602_s841 ι ec_h0 C c S k genericMarker d s hs p B)))))) (@Eq.refl Bool Bool.true)) fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_1252_1_24092 c s p) (ec53842_1252_1_24085 s B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_11707 (ec53842_1252_1_24109 c k s p B ec53842_1252_1_11696 ec53842_1252_1_11698 Bool.true Bool.true (ec53842_1252_1_24109 c k s p B ec53842_1252_1_11662 ec53842_1252_1_11682 Bool.true Bool.true (ec53842_1252_1_24109 c k s p B ec53842_1252_1_11521 ec53842_1252_1_11593 Bool.true Bool.false (ec53842_1252_1_24109 c k s p B ec53842_1252_1_11060 ec53842_1252_1_11380 Bool.true Bool.true (ec53842_1252_1_24109 c k s p B ec53842_1252_1_10754 ec53842_1252_1_7878 Bool.true Bool.true (ec53842_1252_1_24110 c k s p B ec53842_1252_1_10736 Bool.true (nat_lit 80281599) (ec53842_1252_1_23043 c k s p B
    (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec53842_1252_1_344 c) (ec53842_1252_1_20251 s p) (ec53842_1252_1_20179 s p) (ec53842_1252_1_20312 c s p) (ec53842_1252_1_24092 c s p) (ec53842_1252_1_366 c (nat_lit 3) (ec53842_1252_1_20198 s p) (ec53842_1252_1_24107 c s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_24107 c s p))) (ec53842_1252_1_366 c (nat_lit 4) (ec53842_1252_1_24103 s p) (ec53842_1252_1_24106 c s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_24106 c s p))) h_1 (ec53842_1252_1_23637_s841 ι ec_h0 C c S k genericMarker d s hs p)))) (ec53842_1252_1_23011 c k s p B)) (ec53842_1252_1_23521_s841 ι ec_h0 C c S k genericMarker d s hs p B)) (ec53842_1252_1_23522 c k s p B)) (ec53842_1252_1_23410 c k s p B (ec53842_1252_1_23514 c k s p B (ec53842_1252_1_22527 c k s p B (ec53842_1252_1_24109 c k s p B ec53842_1252_1_10538 ec53842_1252_1_10787 Bool.true Bool.true (ec53842_1252_1_24110 c k s p B ec53842_1252_1_10515 Bool.true (nat_lit 240844799) (ec53842_1252_1_23178 c k s p B (ec53842_1252_1_23999 c s p B h))) (ec53842_1252_1_23414 c k s p B)))))) (ec53842_1252_1_24109 c k s p B ec53842_1252_1_11690 ec53842_1252_1_11680 Bool.true Bool.true (ec53842_1252_1_24109 c k s p B ec53842_1252_1_11619 ec53842_1252_1_11654 Bool.true Bool.true (ec53842_1252_1_23494_s841 ι ec_h0 C c S k genericMarker d s hs p B (ec53842_1252_1_24109 c k s p B ec53842_1252_1_11097 ec53842_1252_1_11422 Bool.false Bool.true (ec53842_1252_1_24110 c k s p B ec53842_1252_1_11089 Bool.false
    (nat_lit 240844799) (ec53842_1252_1_23334 c k s p B (ec53842_1252_1_24000 c s p B h))) (ec53842_1252_1_23508_s841 ι ec_h0 C c S k genericMarker s p B hB))) (ec53842_1252_1_23540_s841 ι ec_h0 C c S k genericMarker d s hs p B hB)) (ec53842_1252_1_23535_s841 ι ec_h0 C c S k genericMarker d s hs p B (ec53842_1252_1_24109 c k s p B ec53842_1252_1_11474 ec53842_1252_1_11492 Bool.true Bool.true (ec53842_1252_1_24109 c k s p B ec53842_1252_1_10739 ec53842_1252_1_11284 Bool.false Bool.true (ec53842_1252_1_24110 c k s p B ec53842_1252_1_10724 Bool.false (nat_lit 638474899) (ec53842_1252_1_23002 c k s p B (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec53842_1252_1_24103 s p) ec53842_1252_1_576 (ec53842_1252_1_344 c) (ec53842_1252_1_24103 s p) (ec53842_1252_1_24106 c s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_24104 s p) (ec53842_1252_1_24103 s p) (ec53842_1252_1_24104 s p) (ec53842_1252_1_24102 s p ec53842_1252_1_576 (ec53842_1252_1_24104 s p) ec53842_1252_1_576 (ec53842_1252_1_24104 s p) (ec53842_1252_1_24101 s p) ec53842_1252_1_739 (ec53842_1252_1_24105 s p)) (ec53842_1252_1_24101 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_20128 s p (ec53842_1252_1_344 c)) (ec53842_1252_1_24106 c s p) (ec53842_1252_1_24108 c s p) (ec53842_1252_1_24102 s p (ec53842_1252_1_344 c) (ec53842_1252_1_24104 s p) (ec53842_1252_1_2526 c) (ec53842_1252_1_24108 c s p) (ec53842_1252_1_24101 s p) (ec53842_1252_1_484 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR
    (ec53842_1252_1_344 c) (ec53842_1252_1_24104 s p) ec53842_1252_1_576 (ec53842_1252_1_24104 s p) (ec53842_1252_1_24105 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_344 c) (ec53842_1252_1_24103 s p) (ec53842_1252_1_2526 c) (ec53842_1252_1_24104 s p) (ec53842_1252_1_24108 c s p) (ec53842_1252_1_484 c) (ec53842_1252_1_24101 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_344 c) ec53842_1252_1_576 (ec53842_1252_1_24104 s p) (ec53842_1252_1_24104 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_24104 s p))))) (ec53842_1252_1_24097_s841 ι ec_h0 C c S k genericMarker d s hs p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules c).2 h_1)))) (ec53842_1252_1_23028_s841 ι ec_h0 C c S k genericMarker d s hs p B (ec53842_1252_1_24110 c k s p B ec53842_1252_1_10591 Bool.true (nat_lit 239900324) (ec53842_1252_1_23143 c k s p B h_2)))) (ec53842_1252_1_23017_s841 ι ec_h0 C c S k genericMarker d s hs p B (ec53842_1252_1_23254 c k s p B hB (ec53842_1252_1_24110 c k s p B ec53842_1252_1_11048 Bool.false (nat_lit 240844799) (ec53842_1252_1_23338 c k s p B (ec53842_1252_1_593 (ec53842_1252_1_23915 s B) (ec53842_1252_1_19906 s B) (ec53842_1252_1_24001 c s p B h) (ec53842_1252_1_23449_s841 ι ec_h0 C c S k genericMarker d s hs B hB)))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_24112 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ @Classical.byContradiction (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B)) (ec53842_1252_1_24111 ι ec_h0 C c S k genericMarker d s hs p hp B hB)

private theorem ec53842_1252_1_24113_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → ec53842_1252_1_20247 c s p B (ec53842_1252_1_19761 s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ @Eq.mpr (ec53842_1252_1_20247 c s p B (ec53842_1252_1_19761 s B)) (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B)) (@id (@Eq Prop (ec53842_1252_1_20247 c s p B (ec53842_1252_1_19761 s B)) (ec53842_1252_1_20398 c s p B (ec53842_1252_1_19787 s B))) (@ec53842_1252_1_155 (ec53842_1252_1_20247 c s p B) (ec53842_1252_1_20398 c s p B) (ec53842_1252_1_19761 s B) (ec53842_1252_1_19787 s B) (@ec53842_1252_1_339 (ec53842_1252_1_20195 c s p B) (ec53842_1252_1_20387 c s p B) ec53842_1252_1_261 (@ec53842_1252_1_305 (ec53842_1252_1_20071 c s p) (ec53842_1252_1_20237 c s p) (ec53842_1252_1_19768 s B) (ec53842_1252_1_19953 s B) (@ec53842_1252_1_334 (ec53842_1252_1_20026 c s p) (ec53842_1252_1_20197 c s p) ec53842_1252_1_800 (@ec53842_1252_1_25 (ec53842_1252_1_20011 s p) (ec53842_1252_1_20180 s p) (@ec53842_1252_1_337 (ec53842_1252_1_19942 s p) (ec53842_1252_1_20129 s p) ec53842_1252_1_1801 (ec53842_1252_1_20856 s p)) c)) (ec53842_1252_1_20827 s B))) (@ec53842_1252_1_273 (ec53842_1252_1_19752 s B) (ec53842_1252_1_19734 s B) Real.exp (ec53842_1252_1_19746 s B)))) (ec53842_1252_1_24112 ι ec_h0 C c S k genericMarker d s hs p hp B hB)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24113_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24113_s841_oai
