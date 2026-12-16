-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2212_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:08:48.306554+00:00
-- url     : https://prove2.me/submissions/cf514ade-c4fc-4fe7-84bf-e4a9d6211ccd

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
import Definitions.hex_e2.hex_c5.Def_OAIQ841OZ022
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
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_91.hex_28.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841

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

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

end Scale

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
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

theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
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

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

private theorem ec99905_10398_1_35 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_10398_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_35 e ec_h0).1

private theorem ec99905_10398_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_35 e ec_h0).2

private theorem ec99905_10398_1_48 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec99905_10398_1_49 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_44 e ec_h0).2.2

private theorem ec99905_10398_1_60 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec99905_10398_1_48 (nat_lit 0)

private theorem ec99905_10398_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_10398_1_88 e)

private theorem ec99905_10398_1_178 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_10398_1_109 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_184 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_216 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_217 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_10398_1_109 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_224 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s ec99905_10398_1_109 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_10398_1_56 (ec99905_10398_1_61 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec99905_10398_1_56) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_10398_1_56 (ec99905_10398_1_61 e)

private theorem ec99905_10398_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_10398_1_71 (ec99905_10398_1_61 e) (ec99905_10398_1_49 e ec_h0).1

private theorem ec99905_10398_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_367 e ec_h0).2

private theorem ec99905_10398_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_145 e ec99905_10398_1_62 ((by decide +kernel))).2

private theorem ec99905_10398_1_414 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_10398_1_392)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_10398_1_392)) ec99905_10398_1_392) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_10398_1_392

private theorem ec99905_10398_1_418 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_10398_1_392) :=
  ec99905_10398_1_414.1

private theorem ec99905_10398_1_436 :
    @Eq Real ec99905_10398_1_172 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_10398_1_172 ec99905_10398_1_86 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_10398_1_71)

private theorem ec99905_10398_1_449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_10398_1_377 e) ec99905_10398_1_52)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec99905_10398_1_377 e)) (@Nat.cast Real Real.instNatCast ec99905_10398_1_52)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_10398_1_377 e) ec99905_10398_1_52

private theorem ec99905_10398_1_468 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_10398_1_159) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) ec99905_10398_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_10398_1_159 ec99905_10398_1_86 Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_10398_1_52)

private theorem ec99905_10398_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_10398_1_464 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_10398_1_464 e))) (ec99905_10398_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_10398_1_464 e)

private theorem ec99905_10398_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_10398_1_464 e))) (ec99905_10398_1_464 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_472 e).2

private theorem ec99905_10398_1_506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_10398_1_169 (ec99905_10398_1_143 e)) (ec99905_10398_1_143 e) Bool.false (nat_lit 6) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_10398_1_169 (ec99905_10398_1_143 e) Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_10398_1_56)

private theorem ec99905_10398_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_544 e))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_544 e)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_544 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_544 e)

private theorem ec99905_10398_1_568 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 ec99905_10398_1_55 ec99905_10398_1_471 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471

private theorem ec99905_10398_1_580 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471

private theorem ec99905_10398_1_583 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471

private theorem ec99905_10398_1_596 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_10398_1_172 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_436

private theorem ec99905_10398_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) ec99905_10398_1_109 (ec99905_10398_1_651 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_651 e)

private theorem ec99905_10398_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_651 e)

private theorem ec99905_10398_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_651 e)

private theorem ec99905_10398_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_651 e)

private theorem ec99905_10398_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_741 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_741 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_741 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_741 e)

private theorem ec99905_10398_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_88 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_410 (ec99905_10398_1_88 e) ec99905_10398_1_418 (ec99905_10398_1_43 e ec_h0)

private theorem ec99905_10398_1_832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_115 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)

private theorem ec99905_10398_1_833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_115 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)

private theorem ec99905_10398_1_834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)

private theorem ec99905_10398_1_836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) ec99905_10398_1_115 (ec99905_10398_1_766 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)

private theorem ec99905_10398_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_466 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_91 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_10398_1_466 e) (ec99905_10398_1_91 e) (ec99905_10398_1_44 e ec_h0).1 (ec99905_10398_1_472 e).1

private theorem ec99905_10398_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_10398_1_452 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 6) (ec99905_10398_1_143 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_10398_1_452 e) (ec99905_10398_1_143 e) Bool.false (nat_lit 6) (nat_lit 0) (ec99905_10398_1_506 e)

private theorem ec99905_10398_1_846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_835 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_835 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_835 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_835 e)

private theorem ec99905_10398_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_835 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_835 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_835 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_835 e)

private theorem ec99905_10398_1_855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)

private theorem ec99905_10398_1_859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) ec99905_10398_1_129 (ec99905_10398_1_790 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)

private theorem ec99905_10398_1_863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_129 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)

private theorem ec99905_10398_1_867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_129 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e)

private theorem ec99905_10398_1_916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_370 e).1 (ec99905_10398_1_771 e ec_h0)

private theorem ec99905_10398_1_990 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_942 e)

private theorem ec99905_10398_1_992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_942 e)

private theorem ec99905_10398_1_993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) ec99905_10398_1_109 (ec99905_10398_1_942 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_942 e)

private theorem ec99905_10398_1_996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_942 e)

private theorem ec99905_10398_1_998 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 ec99905_10398_1_36 ec99905_10398_1_248 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 ec99905_10398_1_36 ec99905_10398_1_159 ec99905_10398_1_248 ec99905_10398_1_568

private theorem ec99905_10398_1_999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) ec99905_10398_1_109 (ec99905_10398_1_957 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_957 e)

private theorem ec99905_10398_1_1001 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_120 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)

private theorem ec99905_10398_1_1003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_120 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)

private theorem ec99905_10398_1_1004 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_957 e)

private theorem ec99905_10398_1_1005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) ec99905_10398_1_120 (ec99905_10398_1_961 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)

private theorem ec99905_10398_1_1006 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)

private theorem ec99905_10398_1_1008 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_957 e)

private theorem ec99905_10398_1_1009 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_957 e)

private theorem ec99905_10398_1_1010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1000 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1000 e)

private theorem ec99905_10398_1_1011 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1000 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1000 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1000 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1000 e)

private theorem ec99905_10398_1_1148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) ec99905_10398_1_63 ec99905_10398_1_469 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_739 e ec99905_10398_1_63 (ec99905_10398_1_143 e) ec99905_10398_1_469 (ec99905_10398_1_735 e)

private theorem ec99905_10398_1_1243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) ec99905_10398_1_57 (ec99905_10398_1_627 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_834 e ec99905_10398_1_57 ec99905_10398_1_159 (ec99905_10398_1_627 e) (ec99905_10398_1_836 e)

private theorem ec99905_10398_1_1256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) ec99905_10398_1_73 (ec99905_10398_1_646 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_855 e ec99905_10398_1_73 (ec99905_10398_1_143 e) (ec99905_10398_1_646 e) (ec99905_10398_1_859 e)

private theorem ec99905_10398_1_1311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_651 e) ec99905_10398_1_19 ec99905_10398_1_278 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_739 e ec99905_10398_1_19 ec99905_10398_1_172 ec99905_10398_1_278 (ec99905_10398_1_1148 e)

private theorem ec99905_10398_1_1321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) ec99905_10398_1_63 (ec99905_10398_1_827 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_996 e ec99905_10398_1_63 (ec99905_10398_1_171 e) (ec99905_10398_1_827 e) (ec99905_10398_1_993 e)

private theorem ec99905_10398_1_1325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) ec99905_10398_1_63 (ec99905_10398_1_851 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1009 e ec99905_10398_1_63 ec99905_10398_1_159 (ec99905_10398_1_851 e) (ec99905_10398_1_999 e)

private theorem ec99905_10398_1_1326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) ec99905_10398_1_58 (ec99905_10398_1_853 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1006 e ec99905_10398_1_58 ec99905_10398_1_159 (ec99905_10398_1_853 e) (ec99905_10398_1_1005 e)

private theorem ec99905_10398_1_1344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) ec99905_10398_1_2 ec99905_10398_1_263 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_834 e ec99905_10398_1_2 (ec99905_10398_1_412 e) ec99905_10398_1_263 (ec99905_10398_1_1243 e)

private theorem ec99905_10398_1_1348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) ec99905_10398_1_34 ec99905_10398_1_252 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_855 e ec99905_10398_1_34 (ec99905_10398_1_452 e) ec99905_10398_1_252 (ec99905_10398_1_1256 e)

private theorem ec99905_10398_1_1401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_115 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_832 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_10398_1_1344 e)

private theorem ec99905_10398_1_1422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) ec99905_10398_1_19 (ec99905_10398_1_579 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_996 e ec99905_10398_1_19 (ec99905_10398_1_464 e) (ec99905_10398_1_579 e) (ec99905_10398_1_1321 e)

private theorem ec99905_10398_1_1426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) ec99905_10398_1_19 (ec99905_10398_1_639 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1009 e ec99905_10398_1_19 (ec99905_10398_1_412 e) (ec99905_10398_1_639 e) (ec99905_10398_1_1325 e)

private theorem ec99905_10398_1_1428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) ec99905_10398_1_28 (ec99905_10398_1_631 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1006 e ec99905_10398_1_28 (ec99905_10398_1_412 e) (ec99905_10398_1_631 e) (ec99905_10398_1_1326 e)

private theorem ec99905_10398_1_1433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e)) (ec99905_10398_1_412 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_120 ec99905_10398_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1003 e ec99905_10398_1_28 (ec99905_10398_1_412 e) (ec99905_10398_1_631 e) (ec99905_10398_1_1326 e)

private theorem ec99905_10398_1_1522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

private theorem ec99905_10398_1_1523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

private theorem ec99905_10398_1_1524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

private theorem ec99905_10398_1_1526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_669 (ec99905_10398_1_1517 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

private theorem ec99905_10398_1_1529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_429 ec99905_10398_1_702 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10398_1_429) (Nat.mul n ec99905_10398_1_702) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1530 e ec99905_10398_1_429 ec99905_10398_1_702

private theorem ec99905_10398_1_1599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10398_1_464 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10398_1_171 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_60 (nat_lit 0) (ec99905_10398_1_464 e) (ec99905_10398_1_171 e) (ec99905_10398_1_916 e ec_h0) (ec99905_10398_1_178 (ec99905_10398_1_942 e) (Nat.add ec99905_10398_1_432 ec99905_10398_1_437) (ec99905_10398_1_464 e) (ec99905_10398_1_171 e) ec99905_10398_1_242 ec99905_10398_1_316 (ec99905_10398_1_990 e ec99905_10398_1_19 (ec99905_10398_1_464 e) (ec99905_10398_1_579 e) (ec99905_10398_1_1321 e)) (ec99905_10398_1_992 e ec99905_10398_1_63 (ec99905_10398_1_171 e) (ec99905_10398_1_827 e) (ec99905_10398_1_993 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_994 e) ec99905_10398_1_432 ec99905_10398_1_437 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_994 e) (ec99905_10398_1_464 e) (ec99905_10398_1_512 e) ec99905_10398_1_236 ec99905_10398_1_204 (ec99905_10398_1_992 e ec99905_10398_1_19 (ec99905_10398_1_464 e) (ec99905_10398_1_579 e) (ec99905_10398_1_1321 e)) (ec99905_10398_1_990 e (nat_lit 1) (ec99905_10398_1_512 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1422 e)) (ec99905_10398_1_475 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_994 e) (ec99905_10398_1_512 e) (ec99905_10398_1_171 e) ec99905_10398_1_211 ec99905_10398_1_331 (ec99905_10398_1_992 e (nat_lit 1) (ec99905_10398_1_512 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1422 e)) (ec99905_10398_1_990 e ec99905_10398_1_63 (ec99905_10398_1_171 e) (ec99905_10398_1_827 e) (ec99905_10398_1_993 e)) (ec99905_10398_1_837 e ec_h0))))

private theorem ec99905_10398_1_1609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_653 (ec99905_10398_1_1512 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_653 (ec99905_10398_1_137 e) (ec99905_10398_1_1512 e) (ec99905_10398_1_1526 e)

private theorem ec99905_10398_1_1612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_591 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_217 (ec99905_10398_1_957 e) ec99905_10398_1_879 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_591 e) (nat_lit 0) ec99905_10398_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_10398_1_1000 e)) (ec99905_10398_1_1004 e (nat_lit 1) (ec99905_10398_1_591 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1426 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1011 e ec99905_10398_1_336 ec99905_10398_1_758 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1000 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_412 e) (nat_lit 0) ec99905_10398_1_242 (ec99905_10398_1_1010 e) (ec99905_10398_1_1008 e ec99905_10398_1_19 (ec99905_10398_1_412 e) (ec99905_10398_1_639 e) (ec99905_10398_1_1325 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_377 e)).1) (ec99905_10398_1_1011 e ec99905_10398_1_346 ec99905_10398_1_614 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1000 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_159 (nat_lit 0) ec99905_10398_1_331 (ec99905_10398_1_1010 e) (ec99905_10398_1_1008 e ec99905_10398_1_63 ec99905_10398_1_159 (ec99905_10398_1_851 e) (ec99905_10398_1_999 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 (Nat.add ec99905_10398_1_300 ec99905_10398_1_391) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_159 (nat_lit 0) (ec99905_10398_1_94 ec99905_10398_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec99905_10398_1_575) (ec99905_10398_1_580 ec99905_10398_1_36 ec99905_10398_1_159 ec99905_10398_1_248 ec99905_10398_1_568) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_10398_1_575 ec99905_10398_1_300 ec99905_10398_1_391 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_10398_1_575 ec99905_10398_1_185 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_10398_1_575 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec99905_10398_1_575) (ec99905_10398_1_583 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec99905_10398_1_998) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec99905_10398_1_575 ec99905_10398_1_134 ec99905_10398_1_159 ec99905_10398_1_222 ec99905_10398_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_10398_1_575 ec99905_10398_1_86 ec99905_10398_1_98 (nat_lit 4) (ec99905_10398_1_580 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec99905_10398_1_998)) (ec99905_10398_1_583 ec99905_10398_1_36 ec99905_10398_1_159 ec99905_10398_1_248 ec99905_10398_1_568) ec99905_10398_1_468)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1000 e) (ec99905_10398_1_560 e) (ec99905_10398_1_591 e) ec99905_10398_1_499 ec99905_10398_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_10398_1_1000 e) (ec99905_10398_1_412 e) ec99905_10398_1_159 ec99905_10398_1_236 ec99905_10398_1_316 (ec99905_10398_1_1004 e ec99905_10398_1_19 (ec99905_10398_1_412 e) (ec99905_10398_1_639 e) (ec99905_10398_1_1325 e)) (ec99905_10398_1_1004 e ec99905_10398_1_63 ec99905_10398_1_159 (ec99905_10398_1_851 e) (ec99905_10398_1_999 e))) (ec99905_10398_1_1008 e (nat_lit 1) (ec99905_10398_1_591 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1426 e)) (ec99905_10398_1_449 e))))

private theorem ec99905_10398_1_1613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_591 e) (ec99905_10398_1_1068 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_591 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1068 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_s841 Bool.false (ec99905_10398_1_591 e) (ec99905_10398_1_1068 e)).2 ((ec99905_10398_1_561 e).2 (ec99905_10398_1_1612 e))

private theorem ec99905_10398_1_1616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_635 (ec99905_10398_1_1510 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_635 (ec99905_10398_1_491 e) (ec99905_10398_1_1510 e) (ec99905_10398_1_1609 e)

private theorem ec99905_10398_1_1620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_619 (ec99905_10398_1_1501 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_619 (ec99905_10398_1_1200 e) (ec99905_10398_1_1501 e) (ec99905_10398_1_1616 e)

private theorem ec99905_10398_1_1635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_10398_1_591 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_412 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec99905_10398_1_120 (ec99905_10398_1_961 e) (Nat.add ec99905_10398_1_623 ec99905_10398_1_498) (ec99905_10398_1_591 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_412 e)) (ec99905_10398_1_142 (nat_lit 1)) (Nat.mul (nat_lit 2) ec99905_10398_1_243) (ec99905_10398_1_1003 e (nat_lit 1) (ec99905_10398_1_591 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_10398_1_1428 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1007 e) (ec99905_10398_1_412 e) ec99905_10398_1_243 (nat_lit 2) (ec99905_10398_1_1001 e ec99905_10398_1_28 (ec99905_10398_1_412 e) (ec99905_10398_1_631 e) (ec99905_10398_1_1326 e))) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1007 e) ec99905_10398_1_623 ec99905_10398_1_498 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_10398_1_1007 e) (ec99905_10398_1_591 e) (ec99905_10398_1_560 e) ec99905_10398_1_186 ec99905_10398_1_493 (ec99905_10398_1_1001 e (nat_lit 1) (ec99905_10398_1_591 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_10398_1_1428 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_10398_1_1007 e) (ec99905_10398_1_412 e) ec99905_10398_1_159 ec99905_10398_1_260 ec99905_10398_1_312 (ec99905_10398_1_1433 e) (ec99905_10398_1_1003 e ec99905_10398_1_58 ec99905_10398_1_159 (ec99905_10398_1_853 e) (ec99905_10398_1_1005 e))) (ec99905_10398_1_449 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1007 e) ec99905_10398_1_159 (ec99905_10398_1_412 e) ec99905_10398_1_330 ec99905_10398_1_260 (ec99905_10398_1_1001 e ec99905_10398_1_58 ec99905_10398_1_159 (ec99905_10398_1_853 e) (ec99905_10398_1_1005 e)) (ec99905_10398_1_1433 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 32) ec99905_10398_1_115 (ec99905_10398_1_766 e) (Nat.add ec99905_10398_1_490 ec99905_10398_1_644) ec99905_10398_1_159 (ec99905_10398_1_412 e) (ec99905_10398_1_138 ec99905_10398_1_57) (ec99905_10398_1_151 ec99905_10398_1_2) (ec99905_10398_1_832 e ec99905_10398_1_57 ec99905_10398_1_159 (ec99905_10398_1_627 e) (ec99905_10398_1_836 e)) (ec99905_10398_1_833 e ec99905_10398_1_2 (ec99905_10398_1_412 e) ec99905_10398_1_263 (ec99905_10398_1_1243 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_10398_1_850 e ec99905_10398_1_490 ec99905_10398_1_644 Bool.false Bool.true (ec99905_10398_1_846 e ec99905_10398_1_159 ec99905_10398_1_134 ec99905_10398_1_309 ec99905_10398_1_269 (ec99905_10398_1_833 e ec99905_10398_1_57 ec99905_10398_1_159 (ec99905_10398_1_627 e) (ec99905_10398_1_836 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_835 e) ec99905_10398_1_86 ec99905_10398_1_219 (nat_lit 4) (ec99905_10398_1_1401 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_10398_1_159 ec99905_10398_1_134 ec99905_10398_1_468)) (ec99905_10398_1_850 e ec99905_10398_1_462 ec99905_10398_1_341 Bool.false Bool.true (ec99905_10398_1_846 e ec99905_10398_1_167 (ec99905_10398_1_412 e) ec99905_10398_1_239 ec99905_10398_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_835 e) ec99905_10398_1_86 ec99905_10398_1_218 (nat_lit 6) (ec99905_10398_1_833 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_10398_1_1344 e))) (ec99905_10398_1_832 e ec99905_10398_1_2 (ec99905_10398_1_412 e) ec99905_10398_1_263 (ec99905_10398_1_1243 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_10398_1_167 (ec99905_10398_1_452 e) (ec99905_10398_1_412 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 52) ec99905_10398_1_129 (ec99905_10398_1_790 e) (Nat.add ec99905_10398_1_508 ec99905_10398_1_519) ec99905_10398_1_167 (ec99905_10398_1_452 e) (Nat.mul (nat_lit 6) ec99905_10398_1_208) (ec99905_10398_1_136 ec99905_10398_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_866 e) ec99905_10398_1_86 ec99905_10398_1_208 (nat_lit 6) (ec99905_10398_1_863 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec99905_10398_1_1348 e))) (ec99905_10398_1_867 e ec99905_10398_1_34 (ec99905_10398_1_452 e) ec99905_10398_1_252 (ec99905_10398_1_1256 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_866 e) ec99905_10398_1_508 ec99905_10398_1_519 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_866 e) ec99905_10398_1_441 Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_866 e) ec99905_10398_1_86 (ec99905_10398_1_143 e) ec99905_10398_1_194 ec99905_10398_1_311 (ec99905_10398_1_867 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec99905_10398_1_1348 e)) (ec99905_10398_1_863 e ec99905_10398_1_73 (ec99905_10398_1_143 e) (ec99905_10398_1_646 e) (ec99905_10398_1_859 e)) (ec99905_10398_1_178 (ec99905_10398_1_651 e) (ec99905_10398_1_340 ec99905_10398_1_615) ec99905_10398_1_86 (ec99905_10398_1_143 e) ec99905_10398_1_204 ec99905_10398_1_316 (ec99905_10398_1_736 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1311 e)) (ec99905_10398_1_737 e ec99905_10398_1_63 (ec99905_10398_1_143 e) ec99905_10398_1_469 (ec99905_10398_1_735 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_741 e) ec99905_10398_1_336 ec99905_10398_1_615 Bool.false Bool.false (ec99905_10398_1_751 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 (nat_lit 0) ec99905_10398_1_242 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_741 e)) (ec99905_10398_1_736 e ec99905_10398_1_19 ec99905_10398_1_172 ec99905_10398_1_278 (ec99905_10398_1_1148 e)) ec99905_10398_1_596) (ec99905_10398_1_751 e ec99905_10398_1_351 (ec99905_10398_1_143 e) ec99905_10398_1_421 ec99905_10398_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_10398_1_741 e) ec99905_10398_1_172 ec99905_10398_1_86 ec99905_10398_1_236 ec99905_10398_1_211 (ec99905_10398_1_737 e ec99905_10398_1_19 ec99905_10398_1_172 ec99905_10398_1_278 (ec99905_10398_1_1148 e)) (ec99905_10398_1_737 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1311 e))) (ec99905_10398_1_736 e ec99905_10398_1_63 (ec99905_10398_1_143 e) ec99905_10398_1_469 (ec99905_10398_1_735 e)) (ec99905_10398_1_368 e ec_h0)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_866 e) (ec99905_10398_1_225 e) (ec99905_10398_1_452 e) ec99905_10398_1_349 ec99905_10398_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_866 e) (ec99905_10398_1_143 e) ec99905_10398_1_321 (nat_lit 6) (ec99905_10398_1_867 e ec99905_10398_1_73 (ec99905_10398_1_143 e) (ec99905_10398_1_646 e) (ec99905_10398_1_859 e))) (ec99905_10398_1_863 e ec99905_10398_1_34 (ec99905_10398_1_452 e) ec99905_10398_1_252 (ec99905_10398_1_1256 e)) (ec99905_10398_1_845 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_10398_1_412 e) (ec99905_10398_1_452 e) (ec99905_10398_1_285 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_835 e) ec99905_10398_1_246 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_835 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_219 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_835 e)) (ec99905_10398_1_1401 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))))))

private theorem ec99905_10398_1_1643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_597 (ec99905_10398_1_1491 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_597 (ec99905_10398_1_1241 e) (ec99905_10398_1_1491 e) (ec99905_10398_1_1620 e)

private theorem ec99905_10398_1_1665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_569 (ec99905_10398_1_1483 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_569 (ec99905_10398_1_502 e) (ec99905_10398_1_1483 e) (ec99905_10398_1_1643 e)

private theorem ec99905_10398_1_1685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10398_1_591 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_10398_1_412 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_60 (nat_lit 1) (ec99905_10398_1_591 e) (ec99905_10398_1_412 e) (ec99905_10398_1_1612 e) (ec99905_10398_1_1635 e ec_h0)

private theorem ec99905_10398_1_1687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_554) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_554 (ec99905_10398_1_227 e) (ec99905_10398_1_1479 e) (ec99905_10398_1_1665 e)

private theorem ec99905_10398_1_1688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_554 (ec99905_10398_1_1479 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_554 (ec99905_10398_1_227 e) (ec99905_10398_1_1479 e) (ec99905_10398_1_1665 e)

private theorem ec99905_10398_1_1701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_535 (ec99905_10398_1_1474 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_535 (ec99905_10398_1_233 e) (ec99905_10398_1_1474 e) (ec99905_10398_1_1688 e)

private theorem ec99905_10398_1_1721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_477 (ec99905_10398_1_1469 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_477 ec99905_10398_1_392 (ec99905_10398_1_1469 e) (ec99905_10398_1_1701 e)

private theorem ec99905_10398_1_1743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_458 (ec99905_10398_1_1465 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_458 ec99905_10398_1_45 (ec99905_10398_1_1465 e) (ec99905_10398_1_1721 e)

private theorem ec99905_10398_1_1756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_426 (ec99905_10398_1_1461 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_426 ec99905_10398_1_47 (ec99905_10398_1_1461 e) (ec99905_10398_1_1743 e)

private theorem ec99905_10398_1_1764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_491 e) (ec99905_10398_1_227 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_976 ec99905_10398_1_934) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1529 e (ec99905_10398_1_491 e) (ec99905_10398_1_227 e) ec99905_10398_1_976 ec99905_10398_1_934 (ec99905_10398_1_1522 e ec99905_10398_1_635 (ec99905_10398_1_491 e) (ec99905_10398_1_1510 e) (ec99905_10398_1_1609 e)) (ec99905_10398_1_1687 e)

private theorem ec99905_10398_1_1783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_395 (ec99905_10398_1_1455 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_395 ec99905_10398_1_433 (ec99905_10398_1_1455 e) (ec99905_10398_1_1756 e)

private theorem ec99905_10398_1_1797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_976 ec99905_10398_1_934) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1764 e (ec99905_10398_1_1599 e ec_h0)

private theorem ec99905_10398_1_1805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_383 (ec99905_10398_1_1452 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_383 ec99905_10398_1_46 (ec99905_10398_1_1452 e) (ec99905_10398_1_1783 e)

private theorem ec99905_10398_1_1812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 3199)) ec99905_10398_1_1201) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1201 Bool.false (nat_lit 3199) (ec99905_10398_1_1797 e ec_h0)

private theorem ec99905_10398_1_1822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_343 (ec99905_10398_1_1420 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_343 (ec99905_10398_1_1076 e) (ec99905_10398_1_1420 e) (ec99905_10398_1_1805 e)

private theorem ec99905_10398_1_1823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_1076 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_343) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_343 (ec99905_10398_1_1076 e) (ec99905_10398_1_1420 e) (ec99905_10398_1_1805 e)

private theorem ec99905_10398_1_1833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_308) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_308 (ec99905_10398_1_609 e) (ec99905_10398_1_1390 e) (ec99905_10398_1_1822 e)

private theorem ec99905_10398_1_1834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_609 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_308) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_308 (ec99905_10398_1_609 e) (ec99905_10398_1_1390 e) (ec99905_10398_1_1822 e)

private theorem ec99905_10398_1_1835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_308 (ec99905_10398_1_1390 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_308 (ec99905_10398_1_609 e) (ec99905_10398_1_1390 e) (ec99905_10398_1_1822 e)

private theorem ec99905_10398_1_1847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_434 e) ec99905_10398_1_463) ec99905_10398_1_1033 → @LE.le Real Real.instLE (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_434 e) ec99905_10398_1_463) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_802 ec99905_10398_1_1033) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1529 e (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_434 e) ec99905_10398_1_463) ec99905_10398_1_802 ec99905_10398_1_1033 (ec99905_10398_1_1834 e)

private theorem ec99905_10398_1_1848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_1076 e) ec99905_10398_1_813 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e)) (Nat.add ec99905_10398_1_796 ec99905_10398_1_813) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1533 e (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e) ec99905_10398_1_796 ec99905_10398_1_813 (ec99905_10398_1_1833 e)

private theorem ec99905_10398_1_1850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_258 (ec99905_10398_1_1198 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_258 (ec99905_10398_1_1191 e) (ec99905_10398_1_1198 e) (ec99905_10398_1_1835 e)

private theorem ec99905_10398_1_1851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1191 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_258 (ec99905_10398_1_1191 e) (ec99905_10398_1_1198 e) (ec99905_10398_1_1835 e)

private theorem ec99905_10398_1_1864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_189 (ec99905_10398_1_1056 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_189 (ec99905_10398_1_655 e) (ec99905_10398_1_1056 e) (ec99905_10398_1_1850 e)

private theorem ec99905_10398_1_1869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_1178 e) ec99905_10398_1_1090 → @LE.le Real Real.instLE (ec99905_10398_1_1191 e) (ec99905_10398_1_1178 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_784 ec99905_10398_1_1090) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1529 e (ec99905_10398_1_1191 e) (ec99905_10398_1_1178 e) ec99905_10398_1_784 ec99905_10398_1_1090 (ec99905_10398_1_1851 e)

private theorem ec99905_10398_1_1879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_96 (ec99905_10398_1_897 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_96 (ec99905_10398_1_488 e) (ec99905_10398_1_897 e) (ec99905_10398_1_1864 e)

private theorem ec99905_10398_1_1898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_65 ec99905_10398_1_634 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_65 (ec99905_10398_1_434 e) ec99905_10398_1_634 (ec99905_10398_1_1879 e)

private theorem ec99905_10398_1_1899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_434 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_65 (ec99905_10398_1_434 e) ec99905_10398_1_634 (ec99905_10398_1_1879 e)

private theorem ec99905_10398_1_1906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_18 ec99905_10398_1_429 ec99905_10398_1_262 (ec99905_10398_1_1898 e)

private theorem ec99905_10398_1_1912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_463 ec99905_10398_1_725 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_434 e) ec99905_10398_1_463) (Nat.add ec99905_10398_1_733 ec99905_10398_1_725) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1533 e (ec99905_10398_1_434 e) ec99905_10398_1_463 ec99905_10398_1_733 ec99905_10398_1_725 (ec99905_10398_1_1899 e)

private theorem ec99905_10398_1_1927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10398_1_429) (Nat.mul (nat_lit 1) ec99905_10398_1_702) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1552 e (nat_lit 1) (ec99905_10398_1_1906 e)

private theorem ec99905_10398_1_2033 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e)) (Nat.add ec99905_10398_1_796 ec99905_10398_1_813) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1848 e (ec99905_10398_1_1823 e)

private theorem ec99905_10398_1_2095 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_434 e) ec99905_10398_1_463) (Nat.add ec99905_10398_1_733 ec99905_10398_1_725) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1912 e (ec99905_10398_1_1927 e)

private theorem ec99905_10398_1_2144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_1191 e) (ec99905_10398_1_1178 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_784 ec99905_10398_1_1090) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1869 e (ec99905_10398_1_2033 e)

private theorem ec99905_10398_1_2153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_784 ec99905_10398_1_1090) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2144 e (ec99905_10398_1_1613 e)

private theorem ec99905_10398_1_2154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1240) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1240 Bool.false (nat_lit 12799) (ec99905_10398_1_2153 e)

private theorem ec99905_10398_1_2157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1252 ec99905_10398_1_1212) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1252 ec99905_10398_1_1212 Bool.false Bool.false (ec99905_10398_1_2154 e)

private theorem ec99905_10398_1_2165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_434 e) ec99905_10398_1_463) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_802 ec99905_10398_1_1033) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1847 e (ec99905_10398_1_2095 e)

private theorem ec99905_10398_1_2179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_802 ec99905_10398_1_1033) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2165 e (ec99905_10398_1_1685 e ec_h0)

private theorem ec99905_10398_1_2180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1199) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1199 Bool.false (nat_lit 12799) (ec99905_10398_1_2179 e ec_h0)

private theorem ec99905_10398_1_2182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1210 ec99905_10398_1_1395) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1210 ec99905_10398_1_1395 Bool.false Bool.false (ec99905_10398_1_2180 e ec_h0)

private theorem ec99905_10398_1_2184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1252 ec99905_10398_1_1212) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2157 e (ec99905_10398_1_1812 e ec_h0)

private theorem ec99905_10398_1_2212_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1210 ec99905_10398_1_1395) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2182 e ec_h0 (ec99905_10398_1_2184 e ec_h0)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2212_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2212_s841_oai
