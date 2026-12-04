-- Prove2me | solution 1 for PiNormality.PaperAnalysis.actual_minor_analytic_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:35:13.473196+00:00
-- url     : https://prove2.me/submissions/032fbf5a-1774-4da0-a236-ac4a5daa1a6e

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_ba.hex_0c.Def_PiBaseB_ResearchPaperAnalysis
import Theorems.hex_0a.hex_72.Thm_OAI_PiExponent_LogTailAnalytic_hasSum_coeff_mul
import Theorems.hex_90.hex_ca.Thm_OAI_PiExponent_MatrixTranslation_det_matrix_translation
import Theorems.hex_b5.hex_12.Thm_OAI_PiExponent_RowTranslation_shiftCoefficient_eq
import Theorems.hex_e9.hex_26.Thm_OAI_PiExponent_formal_period_collision_bound
/-! Terminal implications for power-denominator approximations, with the analytic,
interpolation, and improved arithmetic inputs stated separately. -/

open Filter
open scoped Topology
open OAI OAI.PiExponent PiNormality.RestrictedParameters

namespace PiNormality.RestrictedComparison

theorem collisionConstant_pos : 0 < collisionConstant := by
  unfold collisionConstant
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

end PiNormality.RestrictedComparison


namespace OAI

namespace PiExponent.RowTranslation

open scoped BigOperators
open MvPolynomial

section PolynomialShift
variable {σ R : Type*} [CommSemiring R]

end PolynomialShift

section FiniteExpansion
variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]

omit [DecidableEq σ] in
theorem shift_monomial_one (c : σ → R) (a : σ →₀ ℕ) :
    shift c (monomial a 1) = ∏ i, (X i + C (c i)) ^ a i := by
  simp only [shift, eval₂Hom_monomial, map_one, one_mul]
  exact a.prod_fintype _ (fun i => pow_zero _)

end FiniteExpansion

section FormalSeriesRow
variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

omit [DecidableEq σ] in
theorem rowScalar_ne_zero_le (ε : σ → R) (τ : σ → PowerSeries R)
    (β a : σ →₀ ℕ) (d : ∀ i, Fin (a i - β i + 1)) (k : ℕ)
    (h : rowScalar ε τ β a d k ≠ 0) : β ≤ a := by
  intro i
  by_contra hn
  have hi : a i < β i := by omega
  have hp : (∏ j, (a j).choose (β j) * (a j - β j).choose (d j) : ℕ) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Nat.choose_eq_zero_of_lt hi]
  exact h (by simp [rowScalar, hp])

end FormalSeriesRow

section FiniteExpansion
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem choose_product_le_four_pow (a β d : ℕ) :
    a.choose β * (a - β).choose d ≤ 4 ^ a := by
  calc
    a.choose β * (a - β).choose d ≤ 2 ^ a * 2 ^ (a - β) :=
      Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)
    _ ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    _ = 4 ^ a := by rw [← mul_pow]; norm_num

omit [DecidableEq σ] in
theorem multi_choose_product_le_four_pow (a β d : σ → ℕ) :
    (∏ i, (a i).choose (β i) * (a i - β i).choose (d i)) ≤
      4 ^ (∑ i, a i) := by
  calc
    _ ≤ ∏ i, 4 ^ a i := Finset.prod_le_prod' (fun i hi => choose_product_le_four_pow _ _ _)
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

theorem card_bounded_indices_le (a : σ → ℕ) (H : ℕ) (ha : ∀ i, a i ≤ H) :
    Fintype.card (∀ i, Fin (a i + 1)) ≤ (H + 1) ^ Fintype.card σ := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ _i : σ, (H + 1) := Finset.prod_le_prod' (fun i hi => Nat.add_le_add_right (ha i) 1)
    _ = _ := by simp

theorem card_rowChoices_le (S : Finset (σ →₀ ℕ)) (β : σ →₀ ℕ) (s H : ℕ)
    (ha : ∀ a ∈ S, ∀ i, a i ≤ H) :
    Fintype.card (RowChoices S β s) ≤ S.card * (H + 1) ^ Fintype.card σ * (s + 1) := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc
    _ ≤ ∑ _a : S, (H + 1) ^ Fintype.card σ * (s + 1) := by
      apply Finset.sum_le_sum
      intro a ha'
      apply Nat.mul_le_mul_right
      exact card_bounded_indices_le _ H (fun i => (Nat.sub_le _ _).trans (ha a.1 a.2 i))
    _ = _ := by simp [Nat.mul_assoc]

theorem card_rowChoices_box_le (S : Finset (σ →₀ ℕ)) (β : σ →₀ ℕ) (s H : ℕ)
    (ha : ∀ a ∈ S, ∀ i, a i ≤ H)
    (hS : S.card ≤ (H + 1) ^ Fintype.card σ) :
    Fintype.card (RowChoices S β s) ≤ (H + 1) ^ (2 * Fintype.card σ) * (s + 1) := by
  calc
    _ ≤ S.card * (H + 1) ^ Fintype.card σ * (s + 1) := card_rowChoices_le S β s H ha
    _ ≤ (H + 1) ^ Fintype.card σ * (H + 1) ^ Fintype.card σ * (s + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
    _ = _ := by rw [← pow_add]; congr 2; omega

omit [DecidableEq σ] in
theorem norm_rowScalar_le (ε : σ → ℂ) (τ : σ → PowerSeries ℂ)
    (β a : σ →₀ ℕ) (d : ∀ i, Fin (a i - β i + 1)) (k : ℕ) (B : ℝ)
    (hτ : ‖PowerSeries.coeff k (∏ i, τ i ^ (d i : ℕ))‖ ≤ B) :
    ‖rowScalar ε τ β a d k‖ ≤
      (4 : ℝ) ^ (∑ i, a i) * (∏ i, ‖ε i‖ ^ (a i - β i - d i)) * B := by
  have hbin : ((∏ i, (a i).choose (β i) * (a i - β i).choose (d i) : ℕ) : ℝ) ≤
      (4 : ℝ) ^ (∑ i, a i) := by
    exact_mod_cast multi_choose_product_le_four_pow (fun i => a i) (fun i => β i) (fun i => (d i : ℕ))
  simp only [rowScalar, norm_mul, norm_prod, norm_pow, Complex.norm_natCast]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hbin (by positivity)) hτ
    (norm_nonneg _) (by positivity)

end FiniteExpansion

variable {R : Type*} [CommRing R]

theorem order_tail (T : ℕ) (f : PowerSeries R) :
    (T : ℕ∞) ≤ (tail T f).order := by
  apply PowerSeries.nat_le_order
  exact fun k hk => coeff_tail_of_lt T k f hk

theorem order_tail_prod {ι : Type*} (s : Finset ι) (T d : ι → ℕ)
    (f : ι → PowerSeries R) :
    ((∑ i ∈ s, d i * T i : ℕ) : ℕ∞) ≤
      (∏ i ∈ s, tail (T i) (f i) ^ d i).order := by
  calc
    ((∑ i ∈ s, d i * T i : ℕ) : ℕ∞) = ∑ i ∈ s, d i • (T i : ℕ∞) := by
      simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, d i • (tail (T i) (f i)).order := by
      exact Finset.sum_le_sum (fun i hi => nsmul_le_nsmul_right (order_tail _ _) _)
    _ ≤ ∑ i ∈ s, (tail (T i) (f i) ^ d i).order := by
      exact Finset.sum_le_sum (fun i hi => PowerSeries.le_order_pow _ _)
    _ ≤ (∏ i ∈ s, tail (T i) (f i) ^ d i).order := PowerSeries.le_order_prod _ _

theorem tail_budget_nat {ι : Type*} (s : Finset ι) (T d : ι → ℕ)
    (f : ι → PowerSeries R) (k : ℕ)
    (hk : PowerSeries.coeff k (∏ i ∈ s, tail (T i) (f i) ^ d i) ≠ 0) :
    ∑ i ∈ s, d i * T i ≤ k := by
  exact_mod_cast (order_tail_prod s T d f).trans (PowerSeries.order_le k hk)

theorem tail_weight_budget {ι : Type*} (s : Finset ι) (T d : ι → ℕ)
    (f : ι → PowerSeries R) (k : ℕ) (w : ι → ℝ) (v F : ℝ)
    (hv : 0 ≤ v) (hF : 0 < F)
    (hT : ∀ i ∈ s, F * w i ≤ v * T i)
    (hk : PowerSeries.coeff k (∏ i ∈ s, tail (T i) (f i) ^ d i) ≠ 0) :
    ∑ i ∈ s, (d i : ℝ) * w i ≤ v * k / F := by
  apply (le_div_iff₀ hF).2
  calc
    (∑ i ∈ s, (d i : ℝ) * w i) * F =
        ∑ i ∈ s, (d i : ℝ) * (F * w i) := by rw [Finset.sum_mul]; congr 1; ext i; ring
    _ ≤ ∑ i ∈ s, (d i : ℝ) * (v * T i) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hT i hi) (Nat.cast_nonneg _))
    _ = v * (∑ i ∈ s, (d i * T i : ℕ) : ℕ) := by
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ v * k := mul_le_mul_of_nonneg_left (by exact_mod_cast tail_budget_nat s T d f k hk) hv

end PiExponent.RowTranslation

end OAI


namespace OAI

open scoped BigOperators

namespace PiExponent.InterpolationMatrix

theorem column_mem_iff {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (a : Fin (m + 1) → ℕ) :
    a ∈ PiExponent.realWeightedSimplex (columnWeights w0 w) H ↔
      w0 * (a 0 : ℝ) + ∑ i, w i * (a i.succ : ℝ) ≤ H := by
  have hp : ∀ i, 0 < columnWeights w0 w i := by
    intro i
    refine Fin.cases hw0 (fun j => hw j) i
  rw [PiExponent.mem_realWeightedSimplex hp, Fin.sum_univ_succ]
  rfl

theorem row_mem_iff {m : ℕ} {v0 θ H : ℝ} {w : Fin m → ℝ}
    (hv0 : 0 < v0) (hθ : 0 < θ) (hw : ∀ i, 0 < w i) (b : Fin (m + 1) → ℕ) :
    b ∈ PiExponent.strictWeightedSimplex (rowWeights v0 θ w) H ↔
      v0 * (b 0 : ℝ) + (∑ i, w i * (b i.succ : ℝ)) / θ < H := by
  have hp : ∀ i, 0 < rowWeights v0 θ w i := by
    intro i
    refine Fin.cases hv0 (fun j => div_pos (hw j) hθ) i
  rw [PiExponent.mem_strictWeightedSimplex hp, Fin.sum_univ_succ]
  simp only [rowWeights, Fin.cases_zero, Fin.cases_succ, div_mul_eq_mul_div,
    Finset.sum_div]

theorem column_weight_le {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (c : Column w0 w H) :
    w0 * (c.1 0 : ℝ) + ∑ i, w i * (c.1 i.succ : ℝ) ≤ H :=
  (column_mem_iff hw0 hw c.1).mp c.2

theorem row_weight_lt {m K : ℕ} {v0 θ H : ℝ} {w : Fin m → ℝ}
    (hv0 : 0 < v0) (hθ : 0 < θ) (hw : ∀ i, 0 < w i) (ρ : Row K v0 θ w H) :
    v0 * (ρ.2.1 0 : ℝ) + (∑ i, w i * (ρ.2.1 i.succ : ℝ)) / θ < H :=
  (row_mem_iff hv0 hθ hw ρ.2.1).mp ρ.2.2

end PiExponent.InterpolationMatrix

end OAI


namespace OAI

namespace PiExponent.Collision

open scoped BigOperators

variable {G : Type*}

theorem sum_sq_le_card_mul_sum_sq (S : Finset G) (n : G → ℝ) :
    (∑ a ∈ S, n a) ^ 2 ≤ (S.card : ℝ) * ∑ a ∈ S, n a ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ : G => (1 : ℝ)) n

theorem sum_sq_le_card_mul_total_sq (S U : Finset G) (hSU : S ⊆ U)
    (n : G → ℝ) :
    (∑ a ∈ S, n a) ^ 2 ≤ (S.card : ℝ) * ∑ a ∈ U, n a ^ 2 := by
  apply (sum_sq_le_card_mul_sum_sq S n).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg hSU (fun a _ _ => sq_nonneg (n a))

variable [Fintype G]

theorem sum_sq_le_card_mul_univ_sq (S : Finset G) (n : G → ℝ) :
    (∑ a ∈ S, n a) ^ 2 ≤ (S.card : ℝ) * ∑ a, n a ^ 2 := by
  exact sum_sq_le_card_mul_total_sq S Finset.univ (Finset.subset_univ S) n

end PiExponent.Collision

end OAI


namespace OAI

open scoped BigOperators

namespace PiExponent.Collision

theorem sum_multiplicity_eq_card_filter {ι κ : Type*} [DecidableEq κ]
    (rows : Finset ι) (groups : Finset κ) (group : ι → κ) :
    ∑ a ∈ groups, multiplicity rows group a =
      (rows.filter fun i => group i ∈ groups).card := by
  exact Finset.sum_card_fiberwise_eq_card_filter rows groups group

theorem cutoff_mul_high_count_le_sum {ι : Type*}
    (rows : Finset ι) (weight : ι → ℝ) (cutoff : ℝ)
    (hnonneg : ∀ i ∈ rows, 0 ≤ weight i) :
    cutoff * ((rows.filter fun i => ¬ weight i ≤ cutoff).card : ℝ) ≤
      ∑ i ∈ rows, weight i := by
  classical
  calc
    _ = ∑ i ∈ rows.filter (fun i => ¬ weight i ≤ cutoff), cutoff := by
      simp [mul_comm]
    _ ≤ ∑ i ∈ rows.filter (fun i => ¬ weight i ≤ cutoff), weight i := by
      apply Finset.sum_le_sum
      intro i hi
      exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ rows, weight i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ rows)
      intro i hi _
      exact hnonneg i hi

theorem sum_weight_ge_of_low_count_le {ι : Type*}
    (rows : Finset ι) (weight : ι → ℝ) {cutoff η : ℝ}
    (hcutoff : 0 ≤ cutoff) (hnonneg : ∀ i ∈ rows, 0 ≤ weight i)
    (hlow : ((rows.filter fun i => weight i ≤ cutoff).card : ℝ) ≤
      η * rows.card) :
    cutoff * (1 - η) * rows.card ≤ ∑ i ∈ rows, weight i := by
  classical
  have hcard : ((rows.filter fun i => weight i ≤ cutoff).card : ℝ) +
      ((rows.filter fun i => ¬ weight i ≤ cutoff).card : ℝ) = rows.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := rows)
      (fun i => weight i ≤ cutoff))
  have hhigh : (1 - η) * rows.card ≤
      ((rows.filter fun i => ¬ weight i ≤ cutoff).card : ℝ) := by nlinarith
  calc
    _ = cutoff * ((1 - η) * rows.card) := by ring
    _ ≤ cutoff * ((rows.filter fun i => ¬ weight i ≤ cutoff).card : ℝ) :=
      mul_le_mul_of_nonneg_left hhigh hcutoff
    _ ≤ ∑ i ∈ rows, weight i := cutoff_mul_high_count_le_sum rows weight cutoff hnonneg

end PiExponent.Collision

end OAI


namespace OAI

namespace PiExponent

theorem norm_period_error (p : ℤ) (q : ℕ) :
    ‖approximatePeriod p q - logarithmicPeriod‖ =
      2 * |Real.pi - (p : ℝ) / q| := by
  have heq : approximatePeriod p q - logarithmicPeriod =
      (2 * Complex.I) * (((p : ℝ) / q - Real.pi : ℝ) : ℂ) := by
    unfold approximatePeriod logarithmicPeriod
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num [norm_mul, abs_sub_comm]

theorem norm_center_error_le (nu : ℝ) {p : ℤ} {q j K : ℕ}
    (hj : j ≤ K)
    (happrox : |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu)) :
    ‖(j : ℂ) * (approximatePeriod p q - logarithmicPeriod)‖ ≤
      2 * K * (q : ℝ) ^ (-nu) := by
  rw [norm_mul, norm_period_error]
  have hjR : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj
  have hqpow : 0 ≤ (q : ℝ) ^ (-nu) := Real.rpow_nonneg (by positivity) _
  simp only [Complex.norm_natCast]
  nlinarith [abs_nonneg (Real.pi - (p : ℝ) / q)]

theorem ceil_log_bounds {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ (⌈Real.log q⌉₊ : ℝ) - Real.log q ∧
      (⌈Real.log q⌉₊ : ℝ) - Real.log q < 1 := by
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  constructor
  · exact sub_nonneg.mpr (Nat.le_ceil _)
  · have := Nat.ceil_lt_add_one hlog
    linarith

theorem rpow_neg_le_exp_ceil_log (nu : ℝ) {q : ℕ} (hnu : 0 ≤ nu) (hq : 1 ≤ q) :
    (q : ℝ) ^ (-nu) ≤
      Real.exp nu * Real.exp (-nu * (⌈Real.log q⌉₊ : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [Real.rpow_def_of_pos hqpos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hw := (ceil_log_bounds hq).2
  nlinarith

theorem norm_center_error_exp (nu : ℝ) {p : ℤ} {q j K : ℕ}
    (hnu : 0 ≤ nu) (hq : 1 ≤ q) (hj : j ≤ K)
    (happrox : |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu)) :
    ‖(j : ℂ) * (approximatePeriod p q - logarithmicPeriod)‖ ≤
      (2 * K * Real.exp nu) * Real.exp (-nu * (⌈Real.log q⌉₊ : ℝ)) := by
  calc
    _ ≤ 2 * K * (q : ℝ) ^ (-nu) := norm_center_error_le nu hj happrox
    _ ≤ 2 * K * (Real.exp nu * Real.exp (-nu * (⌈Real.log q⌉₊ : ℝ))) :=
      mul_le_mul_of_nonneg_left (rpow_neg_le_exp_ceil_log nu hnu hq) (by positivity)
    _ = _ := by ring

end PiExponent

end OAI


namespace OAI

open scoped BigOperators
open Complex Finset

namespace PiExponent.AnalyticCollision

theorem norm_rowTest_le {f : ℂ → ℂ} {D : ℝ}
    (hD : ∀ t ∈ Metric.sphere (0 : ℂ) (1 / 2), ‖f t‖ ≤ D) (ell : ℕ) :
    ‖rowTest ell f‖ ≤ (2 : ℝ) ^ ell * D := by
  unfold rowTest
  rw [cauchyPowerSeries_apply]
  calc
    _ ≤ (1 / 2 : ℝ) * (2 ^ ell * (2 * D)) := by
      apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by norm_num)
      intro z hz
      have hzR : ‖z‖ = (1 / 2 : ℝ) := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hz
      simp only [sub_zero, norm_smul, norm_pow, norm_div, norm_one, norm_inv, hzR]
      norm_num only [one_div, inv_div, div_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD z hz) (by norm_num))
        (by positivity)
    _ = _ := by ring

end PiExponent.AnalyticCollision

end OAI


namespace OAI

namespace PiExponent.MatrixTranslation

open scoped BigOperators
open MvPolynomial
open RowTranslation

theorem periodMonomial_as_shift {m : ℕ} (j : ℕ) (ω : ℂ) (h : ℕ)
    (a : Fin m → ℕ) :
    periodMonomial j ω h a = C ((1 + PowerSeries.X) ^ h) *
      shift (fun _ => periodCoordinate j ω) (monomial (InterpolationMatrix.exponentVector a) 1) := by
  rw [periodMonomial, shift_monomial_one]
  simp [add_comm]

theorem periodMonomial_coeff {m : ℕ} (j : ℕ) (ω : ℂ) (h : ℕ)
    (a : Fin m → ℕ) (A : Fin m →₀ ℕ) :
    (periodMonomial j ω h a).coeff A =
      ((∏ i, (a i).choose (A i) : ℕ) : PowerSeries ℂ) *
        (1 + PowerSeries.X) ^ h * periodCoordinate j ω ^ (∑ i : Fin m, (a i - A i)) := by
  rw [periodMonomial_as_shift, coeff_C_mul]
  change _ * shiftCoefficient _ _ _ = _
  rw [shiftCoefficient_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [InterpolationMatrix.exponentVector_apply, Nat.cast_prod]
  ring

theorem periodMonomial_support_le {m : ℕ} (j : ℕ) (ω : ℂ) (h : ℕ)
    (a : Fin m → ℕ) {A : Fin m →₀ ℕ}
    (hA : A ∈ (periodMonomial j ω h a).support) : ∀ i, A i ≤ a i := by
  intro i
  by_contra hn
  have hi : a i < A i := by omega
  have hzero : (∏ k, (a k).choose (A k) : ℕ) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Nat.choose_eq_zero_of_lt hi
  have hz : (periodMonomial j ω h a).coeff A = 0 := by
    rw [periodMonomial_coeff, hzero]
    simp
  exact (MvPolynomial.mem_support_iff.mp hA) hz

theorem periodMonomial_support_weight {m : ℕ} (j : ℕ) (ω : ℂ) (h : ℕ)
    (a : Fin m → ℕ) (w : Fin m → ℝ) (H : ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∑ i, w i * a i ≤ H) {A : Fin m →₀ ℕ}
    (hA : A ∈ (periodMonomial j ω h a).support) :
    ∑ i, w i * A i ≤ H := by
  apply le_trans _ ha
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact_mod_cast periodMonomial_support_le j ω h a hA i

theorem periodMonomial_support_subset {m : ℕ} (j : ℕ) (ω : ℂ) (h : ℕ)
    (a : Fin m → ℕ) (w : Fin m → ℝ) (H : ℝ) (hw : ∀ i, 0 < w i)
    (ha : ∑ i, w i * a i ≤ H) :
    (periodMonomial j ω h a).support ⊆ transverseIndices w H := by
  intro A hA
  apply (mem_transverseIndices w H hw A).2
  exact periodMonomial_support_weight j ω h a w H (fun i => (hw i).le) ha hA

theorem transverseIndices_coordinate_le {m : ℕ} (w : Fin m → ℝ) (H : ℝ)
    (hw : ∀ i, 1 ≤ w i) {A : Fin m →₀ ℕ} (hA : A ∈ transverseIndices w H) (i : Fin m) :
    A i ≤ ⌊H⌋₊ := by
  have hwpos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le zero_lt_one (hw i)
  have ha := (mem_transverseIndices w H hwpos A).mp hA
  apply Nat.le_floor
  calc
    (A i : ℝ) ≤ w i * A i := by nlinarith [show (0 : ℝ) ≤ (A i : ℝ) by positivity, hw i]
    _ ≤ ∑ k, w k * A k := Finset.single_le_sum
      (fun k hk => mul_nonneg (hwpos k).le (Nat.cast_nonneg _)) (Finset.mem_univ i)
    _ ≤ H := ha

theorem transverseIndices_card_le {m : ℕ} (w : Fin m → ℝ) (H : ℝ)
    (hw : ∀ i, 1 ≤ w i) :
    (transverseIndices w H).card ≤ (⌊H⌋₊ + 1) ^ m := by
  classical
  let box : Finset (Fin m → ℕ) := Fintype.piFinset (fun _ => Finset.range (⌊H⌋₊ + 1))
  have hcard : (transverseIndices w H).card ≤ box.card := by
    apply Finset.card_le_card_of_injOn (fun A : Fin m →₀ ℕ => fun i => A i)
    · intro A hA
      apply Fintype.mem_piFinset.mpr
      intro i
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (transverseIndices_coordinate_le w H hw hA i))
    · intro A hA B hB he
      exact Finsupp.ext (fun i => congrFun he i)
  simpa [box, Fintype.card_piFinset] using hcard

theorem row_term_count {m : ℕ} (w : Fin m → ℝ) (H v : ℝ)
    (hw : ∀ i, 1 ≤ w i) (β : Fin m →₀ ℕ) (s : ℕ) (hs : (s : ℝ) ≤ H / v) :
    Fintype.card (RowChoices (transverseIndices w H) β s) ≤
      (⌊H⌋₊ + 1) ^ (2 * m) * (⌊H / v⌋₊ + 1) := by
  have h := card_rowChoices_box_le (transverseIndices w H) β s ⌊H⌋₊
    (fun A hA i => transverseIndices_coordinate_le w H hw hA i)
    (by simpa using transverseIndices_card_le w H hw)
  simp only [Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_floor hs) 1))

end PiExponent.MatrixTranslation

end OAI


namespace OAI

namespace PiExponent

open scoped BigOperators

namespace InterpolationMatrix

end InterpolationMatrix

namespace MatrixArithmetic

theorem actual_row_card_pos {m K : ℕ} {v0 θ H : ℝ} {q : Fin m → ℕ}
    (hK : 0 < K) (hv0 : 0 < v0) (hθ : 0 < θ) (hH : 0 < H)
    (hw : ∀ i, 0 < logWeights q i) :
    0 < Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) := by
  apply Fintype.card_pos_iff.mpr
  refine ⟨⟨⟨0, hK⟩, ⟨fun _ => 0, ?_⟩⟩⟩
  apply (InterpolationMatrix.row_mem_iff hv0 hθ hw _).mpr
  simpa using hH

theorem ceil_log_weight_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < (⌈Real.log (q : ℝ)⌉₊ : ℝ) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  exact lt_of_lt_of_le (Real.log_pos hqR) (Nat.le_ceil _)

end MatrixArithmetic

end PiExponent

end OAI


namespace OAI

open scoped BigOperators

namespace PiExponent.DeterminantAnalyticBound

theorem two_alternative_exponent
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (group : ι → κ) (weight : κ → ℝ)
    {H A eta nu c N bbar E : ℝ}
    (hH : 0 < H) (hA : 0 ≤ A) (heta : 0 ≤ eta) (hnu : 0 ≤ nu)
    (hc : 0 ≤ c) (hN : 0 < N) (hw : ∀ a, 0 ≤ weight a)
    (hbeta : (Fintype.card ι : ℝ) * H * bbar ≤ ∑ i, weight (group i))
    (hcap : (((Finset.univ : Finset κ).filter (fun a => weight a ≤ A * H)).card : ℝ) ≤ N) :
    -nu * ((∑ i, weight (group i)) - (Fintype.card ι : ℝ) * H * bbar) -
      c * (∑ a, (Collision.multiplicity Finset.univ group a : ℝ) ^ 2) +
      (Fintype.card ι : ℝ) * H * E ≤
    (Fintype.card ι : ℝ) * H *
      (E + max (-c * eta ^ 2 * (Fintype.card ι : ℝ) / (H * N))
        (-nu * (A * (1 - eta) - bbar))) := by
  classical
  let S := (Finset.univ : Finset κ).filter (fun a => weight a ≤ A * H)
  let M : ℝ := Fintype.card ι
  let Z : ℝ := ∑ a, (Collision.multiplicity Finset.univ group a : ℝ) ^ 2
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmass : (∑ a ∈ S, (Collision.multiplicity Finset.univ group a : ℝ)) =
      (((Finset.univ : Finset ι).filter (fun i => weight (group i) ≤ A * H)).card : ℝ) := by
    have hn := Collision.sum_multiplicity_eq_card_filter (Finset.univ : Finset ι) S group
    have hn' : (∑ a ∈ S, Collision.multiplicity Finset.univ group a) =
        ((Finset.univ : Finset ι).filter (fun i => weight (group i) ≤ A * H)).card := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hn
    exact_mod_cast hn'
  by_cases hlow : eta * M ≤ ∑ a ∈ S, (Collision.multiplicity Finset.univ group a : ℝ)
  · have hsq : eta ^ 2 * M ^ 2 ≤ N * Z := by
      calc
        _ = (eta * M) ^ 2 := by ring
        _ ≤ (∑ a ∈ S, (Collision.multiplicity Finset.univ group a : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg heta hM) hlow 2
        _ ≤ (S.card : ℝ) * Z := Collision.sum_sq_le_card_mul_univ_sq S _
        _ ≤ N * Z := mul_le_mul_of_nonneg_right hcap hZ
    have hcollision : -c * Z ≤ M * H * (-c * eta ^ 2 * M / (H * N)) := by
      have hz : eta ^ 2 * M ^ 2 / N ≤ Z := (div_le_iff₀ hN).mpr (by nlinarith [hsq])
      have hh := mul_le_mul_of_nonneg_left hz hc
      have he : M * H * (-c * eta ^ 2 * M / (H * N)) = -c * (eta ^ 2 * M ^ 2 / N) := by
        field_simp
      rw [he]
      nlinarith [hh]
    have hscalar : -nu * ((∑ i, weight (group i)) - M * H * bbar) ≤ 0 := by
      have hp := mul_nonneg hnu (sub_nonneg.mpr hbeta)
      nlinarith [hp]
    have hmax := mul_le_mul_of_nonneg_left
      (le_max_left (-c * eta ^ 2 * M / (H * N)) (-nu * (A * (1 - eta) - bbar)))
      (mul_nonneg hM hH.le)
    change -nu * ((∑ i, weight (group i)) - M * H * bbar) - c * Z + M * H * E ≤ _
    change _ ≤ M * H * (E + max (-c * eta ^ 2 * M / (H * N)) (-nu * (A * (1 - eta) - bbar)))
    nlinarith
  · have hl : (((Finset.univ : Finset ι).filter (fun i => weight (group i) ≤ A * H)).card : ℝ) ≤
        eta * (Finset.univ : Finset ι).card := by
      rw [← hmass]
      exact (le_of_not_ge hlow)
    have hwgt := Collision.sum_weight_ge_of_low_count_le (Finset.univ : Finset ι)
      (fun i => weight (group i)) (mul_nonneg hA hH.le) (fun i _ => hw _) hl
    have hwgt' : A * H * (1 - eta) * M ≤ ∑ i, weight (group i) := by
      simpa only [Finset.card_univ, M] using hwgt
    have hmul := mul_le_mul_of_nonneg_left hwgt' hnu
    have hscalar : -nu * ((∑ i, weight (group i)) - M * H * bbar) ≤
        M * H * (-nu * (A * (1 - eta) - bbar)) := by nlinarith [hmul]
    have hcollision : -c * Z ≤ 0 := by nlinarith [mul_nonneg hc hZ]
    have hmax := mul_le_mul_of_nonneg_left
      (le_max_right (-c * eta ^ 2 * M / (H * N)) (-nu * (A * (1 - eta) - bbar)))
      (mul_nonneg hM hH.le)
    change -nu * ((∑ i, weight (group i)) - M * H * bbar) - c * Z + M * H * E ≤ _
    change _ ≤ M * H * (E + max (-c * eta ^ 2 * M / (H * N)) (-nu * (A * (1 - eta) - bbar)))
    nlinarith

theorem translated_summand_bound
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (group : ι → κ) (weight : κ → ℝ) (scalar determinant : ℂ)
    {H A eta nu c N bbar Etr Ehol rho : ℝ}
    (hH : 0 < H) (hA : 0 ≤ A) (heta : 0 ≤ eta) (hnu : 0 ≤ nu)
    (hc : 0 ≤ c) (hN : 0 < N) (hw : ∀ a, 0 ≤ weight a)
    (hbeta : (Fintype.card ι : ℝ) * H * bbar ≤ ∑ i, weight (group i))
    (hcap : (((Finset.univ : Finset κ).filter (fun a => weight a ≤ A * H)).card : ℝ) ≤ N)
    (hscalar : ‖scalar‖ ≤ Real.exp
      (-nu * ((∑ i, weight (group i)) - (Fintype.card ι : ℝ) * H * bbar) +
        (Fintype.card ι : ℝ) * H * Etr))
    (hdet : ‖determinant‖ ≤ Real.exp
      (-c * (∑ a, (Collision.multiplicity Finset.univ group a : ℝ) ^ 2) +
        (Fintype.card ι : ℝ) * H * (Ehol + rho))) :
    ‖scalar * determinant‖ ≤ Real.exp ((Fintype.card ι : ℝ) * H *
      (Etr + Ehol + rho + max (-c * eta ^ 2 * (Fintype.card ι : ℝ) / (H * N))
        (-nu * (A * (1 - eta) - bbar)))) := by
  rw [norm_mul]
  apply (mul_le_mul hscalar hdet (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := two_alternative_exponent group weight hH hA heta hnu hc hN hw hbeta hcap
    (E := Etr + Ehol + rho)
  nlinarith [h]

theorem log_norm_sum_le {Ω : Type*} [Fintype Ω]
    (term : Ω → ℂ) (delta : ℂ) {M : ℕ} {H Q E : ℝ}
    (hM : 0 < M) (hH : 0 < H) (hQ : 0 < Q)
    (hcard : (Fintype.card Ω : ℝ) ≤ Q ^ M)
    (hexpansion : delta = ∑ x, term x) (hne : delta ≠ 0)
    (hterm : ∀ x, ‖term x‖ ≤ Real.exp ((M : ℝ) * H * E)) :
    Real.log ‖delta‖ / ((M : ℝ) * H) ≤ E + Real.log Q / H := by
  have hbound : ‖delta‖ ≤ Real.exp ((M : ℝ) * H * (E + Real.log Q / H)) := by
    calc
      _ = ‖∑ x, term x‖ := by rw [hexpansion]
      _ ≤ ∑ x, ‖term x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Ω, Real.exp ((M : ℝ) * H * E) := Finset.sum_le_sum fun x _ => hterm x
      _ = (Fintype.card Ω : ℝ) * Real.exp ((M : ℝ) * H * E) := by simp
      _ ≤ Q ^ M * Real.exp ((M : ℝ) * H * E) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = _ := by
        have he : Q ^ M = Real.exp ((M : ℝ) * Real.log Q) := by
          rw [Real.exp_nat_mul, Real.exp_log hQ]
        rw [he, ← Real.exp_add]
        congr 1
        field_simp
        ring
  have hlog := Real.log_le_log (norm_pos_iff.mpr hne) hbound
  rw [Real.log_exp] at hlog
  apply (div_le_iff₀ (mul_pos (by exact_mod_cast hM) hH)).mpr
  nlinarith [hlog]

end PiExponent.DeterminantAnalyticBound

end OAI


namespace OAI

open scoped BigOperators

namespace PiExponent.LogTailAnalytic

theorem eval_trunc_log (T : ℕ) (z : ℂ) :
    (PowerSeries.trunc T (PowerSeries.log ℂ)).eval z = Complex.logTaylor T z := by
  change (PowerSeries.trunc T (PowerSeries.log ℂ)).eval₂ (RingHom.id ℂ) z = _
  rw [PowerSeries.eval₂_trunc_eq_sum_range]
  unfold Complex.logTaylor
  apply Finset.sum_congr rfl
  intro n hn
  simp only [RingHom.id_apply, PowerSeries.coeff_log]
  by_cases h : n = 0
  · simp [h]
  · simp [h, map_div₀, map_pow]
    ring

theorem analyticAt_logTail (T : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (logTail T) z := by
  unfold logTail Complex.logTaylor
  apply AnalyticAt.sub
  · apply Finset.analyticAt_fun_sum
    intro n hn
    fun_prop
  · exact (analyticAt_const.add analyticAt_id).clog (Complex.mem_slitPlane_of_norm_lt_one hz)

 theorem norm_logTail_le (T : ℕ) (hT : 1 ≤ T) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖logTail T z‖ ≤ ‖z‖ ^ T * (1 - ‖z‖)⁻¹ / T := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  unfold logTail
  rw [norm_sub_rev]
  simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
    Complex.norm_log_sub_logTaylor_le n hz

theorem norm_logTail_le_one (T : ℕ) (hT : 1 ≤ T) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖logTail T z‖ ≤ 1 := by
  have hz1 : ‖z‖ < 1 := by linarith
  have hpow : ‖z‖ ^ T ≤ 1 / 2 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    rw [pow_succ]
    have hh : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
    nlinarith [norm_nonneg z]
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖z‖) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hT
  calc
    ‖logTail T z‖ ≤ ‖z‖ ^ T * (1 - ‖z‖)⁻¹ / T := norm_logTail_le T hT hz1
    _ ≤ (1 / 2 : ℝ) * 2 / T := by gcongr
    _ ≤ 1 := by rw [div_le_iff₀ (by positivity : (0 : ℝ) < T)]; nlinarith

theorem norm_prod_logTail_le_one {ι : Type*} (s : Finset ι) (T d : ι → ℕ)
    (hT : ∀ i ∈ s, 1 ≤ T i) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖∏ i ∈ s, logTail (T i) z ^ d i‖ ≤ 1 := by
  rw [norm_prod]
  apply Finset.prod_le_one
  · intro i hi
    positivity
  · intro i hi
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_logTail_le_one (T i) (hT i hi) hz)

theorem analyticAt_prod_logTail {ι : Type*} (s : Finset ι) (T d : ι → ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (fun t => ∏ i ∈ s, logTail (T i) t ^ d i) z := by
  apply Finset.analyticAt_fun_prod
  intro i hi
  exact (analyticAt_logTail (T i) hz).pow (d i)

theorem norm_rowTest_prod_logTail_le {ι : Type*} (s : Finset ι) (T d : ι → ℕ)
    (hT : ∀ i ∈ s, 1 ≤ T i) (k : ℕ) :
    ‖AnalyticCollision.rowTest k (fun z => ∏ i ∈ s, logTail (T i) z ^ d i)‖ ≤
      (2 : ℝ) ^ k := by
  have h := AnalyticCollision.norm_rowTest_le
    (f := fun z => ∏ i ∈ s, logTail (T i) z ^ d i) (D := 1) ?_ k
  · simpa only [mul_one] using h
  intro z hz
  apply norm_prod_logTail_le_one s T d hT
  exact (by simpa only [Metric.mem_sphere, dist_zero_right] using hz : ‖z‖ = 1 / 2).le

theorem hasSum_formal_log {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => PowerSeries.coeff n (PowerSeries.log ℂ) * z ^ n)
      (Complex.log (1 + z)) := by
  convert Complex.hasSum_taylorSeries_log hz using 1
  funext n
  by_cases hn : n = 0
  · simp [hn]
  · simp [PowerSeries.coeff_log, hn, map_div₀, map_pow]
    ring

theorem hasSum_trunc_log (T : ℕ) (z : ℂ) :
    HasSum (fun n => PowerSeries.coeff n
      (PowerSeries.trunc T (PowerSeries.log ℂ) : PowerSeries ℂ) * z ^ n)
      (Complex.logTaylor T z) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (s := Finset.range T)
    (f := fun n => PowerSeries.coeff n
      (PowerSeries.trunc T (PowerSeries.log ℂ) : PowerSeries ℂ) * z ^ n) ?_
  · convert h using 1
    rw [← eval_trunc_log]
    change (PowerSeries.trunc T (PowerSeries.log ℂ)).eval₂ (RingHom.id ℂ) z = _
    rw [PowerSeries.eval₂_trunc_eq_sum_range]
    apply Finset.sum_congr rfl
    intro n hn
    simp [PowerSeries.coeff_trunc, Finset.mem_range.mp hn]
  · intro n hn
    have hn' : ¬ n < T := by simpa only [Finset.mem_range] using hn
    simp [PowerSeries.coeff_trunc, hn']

theorem hasSum_formal_logTail (T : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => PowerSeries.coeff n
      (RowTranslation.tail T (PowerSeries.log ℂ)) * z ^ n) (logTail T z) := by
  convert (hasSum_trunc_log T z).sub (hasSum_formal_log hz) using 1 <;> first | rfl | (funext n; simp only [RowTranslation.tail, map_sub, sub_mul])

theorem hasSum_coeff_one (z : ℂ) :
    HasSum (fun n => PowerSeries.coeff n (1 : PowerSeries ℂ) * z ^ n) 1 := by
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  funext n
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]

 theorem hasSum_coeff_pow {f : PowerSeries ℂ} {x z : ℂ}
    (hf : HasSum (fun n => PowerSeries.coeff n f * z ^ n) x) (d : ℕ) :
    HasSum (fun n => PowerSeries.coeff n (f ^ d) * z ^ n) (x ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using hasSum_coeff_one z
  | succ d hd => simpa only [pow_succ] using hasSum_coeff_mul hd hf

theorem hasSum_formal_prod_logTail {ι : Type*} (s : Finset ι) (T d : ι → ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => PowerSeries.coeff n
      (∏ i ∈ s, RowTranslation.tail (T i) (PowerSeries.log ℂ) ^ d i) * z ^ n)
      (∏ i ∈ s, logTail (T i) z ^ d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using hasSum_coeff_one z
  | @insert i s hi hs =>
    simpa only [Finset.prod_insert hi] using
      hasSum_coeff_mul (hasSum_coeff_pow (hasSum_formal_logTail (T i) hz) (d i)) hs

theorem hasFPowerSeriesAt_prod_logTail {ι : Type*} (s : Finset ι) (T d : ι → ℕ) :
    HasFPowerSeriesAt (fun z => ∏ i ∈ s, logTail (T i) z ^ d i)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => PowerSeries.coeff n
          (∏ i ∈ s, RowTranslation.tail (T i) (PowerSeries.log ℂ) ^ d i))) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
  have hn : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  simpa only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul, mul_comm] using
    hasSum_formal_prod_logTail s T d hn

theorem rowTest_prod_logTail_eq_coeff {ι : Type*} (s : Finset ι) (T d : ι → ℕ) (k : ℕ) :
    AnalyticCollision.rowTest k (fun z => ∏ i ∈ s, logTail (T i) z ^ d i) =
      PowerSeries.coeff k (∏ i ∈ s, RowTranslation.tail (T i) (PowerSeries.log ℂ) ^ d i) := by
  have hd : DifferentiableOn ℂ (fun z => ∏ i ∈ s, logTail (T i) z ^ d i)
      (Metric.closedBall 0 (1 / 2)) := by
    intro z hz
    apply (analyticAt_prod_logTail s T d ?_).differentiableAt.differentiableWithinAt
    have hz' : ‖z‖ ≤ 1 / 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    linarith
  have hp := hd.hasFPowerSeriesOnBall (R := (1 / 2 : NNReal)) (by norm_num)
  have he := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries
    (hasFPowerSeriesAt_prod_logTail s T d)
  have hh := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p k (fun _ => 1)) he
  simpa only [AnalyticCollision.rowTest, FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    Finset.prod_const_one, one_smul, FormalMultilinearSeries.coeff_ofScalars,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hh

theorem norm_coeff_prod_formal_logTail_le {ι : Type*} (s : Finset ι) (T d : ι → ℕ)
    (hT : ∀ i ∈ s, 1 ≤ T i) (k : ℕ) :
    ‖PowerSeries.coeff k (∏ i ∈ s, RowTranslation.tail (T i) (PowerSeries.log ℂ) ^ d i)‖ ≤
      (2 : ℝ) ^ k := by
  rw [← rowTest_prod_logTail_eq_coeff]
  exact norm_rowTest_prod_logTail_le s T d hT k

end PiExponent.LogTailAnalytic

end OAI


namespace OAI

namespace PiExponent.MatrixTranslationBounds

open scoped BigOperators
open RowTranslation

theorem error_power_product_le {σ : Type*} [Fintype σ]
    (ε : σ → ℂ) (e : σ → ℕ) (w : σ → ℝ) (C ν : ℝ)
    (hε : ∀ i, ‖ε i‖ ≤ Real.exp (C - ν * w i)) :
    (∏ i, ‖ε i‖ ^ e i) ≤ Real.exp (∑ i, (e i : ℝ) * (C - ν * w i)) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod (fun i hi => by positivity)
  intro i hi
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hε i) _

theorem norm_rowScalar_exp_basic {σ : Type*} [Fintype σ] [DecidableEq σ]
    (ε : σ → ℂ) (T : σ → ℕ) (β a : σ →₀ ℕ)
    (d : ∀ i, Fin (a i - β i + 1)) (k : ℕ) (w : σ → ℝ) (C ν : ℝ)
    (hT : ∀ i, 1 ≤ T i) (hε : ∀ i, ‖ε i‖ ≤ Real.exp (C - ν * w i)) :
    ‖rowScalar ε (fun i => tail (T i) (PowerSeries.log ℂ)) β a d k‖ ≤
      Real.exp ((∑ i, a i : ℕ) * Real.log 4 +
        (∑ i, ((a i - β i - d i : ℕ) : ℝ) * (C - ν * w i)) +
          (k : ℝ) * Real.log 2) := by
  have hτ := LogTailAnalytic.norm_coeff_prod_formal_logTail_le Finset.univ T
    (fun i => (d i : ℕ)) (fun i hi => hT i) k
  apply (norm_rowScalar_le ε _ β a d k ((2 : ℝ) ^ k) hτ).trans
  calc
    _ ≤ (4 : ℝ) ^ (∑ i, a i) *
        Real.exp (∑ i, ((a i - β i - d i : ℕ) : ℝ) * (C - ν * w i)) * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (error_power_product_le ε _ w C ν hε) (by positivity))
        (by positivity)
    _ = _ := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem sum_exponents_le {σ : Type*} [Fintype σ] (w : σ → ℝ) (a : σ → ℕ)
    (H ws : ℝ) (hws : 0 < ws) (hw : ∀ i, ws ≤ w i) (ha : weight w a ≤ H) :
    ((∑ i, a i : ℕ) : ℝ) ≤ H / ws := by
  apply (le_div_iff₀ hws).2
  calc
    ((∑ i, a i : ℕ) : ℝ) * ws = ∑ i, ws * (a i : ℝ) := by
      simp only [Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring_nf
    _ ≤ weight w a := Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (hw i) (Nat.cast_nonneg _))
    _ ≤ H := ha

theorem residual_exponent_identity {σ : Type*} [Fintype σ]
    (a β : σ →₀ ℕ) (d : ∀ i, Fin (a i - β i + 1)) (w : σ → ℝ) (C ν : ℝ) :
    (∑ i, ((a i - β i - d i : ℕ) : ℝ) * (C - ν * w i)) =
      C * ((∑ i, (a i - β i - d i) : ℕ) : ℝ) -
        ν * weight w (fun i => a i - β i) + ν * weight w (fun i => (d i : ℕ)) := by
  simp only [weight, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_sub (Nat.le_of_lt_succ (d i).isLt)]
  ring_nf

theorem norm_rowScalar_exp_weighted {σ : Type*} [Fintype σ] [DecidableEq σ]
    (ε : σ → ℂ) (T : σ → ℕ) (β a : σ →₀ ℕ)
    (d : ∀ i, Fin (a i - β i + 1)) (k : ℕ) (w : σ → ℝ)
    (C ν H ws v F : ℝ) (hC : 0 ≤ C) (hν : 0 ≤ ν)
    (hws : 0 < ws) (hv : 0 < v) (hF : 0 < F)
    (hw : ∀ i, ws ≤ w i) (ha : weight w (fun i => a i) ≤ H)
    (hk : (k : ℝ) ≤ H / v) (hT : ∀ i, 1 ≤ T i)
    (hTw : ∀ i, F * w i ≤ v * T i)
    (hε : ∀ i, ‖ε i‖ ≤ Real.exp (C - ν * w i)) :
    ‖rowScalar ε (fun i => tail (T i) (PowerSeries.log ℂ)) β a d k‖ ≤
      Real.exp (-ν * weight w (fun i => a i - β i) +
        H * (ν / F + Real.log 2 / v + (Real.log 4 + C) / ws)) := by
  by_cases hz : PowerSeries.coeff k (∏ i, tail (T i) (PowerSeries.log ℂ) ^ (d i : ℕ)) = 0
  · simp [rowScalar, hz, Real.exp_nonneg]
  have hbudget : weight w (fun i => (d i : ℕ)) ≤ H / F := by
    have hb := tail_weight_budget Finset.univ T (fun i => (d i : ℕ))
      (fun _ => PowerSeries.log ℂ) k w v F hv.le hF (fun i hi => hTw i) hz
    have hkv : v * (k : ℝ) ≤ H := by nlinarith [(le_div_iff₀ hv).mp hk]
    have hb' : weight w (fun i => (d i : ℕ)) ≤ v * k / F := by
      simpa [weight, mul_comm] using hb
    exact hb'.trans (div_le_div_of_nonneg_right hkv hF.le)
  have hsize := sum_exponents_le w (fun i => a i) H ws hws hw ha
  have hcount : ((∑ i, (a i - β i - d i) : ℕ) : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_le_sum (fun i hi => (Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  apply (norm_rowScalar_exp_basic ε T β a d k w C ν hT hε).trans
  apply Real.exp_le_exp.mpr
  rw [residual_exponent_identity]
  calc
    _ ≤ (Real.log 4 + C) * ((∑ i, a i : ℕ) : ℝ) -
        ν * weight w (fun i => a i - β i) + ν * (H / F) + (H / v) * Real.log 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hcount hC,
        mul_le_mul_of_nonneg_left hbudget hν,
        mul_le_mul_of_nonneg_right hk hlog2]
    _ ≤ (Real.log 4 + C) * (H / ws) -
        ν * weight w (fun i => a i - β i) + ν * (H / F) + (H / v) * Real.log 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hsize (add_nonneg hlog4 hC)]
    _ = _ := by ring_nf

theorem weight_sub_le_weight_tsub {σ : Type*} [Fintype σ]
    (w : σ → ℝ) (a β : σ → ℕ) (hw : ∀ i, 0 ≤ w i) :
    weight w a - weight w β ≤ weight w (fun i => a i - β i) := by
  simp only [weight, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  by_cases h : β i ≤ a i
  · rw [Nat.cast_sub h]
  · have hle : a i ≤ β i := by omega
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast hle)

theorem norm_rowScalar_exp_weight_difference {σ : Type*} [Fintype σ] [DecidableEq σ]
    (ε : σ → ℂ) (T : σ → ℕ) (β a : σ →₀ ℕ)
    (d : ∀ i, Fin (a i - β i + 1)) (k : ℕ) (w : σ → ℝ)
    (C ν H ws v F : ℝ) (hC : 0 ≤ C) (hν : 0 ≤ ν)
    (hws : 0 < ws) (hv : 0 < v) (hF : 0 < F)
    (hw : ∀ i, ws ≤ w i) (ha : weight w (fun i => a i) ≤ H)
    (hk : (k : ℝ) ≤ H / v) (hT : ∀ i, 1 ≤ T i)
    (hTw : ∀ i, F * w i ≤ v * T i)
    (hε : ∀ i, ‖ε i‖ ≤ Real.exp (C - ν * w i)) :
    ‖rowScalar ε (fun i => tail (T i) (PowerSeries.log ℂ)) β a d k‖ ≤
      Real.exp (-ν * (weight w (fun i => a i) - weight w (fun i => β i)) +
        H * (ν / F + Real.log 2 / v + (Real.log 4 + C) / ws)) := by
  apply (norm_rowScalar_exp_weighted ε T β a d k w C ν H ws v F
    hC hν hws hv hF hw ha hk hT hTw hε).trans
  apply Real.exp_le_exp.mpr
  have h := weight_sub_le_weight_tsub w (fun i => a i) (fun i => β i)
    (fun i => hws.le.trans (hw i))
  nlinarith [mul_le_mul_of_nonneg_left h hν]

theorem actual_error_exp {σ : Type*} (p : σ → ℤ) (q : σ → ℕ)
    (j K : ℕ) (ν : ℝ) (hK : 1 ≤ K) (hj : j ≤ K) (hν : 0 ≤ ν)
    (hq : ∀ i, 1 ≤ q i)
    (happrox : ∀ i, |Real.pi - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-ν)) :
    ∀ i, ‖(j : ℂ) * (approximatePeriod (p i) (q i) - logarithmicPeriod)‖ ≤
      Real.exp ((Real.log (2 * (K : ℝ)) + ν) - ν * (⌈Real.log (q i)⌉₊ : ℝ)) := by
  intro i
  have h := norm_center_error_exp ν hν (hq i) hj (happrox i)
  have hKpos : (0 : ℝ) < 2 * K := by exact_mod_cast (by omega : 0 < 2 * K)
  convert h using 1
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hKpos]
  congr 1
  ring_nf

theorem truncationOrder_pos {F v w : ℝ} (hF : 0 < F) (hv : 0 < v) (hw : 0 < w) :
    1 ≤ truncationOrder F v w := by
  exact Nat.ceil_pos.mpr (div_pos (mul_pos hF hw) hv)

theorem truncationOrder_budget {F v w : ℝ} (hv : 0 < v) :
    F * w ≤ v * truncationOrder F v w := by
  have h := Nat.le_ceil (F * w / v)
  have h' := (div_le_iff₀ hv).mp h
  simpa [truncationOrder, mul_comm] using h'

end PiExponent.MatrixTranslationBounds

end OAI


/-!
# Interpolation, simplex estimates, analytic estimate and parameters in the paper

The analytic proof adapts `OAI.PiExponent.LiteralAnalytic` from the openai/math
repository at commit 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache 2.0).
It applies to each finite tuple of approximations before any geometric or
arithmetic parameter selection.
-/

open scoped BigOperators Topology
open Filter OAI OAI.PiExponent
open PiNormality.RestrictedComparison (collisionConstant)

namespace PiNormality.PaperAnalysis

namespace AnalyticData

variable {nu : ℝ} (d : AnalyticData nu)

end AnalyticData

theorem fixedWeights_pos {nu : ℝ} (d : AnalyticData nu) (i : Fin d.m) :
    0 < fixedWeights d i := by
  change 0 < MatrixArithmetic.logWeights d.q i
  exact MatrixArithmetic.ceil_log_weight_pos (d.q_two_le i)

theorem fixedWeights_lower {nu : ℝ} (d : AnalyticData nu) (i : Fin d.m) :
    d.wstar ≤ fixedWeights d i := by
  change d.wstar ≤ MatrixArithmetic.logWeights d.q i
  exact d.wstar_lower i

theorem rowOrder_le {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (r : Row d H) :
    (r.2.1 0 : ℝ) ≤ H / (d.v0 : ℝ) := by
  have hr := InterpolationMatrix.row_weight_lt d.v0_pos d.theta_pos (fixedWeights_pos d) r
  have hs : 0 ≤ (∑ i, fixedWeights d i * (r.2.1 i.succ : ℝ)) / (d.theta : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (fixedWeights_pos d i).le (Nat.cast_nonneg _))
      d.theta_pos.le
  apply (le_div_iff₀ d.v0_pos).mpr
  nlinarith

theorem indexWeight_nonneg {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (a : Transverse d H) :
    0 ≤ indexWeight d a := by
  unfold indexWeight MatrixTranslationBounds.weight
  exact Finset.sum_nonneg fun i _ => mul_nonneg (fixedWeights_pos d i).le (Nat.cast_nonneg _)

theorem indexWeight_le {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (a : Transverse d H) :
    indexWeight d a ≤ H :=
  (MatrixTranslation.mem_transverseIndices (fixedWeights d) H (fixedWeights_pos d) a.1).mp a.2

theorem norm_choiceScalar_le {nu : ℝ} (d : AnalyticData nu) (hnu : 0 ≤ nu)
    {H : ℝ} (r : Row d H) (t : RowChoice d H r) :
    ‖choiceScalar d r t‖ ≤ Real.exp
      (-nu * (indexWeight d t.1 - rowWeight d r) + H * d.translationError) := by
  have hK : (1 : ℝ) ≤ d.K := by exact_mod_cast d.K_pos
  have hC : 0 ≤ Real.log (2 * (d.K : ℝ)) + nu :=
    add_nonneg (Real.log_nonneg (by linarith)) hnu
  have hk : ((t.2.2 : ℕ) : ℝ) ≤ H / (d.v0 : ℝ) := by
    apply le_trans _ (rowOrder_le d r)
    exact_mod_cast Nat.le_of_lt_succ t.2.2.isLt
  have hT : ∀ i, 1 ≤ MatrixArithmetic.truncationOrders d.q d.F0 d.v0 i :=
    fun i => MatrixTranslationBounds.truncationOrder_pos d.F0_pos d.v0_pos (fixedWeights_pos d i)
  have hTw : ∀ i, d.F0 * fixedWeights d i ≤
      (d.v0 : ℝ) * MatrixArithmetic.truncationOrders d.q d.F0 d.v0 i :=
    fun _ => MatrixTranslationBounds.truncationOrder_budget d.v0_pos
  have heps := MatrixTranslationBounds.actual_error_exp d.p d.q
    r.1.val d.K nu d.K_pos r.1.isLt.le hnu
    (fun i => le_trans (by decide : 1 ≤ 2) (d.q_two_le i))
    (fun i => d.approximations i)
  have hb := MatrixTranslationBounds.norm_rowScalar_exp_weight_difference
    (fun i => (r.1.val : ℂ) *
      (MatrixArithmetic.rationalCenters d.p d.q i - logarithmicPeriod))
    (MatrixArithmetic.truncationOrders d.q d.F0 d.v0)
    (beta d r) t.1.1 t.2.1 t.2.2 (fixedWeights d)
    (Real.log (2 * (d.K : ℝ)) + nu) nu H d.wstar d.v0 d.F0
    hC hnu d.wstar_pos d.v0_pos d.F0_pos (fixedWeights_lower d) (indexWeight_le d t.1)
    hk hT hTw heps
  simpa only [choiceScalar, indexWeight, rowWeight, AnalyticData.translationError, add_assoc]
    using hb

theorem rowWeight_le_indexWeight_of_ne_zero {nu : ℝ} (d : AnalyticData nu)
    {H : ℝ} (r : Row d H) (t : RowChoice d H r) (ht : choiceScalar d r t ≠ 0) :
    rowWeight d r ≤ indexWeight d t.1 := by
  have h := RowTranslation.rowScalar_ne_zero_le _ _ _ _ _ _ ht
  unfold rowWeight indexWeight MatrixTranslationBounds.weight
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast h i)
    (fixedWeights_pos d i).le

theorem actualRowCount_pos {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (hH : 0 < H) :
    0 < actualRowCount d H :=
  MatrixArithmetic.actual_row_card_pos (lt_of_lt_of_le Nat.zero_lt_one d.K_pos) d.v0_pos d.theta_pos hH
    (fixedWeights_pos d)

theorem sum_rowWeight_eq {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (hH : 0 < H) :
    (∑ r : Row d H, rowWeight d r) = (actualRowCount d H : ℝ) * H * actualMean d H := by
  have hM : (actualRowCount d H : ℝ) ≠ 0 := by exact_mod_cast (actualRowCount_pos d hH).ne'
  unfold actualMean MatrixArithmetic.meanRowWeight
  change (∑ r : Row d H, rowWeight d r) = (actualRowCount d H : ℝ) * H *
    (MatrixArithmetic.rowWeightedSum d.K d.v0 d.theta d.q H /
      ((actualRowCount d H : ℝ) * H))
  rw [mul_div_cancel₀ _ (mul_ne_zero hM hH.ne')]
  unfold MatrixArithmetic.rowWeightedSum rowWeight MatrixTranslationBounds.weight beta fixedWeights
  simp only [InterpolationMatrix.exponentVector_apply, mul_comm]

theorem low_transverse_capacity {nu : ℝ} (d : AnalyticData nu) (H : ℝ) :
    (((Finset.univ : Finset (Transverse d H)).filter
      (fun A => indexWeight d A ≤ (d.A : ℝ) * H)).card : ℝ) ≤ lowIndexCount d H := by
  classical
  let f : {A : Transverse d H // indexWeight d A ≤ (d.A : ℝ) * H} →
      ↥(MatrixTranslation.transverseIndices (fixedWeights d) ((d.A : ℝ) * H)) :=
    fun A => ⟨A.1.1, (MatrixTranslation.mem_transverseIndices _ _ (fixedWeights_pos d) _).mpr A.2⟩
  have hinj : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    apply Subtype.ext
    have hh := congrArg Subtype.val h
    simpa only [f] using hh
  have hh := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_subtype] at hh
  have hc : Fintype.card ↥(MatrixTranslation.transverseIndices (fixedWeights d)
      ((d.A : ℝ) * H)) = lowIndexCount d H := by
    simp only [Fintype.card_coe, MatrixTranslation.card_transverseIndices]
    rfl
  rw [hc] at hh
  exact_mod_cast hh

theorem lowIndexCount_pos {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (hH : 0 < H) :
    0 < lowIndexCount d H := by
  apply Finset.card_pos.mpr
  refine ⟨fun _ => 0, ?_⟩
  apply (mem_realWeightedSimplex (fixedWeights_pos d)).mpr
  simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero]
  exact mul_nonneg d.A_pos.le hH.le

theorem norm_scalar_product_le {nu : ℝ} (d : AnalyticData nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (f : ChoiceFamily d H) :
    ‖∏ r, choiceScalar d r (f r)‖ ≤ Real.exp
      (-nu * ((∑ r, indexWeight d (f r).1) - (actualRowCount d H : ℝ) * H * actualMean d H) +
        (actualRowCount d H : ℝ) * H * d.translationError) := by
  rw [norm_prod]
  apply (Finset.prod_le_prod (fun r _ => norm_nonneg _) (fun r _ => norm_choiceScalar_le d hnu r (f r))).trans
  rw [← Real.exp_sum]
  apply le_of_eq
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_rowWeight_eq d hH]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, actualRowCount]
  ring_nf

theorem norm_choiceMatrix_le {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (hH : 0 < H)
    (selection : Row d H → Column d H) (f : ChoiceFamily d H) :
    ‖(choiceMatrix d selection f).det‖ ≤ Real.exp
      (-(Real.log 2 / 4) * (∑ A : Transverse d H,
        (Collision.multiplicity Finset.univ (fun r => (f r).1) A : ℝ) ^ 2) +
        (actualRowCount d H : ℝ) * H *
          (d.holomorphicError + Collision.collisionRemainder (actualRowCount d H) H)) := by
  have horders : ((∑ r : Row d H, (r.2.1 0 - ((f r).2.2 : ℕ)) : ℕ) : ℝ) ≤
      (Fintype.card (Row d H) : ℝ) * H / (d.v0 : ℝ) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ r : Row d H, H / (d.v0 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        exact le_trans (by exact_mod_cast Nat.sub_le (r.2.1 0) ((f r).2.2 : ℕ)) (rowOrder_le d r)
      _ = _ := by simp; ring_nf
  have hb := formal_period_collision_bound (fun r => (f r).1) (fun A : Transverse d H => A.1)
    (fun r => r.1.val) (fun r => r.2.1 0 - ((f r).2.2 : ℕ))
    (fun c => (selection c).1 0) (fun c i => (selection c).1 i.succ) (fixedWeights d)
    (lt_of_lt_of_le Nat.zero_lt_one d.K_pos) hH d.w0_pos d.wstar_pos (fixedWeights_lower d)
    (fun r => r.1.isLt)
    (fun c => InterpolationMatrix.column_weight_le d.w0_pos (fixedWeights_pos d) (selection c)) horders
  convert! hb using 1

theorem norm_actual_summand_le {nu : ℝ} (d : AnalyticData nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (selection : Row d H → Column d H) (f : ChoiceFamily d H) :
    ‖(∏ r, choiceScalar d r (f r)) * (choiceMatrix d selection f).det‖ ≤
    Real.exp ((actualRowCount d H : ℝ) * H *
      (d.analyticError + Collision.collisionRemainder (actualRowCount d H) H +
        max (-collisionRate d H)
          (-nu * ((d.A : ℝ) * (1 - d.eta) - actualMean d H)))) := by
  classical
  by_cases hs : (∏ r, choiceScalar d r (f r)) = 0
  · simp [hs, Real.exp_nonneg]
  have hmono : (actualRowCount d H : ℝ) * H * actualMean d H ≤ ∑ r, indexWeight d (f r).1 := by
    rw [← sum_rowWeight_eq d hH]
    apply Finset.sum_le_sum
    intro r _
    apply rowWeight_le_indexWeight_of_ne_zero d r (f r)
    exact Finset.prod_ne_zero_iff.mp hs r (Finset.mem_univ r)
  have hb := DeterminantAnalyticBound.translated_summand_bound
    (fun r => (f r).1) (fun A : Transverse d H => indexWeight d A)
    (∏ r, choiceScalar d r (f r)) (choiceMatrix d selection f).det
    hH d.A_pos.le d.eta_pos.le hnu PiNormality.RestrictedComparison.collisionConstant_pos.le
    (by exact_mod_cast lowIndexCount_pos d hH)
    (indexWeight_nonneg d) hmono (low_transverse_capacity d H)
    (norm_scalar_product_le d hnu hH f) (norm_choiceMatrix_le d hH selection f)
  convert! hb using 1
  congr 1
  unfold AnalyticData.analyticError collisionRate collisionConstant actualRowCount
  ring_nf

theorem actual_minor_expansion {nu : ℝ} (d : AnalyticData nu) {H : ℝ}
    (selection : Row d H → Column d H) :
    (actualMinor d H selection).det =
      ∑ f : ChoiceFamily d H, (∏ r, choiceScalar d r (f r)) * (choiceMatrix d selection f).det := by
  classical
  have hp : ∀ r c : Row d H,
      (MatrixTranslation.periodMonomial r.1.val logarithmicPeriod
        ((selection c).1 0) (fun i => (selection c).1 i.succ)).support ⊆
        MatrixTranslation.transverseIndices (fixedWeights d) H := by
    intro r c
    apply MatrixTranslation.periodMonomial_support_subset _ _ _ _ _ _ (fixedWeights_pos d)
    have hc := InterpolationMatrix.column_weight_le d.w0_pos (fixedWeights_pos d) (selection c)
    have hz : 0 ≤ (d.w0 : ℝ) * ((selection c).1 0 : ℝ) :=
      mul_nonneg d.w0_pos.le (Nat.cast_nonneg _)
    linarith
  have he := MatrixTranslation.det_matrix_translation
    (MatrixArithmetic.rationalCenters d.p d.q)
    (MatrixArithmetic.truncationOrders d.q d.F0 d.v0)
    (fun r : Row d H => r.1.val) (fun r => r.2.1 0) logarithmicPeriod
    (fun r i => r.2.1 i.succ) (fun c => (selection c).1 0)
    (fun c i => (selection c).1 i.succ) (MatrixTranslation.transverseIndices (fixedWeights d) H) hp
  convert! he using 1

theorem card_choiceFamily_le {nu : ℝ} (d : AnalyticData nu) (H : ℝ) :
    Fintype.card (ChoiceFamily d H) ≤ translationTermCount d.m d.v0 H ^ actualRowCount d H := by
  classical
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _r : Row d H, translationTermCount d.m d.v0 H := by
      apply Finset.prod_le_prod'
      intro r _
      exact MatrixTranslation.row_term_count (fixedWeights d) H d.v0
        (fun i => by change 1 ≤ (⌈Real.log (d.q i:ℝ)⌉₊:ℝ)
                     exact_mod_cast (show 1 ≤ ⌈Real.log (d.q i : ℝ)⌉₊ from by
                       have h : 0 < ⌈Real.log (d.q i:ℝ)⌉₊ := by
                         exact_mod_cast MatrixArithmetic.ceil_log_weight_pos (d.q_two_le i)
                       omega))
        (beta d r) (r.2.1 0) (rowOrder_le d r)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, actualRowCount]

theorem _root_.PiBaseBProof.PiNormality_PaperAnalysis_actual_minor_analytic_bound {nu : ℝ} (d : AnalyticData nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (selection : Row d H → Column d H)
    (hne : (actualMinor d H selection).det ≠ 0) :
    Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H) ≤
      d.analyticError + analyticRemainder d H +
        max (-collisionRate d H)
          (-nu * ((d.A : ℝ) * (1 - d.eta) - actualMean d H)) := by
  have hQ : (0 : ℝ) < translationTermCount d.m d.v0 H := by
    unfold translationTermCount
    positivity
  have hc : (Fintype.card (ChoiceFamily d H) : ℝ) ≤
      (translationTermCount d.m d.v0 H : ℝ) ^ actualRowCount d H := by
    exact_mod_cast card_choiceFamily_le d H
  have hb := DeterminantAnalyticBound.log_norm_sum_le
    (fun f : ChoiceFamily d H => (∏ r, choiceScalar d r (f r)) * (choiceMatrix d selection f).det)
    (actualMinor d H selection).det (actualRowCount_pos d hH) hH hQ hc
    (actual_minor_expansion d selection) hne (norm_actual_summand_le d hnu hH selection)
  convert! hb using 1
  unfold analyticRemainder
  ring

end PiNormality.PaperAnalysis

theorem solution : type_of% @PiBaseBProof.PiNormality_PaperAnalysis_actual_minor_analytic_bound := @PiBaseBProof.PiNormality_PaperAnalysis_actual_minor_analytic_bound
