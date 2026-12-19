-- Prove2me | solution 1 for KalaiVempala.Multiplicative.expected_sup_norm_laplace
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T01:41:54.669529+00:00
-- url     : https://prove2.me/submissions/8f112d14-ffe2-4f56-8785-40ccdbc35c43

import Mathlib
import Definitions.hex_71.hex_db.Def_OracleRO_ApproxFPL_FPL
import Definitions.hex_f4.hex_88.Def_KalaiVempala_Multiplicative_Setting

set_option autoImplicit false
open MeasureTheory Set

namespace KVL

lemma integrable_comp_abs' (f : ℝ → ℝ) (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun x => f |x|) := by
  have h0 : IntegrableOn (fun x => f |x|) (Ioi 0) :=
    (integrableOn_congr_fun (fun x hx => by simp [abs_of_pos (show (0:ℝ) < x from hx)]) measurableSet_Ioi).2 hf
  have int_Iic : IntegrableOn (fun x ↦ f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h0
  have := int_Iic.union h0
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma intA (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn (fun s : ℝ => ε / 2 * Real.exp (-(ε * s))) (Ioi 0) := by
  have := (integrableOn_exp_mul_Ioi (a := -ε) (by linarith) 0)
  have h2 : IntegrableOn (fun s : ℝ => ε / 2 * Real.exp (-ε * s)) (Ioi 0) := this.const_mul (ε/2)
  exact h2.congr_fun (fun s _ => by simp only [neg_mul]) measurableSet_Ioi

lemma valA (ε : ℝ) (hε : 0 < ε) : ∫ t : ℝ, ε / 2 * Real.exp (-(ε * |t|)) = 1 := by
  have := integral_comp_abs (f := fun s : ℝ => ε / 2 * Real.exp (-(ε * s)))
  rw [this, integral_const_mul]
  have h := integral_exp_mul_Ioi (a := -ε) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at h
  simp only [neg_mul] at h
  rw [h]; field_simp

/-- shifted kernel -/
noncomputable def kk (ε : ℝ) (u : ℝ) : ℝ := (Ioi (0:ℝ)).indicator (fun u => u * Real.exp (-(ε * u))) u

lemma kk_int (ε : ℝ) (hε : 0 < ε) : Integrable (kk ε) := by
  unfold kk
  rw [integrable_indicator_iff measurableSet_Ioi]
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := ε) (by norm_num) (by norm_num) hε
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [neg_mul]

lemma kk_val (ε : ℝ) (hε : 0 < ε) : ∫ u, kk ε u = 1 / ε ^ 2 := by
  unfold kk
  rw [integral_indicator measurableSet_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := ε) (by norm_num) hε
  norm_num [Real.Gamma_two] at h
  simpa using h

lemma ptw (ε τ s : ℝ) : Real.exp (-(ε * s)) * max (s - τ) 0 = Real.exp (-(ε * τ)) * kk ε (s - τ) := by
  unfold kk
  by_cases h : 0 < s - τ
  · rw [indicator_of_mem (show s - τ ∈ Ioi (0:ℝ) from h), max_eq_left h.le]
    have : Real.exp (-(ε * s)) = Real.exp (-(ε * τ)) * Real.exp (-(ε * (s - τ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  · rw [indicator_of_notMem (show s - τ ∉ Ioi (0:ℝ) from h), max_eq_right (not_lt.1 h)]; simp

lemma valB (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    ∫ t : ℝ, ε / 2 * Real.exp (-(ε * |t|)) * max (|t| - τ) 0 = Real.exp (-(ε * τ)) / ε := by
  have := integral_comp_abs (f := fun s : ℝ => ε / 2 * Real.exp (-(ε * s)) * max (s - τ) 0)
  rw [this]
  have e1 : ∀ s : ℝ, ε / 2 * Real.exp (-(ε * s)) * max (s - τ) 0
      = ε / 2 * Real.exp (-(ε * τ)) * kk ε (s - τ) := by
    intro s; rw [mul_assoc, ptw]; ring
  simp_rw [e1]
  rw [integral_const_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [integral_sub_right_eq_self (fun s => kk ε s) τ, kk_val ε hε]
    field_simp
  · intro s hs
    have : ¬ (0 < s) := hs
    have : kk ε (s - τ) = 0 := by
      unfold kk; apply indicator_of_notMem; intro h; simp at h <;> linarith [not_lt.1 this]
    rw [this]

lemma intB (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    Integrable (fun t : ℝ => ε / 2 * Real.exp (-(ε * |t|)) * max (|t| - τ) 0) := by
  apply integrable_comp_abs' (fun s : ℝ => ε / 2 * Real.exp (-(ε * s)) * max (s - τ) 0)
  have e1 : ∀ s : ℝ, ε / 2 * Real.exp (-(ε * s)) * max (s - τ) 0
      = ε / 2 * Real.exp (-(ε * τ)) * kk ε (s - τ) := by
    intro s; rw [mul_assoc, ptw]; ring
  simp_rw [e1]
  exact (((kk_int ε hε).comp_sub_right τ).const_mul _).integrableOn

end KVL

namespace KVL

noncomputable def gg (ε : ℝ) (t : ℝ) : ℝ := ε / 2 * Real.exp (-(ε * |t|))

lemma gg_nonneg (ε t : ℝ) (hε : 0 < ε) : 0 ≤ gg ε t := by unfold gg; positivity

lemma gg_int (ε : ℝ) (hε : 0 < ε) : Integrable (gg ε) := by
  have := integrable_comp_abs' (fun s : ℝ => ε / 2 * Real.exp (-(ε * s))) (intA ε hε)
  exact this

lemma gg_val (ε : ℝ) (hε : 0 < ε) : ∫ t, gg ε t = 1 := valA ε hε

lemma wprod (n : ℕ) (ε : ℝ) (x : Fin n → ℝ) :
    (ε / 2) ^ n * Real.exp (-(ε * ∑ i, |x i|)) = ∏ i, gg ε (x i) := by
  unfold gg
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]

noncomputable def ff (ε τ : ℝ) {n : ℕ} (i j : Fin n) (t : ℝ) : ℝ :=
  gg ε t * (if j = i then max (|t| - τ) 0 else 1)

lemma ff_int {n : ℕ} (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 ≤ τ) (i j : Fin n) :
    Integrable (ff ε τ i j) := by
  unfold ff
  by_cases h : j = i
  · simp only [h, if_true]
    exact intB ε τ hε hτ
  · simp only [h, if_false, mul_one]
    exact gg_int ε hε

lemma ff_val {n : ℕ} (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 ≤ τ) (i j : Fin n) :
    ∫ t, ff ε τ i j t = if j = i then Real.exp (-(ε * τ)) / ε else 1 := by
  unfold ff
  by_cases h : j = i
  · simp only [h, if_true]
    exact valB ε τ hε hτ
  · simp only [h, if_false, mul_one]
    exact gg_val ε hε

lemma prod_ff {n : ℕ} (ε τ : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    ∏ j, ff ε τ i j (x j) = (∏ j, gg ε (x j)) * max (|x i| - τ) 0 := by
  unfold ff
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun j => max (|x j| - τ) 0)]
  simp

lemma W_int {n : ℕ} (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x : Fin n → ℝ => ∏ j, gg ε (x j)) := by
  have := Integrable.fintype_prod (f := fun (_ : Fin n) => gg ε) (μ := fun _ => volume)
    (fun _ => gg_int ε hε)
  simpa [volume_pi] using this

lemma W_val {n : ℕ} (ε : ℝ) (hε : 0 < ε) :
    ∫ x : Fin n → ℝ, ∏ j, gg ε (x j) = 1 := by
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin n => gg ε)]
  simp [gg_val ε hε]

lemma H_int {n : ℕ} (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 ≤ τ) (i : Fin n) :
    Integrable (fun x : Fin n → ℝ => (∏ j, gg ε (x j)) * max (|x i| - τ) 0) := by
  have := Integrable.fintype_prod (f := fun j : Fin n => ff ε τ i j) (μ := fun _ => volume)
    (fun j => ff_int ε τ hε hτ i j)
  simp_rw [prod_ff] at this
  simpa [volume_pi] using this

lemma H_val {n : ℕ} (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 ≤ τ) (i : Fin n) :
    ∫ x : Fin n → ℝ, (∏ j, gg ε (x j)) * max (|x i| - τ) 0 = Real.exp (-(ε * τ)) / ε := by
  simp_rw [← prod_ff ε τ i]
  rw [integral_fintype_prod_volume_eq_prod (fun j : Fin n => ff ε τ i j)]
  simp_rw [ff_val ε τ hε hτ i]
  rw [Finset.prod_ite_eq' Finset.univ i (fun _ => Real.exp (-(ε * τ)) / ε)]
  simp

lemma ptw_norm {n : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (x : Fin n → ℝ) :
    ‖x‖ ≤ τ + ∑ i, max (|x i| - τ) 0 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  have h1 : max (|x i| - τ) 0 ≤ ∑ j, max (|x j| - τ) 0 :=
    Finset.single_le_sum (f := fun j => max (|x j| - τ) 0) (fun j _ => le_max_right _ _)
      (Finset.mem_univ i)
  have h2 : |x i| - τ ≤ max (|x i| - τ) 0 := le_max_left _ _
  linarith

end KVL

open MeasureTheory OracleRO.ApproxFPL
namespace KalaiVempala.Multiplicative

theorem main (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∫ p, ‖p‖ ∂(laplaceLaw n ε) ≤ (1 + Real.log n) / ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [norm_of_subsingleton, integral_const, smul_zero]
    simp
    positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set τ : ℝ := Real.log n / ε with hτdef
  have hτ : 0 ≤ τ := div_nonneg (Real.log_nonneg hn1) hε.le
  have hexp : Real.exp (-(ε * τ)) = (n:ℝ)⁻¹ := by
    rw [hτdef, mul_div_cancel₀ _ hε.ne', Real.exp_neg, Real.exp_log (by linarith)]
  unfold laplaceLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hw : ∀ x : Fin n → ℝ, (ENNReal.ofReal ((ε / 2) ^ n * Real.exp (-(ε * ∑ i, |x i|)))).toReal
      = ∏ i, KVL.gg ε (x i) := by
    intro x
    rw [ENNReal.toReal_ofReal (by positivity), KVL.wprod]
  simp_rw [hw, smul_eq_mul]
  have hR : Integrable (fun x : Fin n → ℝ =>
      τ * (∏ j, KVL.gg ε (x j)) + ∑ i, (∏ j, KVL.gg ε (x j)) * max (|x i| - τ) 0) := by
    refine Integrable.add ((KVL.W_int ε hε).const_mul τ) ?_
    exact integrable_finset_sum _ (fun i _ => KVL.H_int ε τ hε hτ i)
  have hRv : ∫ x : Fin n → ℝ, (τ * (∏ j, KVL.gg ε (x j)) +
      ∑ i, (∏ j, KVL.gg ε (x j)) * max (|x i| - τ) 0) = (1 + Real.log n) / ε := by
    rw [integral_add ((KVL.W_int ε hε).const_mul τ) (integrable_finset_sum _ (fun i _ => KVL.H_int ε τ hε hτ i)),
      integral_const_mul, KVL.W_val ε hε, integral_finset_sum _ (fun i _ => KVL.H_int ε τ hε hτ i)]
    simp_rw [KVL.H_val ε τ hε hτ, hexp]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hτdef]
    field_simp
    ring
  rw [← hRv]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall (fun x => mul_nonneg (Finset.prod_nonneg (fun j _ => KVL.gg_nonneg ε _ hε)) (norm_nonneg _))
  · exact hR
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have hW : 0 ≤ ∏ j, KVL.gg ε (x j) := Finset.prod_nonneg (fun j _ => KVL.gg_nonneg ε _ hε)
    have := KVL.ptw_norm τ hτ x
    calc (∏ j, KVL.gg ε (x j)) * ‖x‖ ≤ (∏ j, KVL.gg ε (x j)) * (τ + ∑ i, max (|x i| - τ) 0) :=
          mul_le_mul_of_nonneg_left this hW
      _ = _ := by rw [mul_add, Finset.mul_sum]; ring

end KalaiVempala.Multiplicative

open MeasureTheory OracleRO.ApproxFPL

theorem solution (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∫ p, ‖p‖ ∂(KalaiVempala.Multiplicative.laplaceLaw n ε) ≤ (1 + Real.log n) / ε :=
  KalaiVempala.Multiplicative.main n ε hε
