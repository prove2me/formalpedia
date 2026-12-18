-- Prove2me | solution 1 for QVolTransducer.lemma_10_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:34:03.75272+00:00
-- url     : https://prove2.me/submissions/efdb4299-6b07-435f-bbdb-27a0c457457d

import Mathlib
import Definitions.hex_d2.hex_48.Def_QVolTransducer_partitionFn

set_option autoImplicit false
set_option linter.all false

open QVolTransducer
open MeasureTheory

namespace L105

lemma key_u (u : ℝ) (hu : 0 ≤ u) : u * Real.exp ((1 - u ^ 2) / 2) ≤ 1 := by
  have h1 : u ^ 2 ≤ Real.exp (u ^ 2 - 1) := by
    have := Real.add_one_le_exp (u ^ 2 - 1)
    linarith
  have h2 : u ≤ Real.exp ((u ^ 2 - 1) / 2) := by
    have hs : Real.exp ((u ^ 2 - 1) / 2) ^ 2 = Real.exp (u ^ 2 - 1) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    nlinarith [Real.exp_pos ((u ^ 2 - 1) / 2)]
  have h3 : Real.exp ((u ^ 2 - 1) / 2) * Real.exp ((1 - u ^ 2) / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  calc u * Real.exp ((1 - u ^ 2) / 2) ≤ Real.exp ((u ^ 2 - 1) / 2) * Real.exp ((1 - u ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 1 := h3

lemma key_u_lower (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1 - 3 / 2 * v ^ 2 ≤ (1 - v) * Real.exp ((1 - (1 - v) ^ 2) / 2) := by
  have h := Real.add_one_le_exp ((1 - (1 - v) ^ 2) / 2)
  have e : (1 - (1 - v) ^ 2) / 2 = v - v ^ 2 / 2 := by ring
  rw [e] at h ⊢
  have h1 : 0 ≤ 1 - v := by linarith
  calc 1 - 3 / 2 * v ^ 2 ≤ (1 - v) * (v - v ^ 2 / 2 + 1) := by nlinarith [sq_nonneg v, mul_nonneg hv0 (sq_nonneg v)]
    _ ≤ (1 - v) * Real.exp (v - v ^ 2 / 2) := mul_le_mul_of_nonneg_left h h1

/-- `G(r) = r^n e^{-β r²}` with `n = d - 2`. -/
lemma G_le_case1 (n : ℕ) (β r : ℝ) (hβ : β ≤ n / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ n * Real.exp (-β * r ^ 2) ≤ Real.exp (-β) := by
  have hu := key_u r hr0
  have hpow : (r * Real.exp ((1 - r ^ 2) / 2)) ^ n ≤ 1 :=
    pow_le_one₀ (mul_nonneg hr0 (Real.exp_pos _).le) hu
  have e : (r * Real.exp ((1 - r ^ 2) / 2)) ^ n = r ^ n * Real.exp (n * ((1 - r ^ 2) / 2)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
  rw [e] at hpow
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h2 : Real.exp (-β * r ^ 2) ≤ Real.exp (-β) * Real.exp (n * ((1 - r ^ 2) / 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc r ^ n * Real.exp (-β * r ^ 2) ≤ r ^ n * (Real.exp (-β) * Real.exp (n * ((1 - r ^ 2) / 2))) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0 n)
    _ = Real.exp (-β) * (r ^ n * Real.exp (n * ((1 - r ^ 2) / 2))) := by ring
    _ ≤ Real.exp (-β) * 1 := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (-β) := mul_one _

lemma G_ge_case1 (d : ℕ) (hd : 4 ≤ d) (β r : ℝ) (hβ : 0 < β) (hr0 : 1 - 1 / (2 * d) ≤ r)
    (hr1 : r ≤ 1) : Real.exp (-β) / 2 ≤ r ^ (d - 2) * Real.exp (-β * r ^ 2) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hr0' : 0 ≤ r := by
    have : 1 / (2 * (d : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (4 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    linarith
  have hb : (1 : ℝ) / 2 ≤ r ^ (d - 2) := by
    have h1 : r ^ d ≤ r ^ (d - 2) := pow_le_pow_of_le_one hr0' hr1 (Nat.sub_le d 2)
    have h2 : 1 + (d : ℝ) * (-(1 / (2 * d))) ≤ (1 + (-(1 / (2 * d)))) ^ d := by
      apply one_add_mul_le_pow
      have : 1 / (2 * (d : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (4 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      linarith
    have h3 : (1 + (-(1 / (2 * (d : ℝ))))) ^ d ≤ r ^ d := by
      apply pow_le_pow_left₀ (by
        have : 1 / (2 * (d : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (4 : ℝ) ≤ d := by exact_mod_cast hd
          linarith
        linarith)
      linarith
    have h4 : 1 + (d : ℝ) * (-(1 / (2 * d))) = 1 / 2 := by field_simp; ring
    linarith
  have he : Real.exp (-β) ≤ Real.exp (-β * r ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : r ^ 2 ≤ 1 := by nlinarith
    nlinarith
  calc Real.exp (-β) / 2 = (1 / 2) * Real.exp (-β) := by ring
    _ ≤ r ^ (d - 2) * Real.exp (-β * r ^ 2) :=
        mul_le_mul hb he (Real.exp_pos _).le (pow_nonneg hr0' _)

lemma G_scale (n : ℕ) (β rs u : ℝ) (hβrs : β * rs ^ 2 = n / 2) :
    (rs * u) ^ n * Real.exp (-β * (rs * u) ^ 2) =
      rs ^ n * Real.exp (-β * rs ^ 2) * (u * Real.exp ((1 - u ^ 2) / 2)) ^ n := by
  have h1 : Real.exp (-β * (rs * u) ^ 2) =
      Real.exp (-β * rs ^ 2) * Real.exp ((1 - u ^ 2) / 2) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    linear_combination (1 - u ^ 2) * hβrs
  rw [h1]
  ring

lemma G_le_case2 (n : ℕ) (β rs r : ℝ) (hrs : 0 < rs) (hβrs : β * rs ^ 2 = n / 2) (hr0 : 0 ≤ r) :
    r ^ n * Real.exp (-β * r ^ 2) ≤ rs ^ n * Real.exp (-β * rs ^ 2) := by
  obtain ⟨u, hu_def⟩ : ∃ u, u = r / rs := ⟨_, rfl⟩
  have hu : 0 ≤ u := by rw [hu_def]; exact div_nonneg hr0 hrs.le
  have hr : r = rs * u := by rw [hu_def]; field_simp
  have hpow : (u * Real.exp ((1 - u ^ 2) / 2)) ^ n ≤ 1 :=
    pow_le_one₀ (mul_nonneg hu (Real.exp_pos _).le) (key_u u hu)
  rw [hr, G_scale n β rs u hβrs]
  calc rs ^ n * Real.exp (-β * rs ^ 2) * (u * Real.exp ((1 - u ^ 2) / 2)) ^ n
      ≤ rs ^ n * Real.exp (-β * rs ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg hrs.le n) (Real.exp_pos _).le)
    _ = rs ^ n * Real.exp (-β * rs ^ 2) := mul_one _

lemma G_ge_case2 (d : ℕ) (hd : 4 ≤ d) (β rs r : ℝ) (hrs : 0 < rs)
    (hβrs : β * rs ^ 2 = ((d - 2 : ℕ) : ℝ) / 2)
    (hr0 : rs * (1 - 1 / Real.sqrt (3 * d)) ≤ r) (hr1 : r ≤ rs) :
    rs ^ (d - 2) * Real.exp (-β * rs ^ 2) / 2 ≤ r ^ (d - 2) * Real.exp (-β * r ^ 2) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set δ := 1 / Real.sqrt (3 * d) with hδ
  have hsq : Real.sqrt (3 * d) ^ 2 = 3 * d := Real.sq_sqrt (by positivity)
  have hsqpos : 0 < Real.sqrt (3 * d) := Real.sqrt_pos.mpr (by positivity)
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδsq : δ ^ 2 = 1 / (3 * d) := by rw [hδ, div_pow, hsq, one_pow]
  have hδ1 : δ ≤ 1 / 2 := by
    have h12 : (12 : ℝ) ≤ 3 * d := by
      have : (4 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have : (2 : ℝ) ≤ Real.sqrt (3 * d) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [hδ, div_le_div_iff₀ hsqpos (by norm_num)]
    linarith
  obtain ⟨u, hu_def⟩ : ∃ u, u = r / rs := ⟨_, rfl⟩
  have hr : r = rs * u := by rw [hu_def]; field_simp
  have hu1 : u ≤ 1 := by rw [hu_def, div_le_one hrs]; exact hr1
  have hu0 : 1 - δ ≤ u := by
    rw [hu_def, le_div_iff₀ hrs]
    linarith
  set v := 1 - u with hv
  have hv0 : 0 ≤ v := by rw [hv]; linarith
  have hvδ : v ≤ δ := by rw [hv]; linarith
  have hv1 : v ≤ 1 := by linarith
  have hlow := key_u_lower v hv0 hv1
  rw [show 1 - v = u by rw [hv]; ring] at hlow
  -- (1 - 3/2 v²)^(d-2) ≥ 1/2
  have hn : ((d - 2 : ℕ) : ℝ) = d - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hbern : 1 + ((d - 2 : ℕ) : ℝ) * (-(3 / 2 * v ^ 2)) ≤ (1 + (-(3 / 2 * v ^ 2))) ^ (d - 2) := by
    apply one_add_mul_le_pow
    nlinarith
  have hhalf : (1 : ℝ) / 2 ≤ 1 + ((d - 2 : ℕ) : ℝ) * (-(3 / 2 * v ^ 2)) := by
    rw [hn]
    have hv2 : v ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hv0 hvδ 2
    rw [hδsq] at hv2
    have : (d - 2 : ℝ) * v ^ 2 ≤ (d : ℝ) * (1 / (3 * d)) := by
      have : (d - 2 : ℝ) * v ^ 2 ≤ d * v ^ 2 := by nlinarith [sq_nonneg v]
      nlinarith
    have h3 : (d : ℝ) * (1 / (3 * d)) = 1 / 3 := by field_simp
    nlinarith
  have hpow : (1 : ℝ) / 2 ≤ (u * Real.exp ((1 - u ^ 2) / 2)) ^ (d - 2) := by
    have hpos : 0 ≤ 1 + (-(3 / 2 * v ^ 2)) := by nlinarith
    have : (1 + (-(3 / 2 * v ^ 2))) ^ (d - 2) ≤ (u * Real.exp ((1 - u ^ 2) / 2)) ^ (d - 2) :=
      pow_le_pow_left₀ hpos (by linarith) _
    linarith
  rw [hr, G_scale (d - 2) β rs u hβrs]
  have hpos : 0 ≤ rs ^ (d - 2) * Real.exp (-β * rs ^ 2) :=
    mul_nonneg (pow_nonneg hrs.le _) (Real.exp_pos _).le
  nlinarith

lemma int_id_Icc (x y : ℝ) (hxy : x ≤ y) : ∫ r in Set.Icc x y, r = (y ^ 2 - x ^ 2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy, integral_id]

lemma num_le (d : ℕ) (hd : 2 ≤ d) (β a b M : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hM0 : 0 ≤ M)
    (hM : ∀ r, 0 ≤ r → Real.sqrt a ≤ r → r ≤ Real.sqrt b → r ^ (d - 2) * Real.exp (-β * r ^ 2) ≤ M) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) *
      (Set.Icc (Real.sqrt a) (Real.sqrt b)).indicator (fun r => Real.exp (-β * r ^ 2)) r ≤
      M * (b - a) / 2 := by
  set g : ℝ → ℝ := (Set.Icc (Real.sqrt a) (Real.sqrt b)).indicator (fun r => M * r) with hg
  have hgnn : ∀ r, 0 ≤ g r := by
    intro r
    simp only [hg]
    by_cases hr : r ∈ Set.Icc (Real.sqrt a) (Real.sqrt b)
    · rw [Set.indicator_of_mem hr]
      exact mul_nonneg hM0 (le_trans (Real.sqrt_nonneg a) hr.1)
    · rw [Set.indicator_of_notMem hr]
  have hgi : Integrable g := by
    rw [hg, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_const.mul continuous_id).integrableOn_Icc
  have h1 : ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) *
      (Set.Icc (Real.sqrt a) (Real.sqrt b)).indicator (fun r => Real.exp (-β * r ^ 2)) r ≤
      ∫ r in Set.Ioi (0 : ℝ), g r := by
    apply integral_mono_of_nonneg
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (pow_nonneg (le_of_lt hr) _)
        (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
    · exact hgi.integrableOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 ≤ r := le_of_lt hr
      simp only [hg]
      by_cases hrI : r ∈ Set.Icc (Real.sqrt a) (Real.sqrt b)
      · rw [Set.indicator_of_mem hrI, Set.indicator_of_mem hrI]
        have := hM r hr0 hrI.1 hrI.2
        have e : r ^ (d - 1) = r * r ^ (d - 2) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [e]
        calc r * r ^ (d - 2) * Real.exp (-β * r ^ 2) = r * (r ^ (d - 2) * Real.exp (-β * r ^ 2)) := by ring
          _ ≤ r * M := mul_le_mul_of_nonneg_left this hr0
          _ = M * r := by ring
      · rw [Set.indicator_of_notMem hrI, Set.indicator_of_notMem hrI, mul_zero]
  have h2 : ∫ r in Set.Ioi (0 : ℝ), g r ≤ ∫ r, g r :=
    setIntegral_le_integral hgi (Filter.Eventually.of_forall hgnn)
  have h3 : ∫ r, g r = M * (b - a) / 2 := by
    rw [hg, integral_indicator measurableSet_Icc, integral_const_mul,
      int_id_Icc _ _ (Real.sqrt_le_sqrt hab), Real.sq_sqrt ha, Real.sq_sqrt (le_trans ha hab)]
    ring
  linarith

lemma den_ge (d : ℕ) (hd : 2 ≤ d) (β m r₁ r₂ : ℝ) (h0 : 0 < r₁) (h12 : r₁ ≤ r₂) (h21 : r₂ ≤ 1)
    (hm0 : 0 ≤ m) (hm : ∀ r, r₁ ≤ r → r ≤ r₂ → m ≤ r ^ (d - 2) * Real.exp (-β * r ^ 2)) :
    m * (r₂ ^ 2 - r₁ ^ 2) / 2 ≤
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (Set.Iic 1).indicator (fun r => Real.exp (-β * r ^ 2)) r := by
  set f : ℝ → ℝ := fun r => r ^ (d - 1) * (Set.Iic 1).indicator (fun r => Real.exp (-β * r ^ 2)) r with hf
  have hfeq : f = (Set.Iic 1).indicator (fun r => r ^ (d - 1) * Real.exp (-β * r ^ 2)) := by
    funext r
    simp only [hf]
    by_cases hr : r ∈ Set.Iic (1 : ℝ)
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr]
    · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr, mul_zero]
  have hfi : IntegrableOn f (Set.Ioi 0) := by
    have h1 : IntegrableOn f (Set.Ioc 0 1) := by
      refine (((by fun_prop : Continuous fun r : ℝ => r ^ (d - 1) * Real.exp (-β * r ^ 2)).integrableOn_Icc
        (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
      intro r hr
      simp only [hf, Set.indicator_of_mem (show r ∈ Set.Iic (1 : ℝ) from hr.2)]
    have h2 : IntegrableOn f (Set.Ioi 1) := by
      refine (integrableOn_zero).congr_fun ?_ measurableSet_Ioi
      intro r hr
      have hr' : r ∉ Set.Iic (1 : ℝ) := by
        simp only [Set.mem_Iic, not_le]
        exact hr
      simp only [hf, Set.indicator_of_notMem hr', mul_zero]
    have := h1.union h2
    rwa [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at this
  have hsub : Set.Icc r₁ r₂ ⊆ Set.Ioi 0 := fun r hr => lt_of_lt_of_le h0 hr.1
  have h1 : ∫ r in Set.Icc r₁ r₂, f r ≤ ∫ r in Set.Ioi (0 : ℝ), f r := by
    apply setIntegral_mono_set hfi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      simp only [hf]
      exact mul_nonneg (pow_nonneg (le_of_lt hr) _)
        (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
    · exact Filter.Eventually.of_forall hsub
  have h2 : ∫ r in Set.Icc r₁ r₂, m * r ≤ ∫ r in Set.Icc r₁ r₂, f r := by
    apply setIntegral_mono_on
    · exact (continuous_const.mul continuous_id).integrableOn_Icc
    · exact hfi.mono_set hsub
    · exact measurableSet_Icc
    · intro r hr
      have hr0 : 0 ≤ r := le_trans h0.le hr.1
      have hr1 : r ∈ Set.Iic (1 : ℝ) := le_trans hr.2 h21
      simp only [hf, Set.indicator_of_mem hr1]
      have := hm r hr.1 hr.2
      have e : r ^ (d - 1) = r * r ^ (d - 2) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [e]
      calc m * r = r * m := by ring
        _ ≤ r * (r ^ (d - 2) * Real.exp (-β * r ^ 2)) := mul_le_mul_of_nonneg_left this hr0
        _ = r * r ^ (d - 2) * Real.exp (-β * r ^ 2) := by ring
  have h3 : ∫ r in Set.Icc r₁ r₂, m * r = m * (r₂ ^ 2 - r₁ ^ 2) / 2 := by
    rw [integral_const_mul, int_id_Icc _ _ h12]
    ring
  rw [← h3]
  exact le_trans h2 h1

lemma inner_ratio (d : ℕ) (hd : 4 ≤ d) (β a b : ℝ) (hβ : 0 < β) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) *
      (Set.Icc (Real.sqrt a) (Real.sqrt b)).indicator (fun r => Real.exp (-β * r ^ 2)) r ≤
    16 * max (d : ℝ) (β / Real.sqrt d) * (b - a) *
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (Set.Iic 1).indicator (fun r => Real.exp (-β * r ^ 2)) r := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : ((d - 2 : ℕ) : ℝ) = d - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsb : Real.sqrt b ≤ 1 := Real.sqrt_le_one.mpr hb
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have hmax1 : (d : ℝ) ≤ max (d : ℝ) (β / Real.sqrt d) := le_max_left _ _
  have hmax2 : β / Real.sqrt d ≤ max (d : ℝ) (β / Real.sqrt d) := le_max_right _ _
  have hba : 0 < b - a := by linarith
  by_cases hcase : β ≤ ((d - 2 : ℕ) : ℝ) / 2
  · have hnum := num_le d (by omega) β a b (Real.exp (-β)) ha hab.le (Real.exp_pos _).le
      (fun r hr0 _ hr2 => G_le_case1 (d - 2) β r hcase hr0 (le_trans hr2 hsb))
    have hr0 : 0 < 1 - 1 / (2 * (d : ℝ)) := by
      have : 1 / (2 * (d : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    have hden := den_ge d (by omega) β (Real.exp (-β) / 2) (1 - 1 / (2 * d)) 1 hr0
      (by have : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
          linarith) le_rfl (by positivity) (fun r h1 h2 => G_ge_case1 d hd β r hβ h1 h2)
    have hsq : 1 / (2 * (d : ℝ)) ≤ 1 ^ 2 - (1 - 1 / (2 * d)) ^ 2 := by
      have h0 : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
      have h1 : 1 / (2 * (d : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      nlinarith
    have hden' : Real.exp (-β) / (8 * d) ≤
        ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (Set.Iic 1).indicator (fun r => Real.exp (-β * r ^ 2)) r := by
      refine le_trans ?_ hden
      have he := Real.exp_pos (-β)
      have : Real.exp (-β) / (8 * d) = Real.exp (-β) / 2 * (1 / (2 * d)) / 2 := by
        field_simp; ring
      rw [this]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    calc _ ≤ Real.exp (-β) * (b - a) / 2 := hnum
      _ = 4 * d * (b - a) * (Real.exp (-β) / (8 * d)) := by field_simp; ring
      _ ≤ 4 * d * (b - a) * ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) *
            (Set.Iic 1).indicator (fun r => Real.exp (-β * r ^ 2)) r :=
          mul_le_mul_of_nonneg_left hden' (by positivity)
      _ ≤ 16 * max (d : ℝ) (β / Real.sqrt d) * (b - a) * ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) *
            (Set.Iic 1).indicator (fun r => Real.exp (-β * r ^ 2)) r := by
          apply mul_le_mul_of_nonneg_right _ (le_trans (by positivity) hden')
          apply mul_le_mul_of_nonneg_right _ hba.le
          linarith
  · push Not at hcase
    rw [hn] at hcase
    have hd2 : (0 : ℝ) < d - 2 := by linarith
    set rs := Real.sqrt ((d - 2) / (2 * β)) with hrs_def
    have hq : 0 < (d - 2) / (2 * β) := div_pos hd2 (by positivity)
    have hrs : 0 < rs := Real.sqrt_pos.mpr hq
    have hrs2 : rs ^ 2 = (d - 2) / (2 * β) := Real.sq_sqrt hq.le
    have hβrs : β * rs ^ 2 = ((d - 2 : ℕ) : ℝ) / 2 := by
      rw [hrs2, hn]; field_simp
    have hrs1 : rs < 1 := by
      rw [hrs_def, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
      linarith
    set M := rs ^ (d - 2) * Real.exp (-β * rs ^ 2) with hM_def
    have hM : 0 < M := mul_pos (pow_pos hrs _) (Real.exp_pos _)
    have hnum := num_le d (by omega) β a b M ha hab.le hM.le
      (fun r hr0 _ _ => G_le_case2 (d - 2) β rs r hrs hβrs hr0)
    set δ := 1 / Real.sqrt (3 * d) with hδ
    have hs3 : 0 < Real.sqrt (3 * d) := Real.sqrt_pos.mpr (by positivity)
    have hδpos : 0 < δ := by rw [hδ]; positivity
    have hδ1 : δ ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ Real.sqrt (3 * d) := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [hδ, div_le_div_iff₀ hs3 (by norm_num)]
      linarith
    have hden := den_ge d (by omega) β (M / 2) (rs * (1 - δ)) rs
      (mul_pos hrs (by linarith)) (by nlinarith) hrs1.le (by positivity)
      (fun r h1 h2 => G_ge_case2 d hd β rs r hrs hβrs h1 h2)
    have hden' : M * rs ^ 2 * δ / 4 ≤
        ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (Set.Iic 1).indicator (fun r => Real.exp (-β * r ^ 2)) r := by
      refine le_trans ?_ hden
      have : rs ^ 2 - (rs * (1 - δ)) ^ 2 = rs ^ 2 * (2 * δ - δ ^ 2) := by ring
      rw [this]
      have h2 : rs ^ 2 * δ ≤ rs ^ 2 * (2 * δ - δ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg rs)
        nlinarith
      have : M * rs ^ 2 * δ / 4 = M / 2 * (rs ^ 2 * δ) / 2 := by ring
      rw [this]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    -- the constant
    have hconst : 2 / (rs ^ 2 * δ) ≤ 16 * (β / Real.sqrt d) := by
      rw [hrs2, hδ]
      have hs3d : Real.sqrt (3 * d) = Real.sqrt 3 * Real.sqrt d := by
        rw [Real.sqrt_mul (by norm_num)]
      have h3 : Real.sqrt 3 < 7 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hsd2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hdpos.le
      rw [hs3d]
      have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      field_simp
      rw [hsd2]
      nlinarith
    calc _ ≤ M * (b - a) / 2 := hnum
      _ = 2 / (rs ^ 2 * δ) * (b - a) * (M * rs ^ 2 * δ / 4) := by
          field_simp; ring
      _ ≤ 2 / (rs ^ 2 * δ) * (b - a) * ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) *
            (Set.Iic 1).indicator (fun r => Real.exp (-β * r ^ 2)) r :=
          mul_le_mul_of_nonneg_left hden' (by positivity)
      _ ≤ 16 * max (d : ℝ) (β / Real.sqrt d) * (b - a) * ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) *
            (Set.Iic 1).indicator (fun r => Real.exp (-β * r ^ 2)) r := by
          apply mul_le_mul_of_nonneg_right _ (le_trans (by positivity) hden')
          apply mul_le_mul_of_nonneg_right _ hba.le
          linarith

section Prob

variable {d : ℕ}

lemma integrableOn_exp (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (β : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-β * ‖x‖ ^ 2)) K :=
  (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
    Real.exp (-β * ‖x‖ ^ 2)).continuousOn.integrableOn_compact hK

lemma Z_pos (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hB : Metric.closedBall 0 1 ⊆ K) (β : ℝ) : 0 < partitionFn K β := by
  unfold partitionFn
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have : Function.support (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-β * ‖x‖ ^ 2)) =
        Set.univ := by
      ext x
      simp [Real.exp_ne_zero]
    rw [this, Set.univ_inter]
    exact lt_of_lt_of_le (Metric.measure_closedBall_pos volume 0 one_pos) (measure_mono hB)
  · exact Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)
  · exact integrableOn_exp K hK β

lemma gibbsProb_eq (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (β : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    gibbsProb K β S = (∫ x, (K ∩ S).indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x) /
      partitionFn K β := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  unfold gibbsProb gibbsMean
  congr 1
  rw [← integral_indicator hKm]
  congr 1
  funext x
  by_cases hx : x ∈ K <;> by_cases hs : x ∈ S <;>
    simp [Set.indicator, hx, hs]

lemma integrable_ind (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (β : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) :
    Integrable ((K ∩ S).indicator (fun x => Real.exp (-β * ‖x‖ ^ 2))) :=
  ((integrableOn_exp K hK β).mono_set Set.inter_subset_left).integrable_indicator
    (hK.isClosed.measurableSet.inter hS)

lemma ind_le_Z (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (β : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) :
    ∫ x, (K ∩ S).indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x ≤ partitionFn K β := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  unfold partitionFn
  rw [← integral_indicator hKm]
  apply integral_mono (integrable_ind K hK β S hS) ((integrableOn_exp K hK β).integrable_indicator hKm)
  intro x
  by_cases hx : x ∈ K <;> by_cases hs : x ∈ S <;>
    simp [Set.indicator, hx, hs, (Real.exp_pos _).le]

lemma inner_prob (hd : 4 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hB : Metric.closedBall 0 1 ⊆ K) (β a b : ℝ) (hβ : 0 < β) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) :
    gibbsProb K β {x | a ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} ≤ 16 * max (d : ℝ) (β / Real.sqrt d) * (b - a) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hZ := Z_pos K hK hB β
  rw [gibbsProb_eq K hK β, div_le_iff₀ hZ]
  set X := 16 * max (d : ℝ) (β / Real.sqrt d) * (b - a) with hX
  have hX0 : 0 ≤ X := by
    have : (0 : ℝ) ≤ d := by positivity
    have : 0 ≤ max (d : ℝ) (β / Real.sqrt d) := le_trans this (le_max_left _ _)
    rw [hX]
    have : 0 ≤ b - a := by linarith
    positivity
  -- numerator as a radial integral
  have hnum : ∫ x, (K ∩ {x | a ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b}).indicator
      (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-β * ‖x‖ ^ 2)) x =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (Set.Icc (Real.sqrt a) (Real.sqrt b)).indicator (fun r => Real.exp (-β * r ^ 2)) ‖x‖ := by
    congr 1
    funext x
    have hiff : x ∈ K ∩ {x | a ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} ↔ ‖x‖ ∈ Set.Icc (Real.sqrt a) (Real.sqrt b) := by
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨by rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt h1,
          by rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt h2⟩
      · rintro ⟨h1, h2⟩
        have h1' : a ≤ ‖x‖ ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg a) h1 2
          rwa [Real.sq_sqrt ha] at this
        have h2' : ‖x‖ ^ 2 ≤ b := by
          have := pow_le_pow_left₀ (norm_nonneg x) h2 2
          rwa [Real.sq_sqrt (le_trans ha hab.le)] at this
        refine ⟨hB ?_, h1', h2'⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        nlinarith [norm_nonneg x]
    by_cases hx : x ∈ K ∩ {x | a ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hiff.mpr h))]
  have hden : ∫ x : EuclideanSpace ℝ (Fin d),
      (Set.Iic 1).indicator (fun r => Real.exp (-β * r ^ 2)) ‖x‖ ≤ partitionFn K β := by
    have hBm : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      Metric.isClosed_closedBall.measurableSet
    have := ind_le_Z K hK β (Metric.closedBall 0 1) hBm
    refine le_trans (le_of_eq ?_) this
    congr 1
    funext x
    have hiff : x ∈ K ∩ Metric.closedBall 0 1 ↔ ‖x‖ ∈ Set.Iic (1 : ℝ) := by
      constructor
      · rintro ⟨_, h⟩
        rw [Metric.mem_closedBall, dist_zero_right] at h
        exact h
      · intro h
        have h' : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact h
        exact ⟨hB h', h'⟩
    by_cases hx : x ∈ K ∩ Metric.closedBall 0 1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hiff.mpr h))]
  rw [hnum]
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine nontrivial_of_ne (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) 0 ?_
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v (⟨0, by omega⟩ : Fin d)) h
    simp at this
  rw [integral_fun_norm_addHaar, finrank_euclideanSpace_fin] at hden ⊢
  set c0 := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) with hc0
  have hc0 : 0 ≤ c0 := measureReal_nonneg
  have hratio := inner_ratio d hd β a b hβ ha hab hb
  simp only [nsmul_eq_mul, smul_eq_mul] at hden ⊢
  calc (d : ℝ) * (c0 * ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) *
        (Set.Icc (Real.sqrt a) (Real.sqrt b)).indicator (fun r => Real.exp (-β * r ^ 2)) r)
      ≤ (d : ℝ) * (c0 * (X * ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) *
        (Set.Iic 1).indicator (fun r => Real.exp (-β * r ^ 2)) r)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hratio hc0
    _ = X * ((d : ℝ) * (c0 * ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) *
        (Set.Iic 1).indicator (fun r => Real.exp (-β * r ^ 2)) r)) := by ring
    _ ≤ X * partitionFn K β := mul_le_mul_of_nonneg_left hden hX0

lemma outer_open (hd : 1 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hKc : Convex ℝ K) (hB : Metric.closedBall 0 1 ⊆ K) (β a b : ℝ) (hβ : 0 < β) (ha : 0 < a)
    (hab : a < b) (hb : 1 ≤ b) :
    gibbsProb K β {x | a < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} ≤ d * (b - a) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hZ := Z_pos K hK hB β
  have h0K : (0 : EuclideanSpace ℝ (Fin d)) ∈ K := hB (Metric.mem_closedBall_self zero_le_one)
  have hbpos : 0 < b := lt_trans ha hab
  set T : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ^ 2 ≤ b} with hT
  set T' : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ^ 2 ≤ a} with hT'
  have hTm : MeasurableSet T := measurableSet_le (by fun_prop) measurable_const
  have hT'm : MeasurableSet T' := measurableSet_le (by fun_prop) measurable_const
  have hAm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} := by
    have h1 : Measurable fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2 := by fun_prop
    exact (measurableSet_lt measurable_const h1).inter (measurableSet_le h1 measurable_const)
  rw [gibbsProb_eq K hK β, div_le_iff₀ hZ]
  -- split
  have hsplit : ∫ x, (K ∩ {x | a < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b}).indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x =
      (∫ x, (K ∩ T).indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x) - ∫ x, (K ∩ T').indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x := by
    have hfun : (fun x => (K ∩ {x | a < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b}).indicator
        (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-β * ‖x‖ ^ 2)) x) =
        fun x => (K ∩ T).indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x -
          (K ∩ T').indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x := by
      funext x
      by_cases hx : x ∈ K
      · by_cases h1 : ‖x‖ ^ 2 ≤ a
        · have hxT : x ∈ K ∩ T := ⟨hx, by simp only [hT, Set.mem_setOf_eq]; linarith⟩
          have hxT' : x ∈ K ∩ T' := ⟨hx, h1⟩
          have hxA : x ∉ K ∩ {x | a < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} := fun h => by
            have := h.2.1
            linarith
          rw [Set.indicator_of_notMem hxA, Set.indicator_of_mem hxT, Set.indicator_of_mem hxT', sub_self]
        · push Not at h1
          have hxT' : x ∉ K ∩ T' := fun h => by
            have := h.2
            simp only [hT', Set.mem_setOf_eq] at this
            linarith
          by_cases h2 : ‖x‖ ^ 2 ≤ b
          · have hxT : x ∈ K ∩ T := ⟨hx, h2⟩
            have hxA : x ∈ K ∩ {x | a < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} := ⟨hx, h1, h2⟩
            rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxT, Set.indicator_of_notMem hxT', sub_zero]
          · have hxT : x ∉ K ∩ T := fun h => h2 h.2
            have hxA : x ∉ K ∩ {x | a < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} := fun h => h2 h.2.2
            rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxT, Set.indicator_of_notMem hxT',
              sub_zero]
      · have h1 : x ∉ K ∩ T := fun h => hx h.1
        have h2 : x ∉ K ∩ T' := fun h => hx h.1
        have h3 : x ∉ K ∩ {x | a < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} := fun h => hx h.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3, sub_zero]
    rw [hfun, integral_sub (integrable_ind K hK β T hTm) (integrable_ind K hK β T' hT'm)]
  -- scaling
  set lam := Real.sqrt (a / b) with hlam
  have hlpos : 0 < lam := Real.sqrt_pos.mpr (div_pos ha hbpos)
  have hl1 : lam ≤ 1 := by
    rw [hlam, Real.sqrt_le_one]
    exact (div_le_one hbpos).mpr hab.le
  have hlsq : lam ^ 2 = a / b := Real.sq_sqrt (div_pos ha hbpos).le
  have hscale : lam ^ d * ∫ x, (K ∩ T).indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x ≤ ∫ x, (K ∩ T').indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x := by
    have hcomp := Measure.integral_comp_smul volume ((K ∩ T').indicator (fun x => Real.exp (-β * ‖x‖ ^ 2))) lam
    rw [finrank_euclideanSpace_fin] at hcomp
    have habs : |(lam ^ d)⁻¹| = (lam ^ d)⁻¹ := abs_of_pos (inv_pos.mpr (pow_pos hlpos d))
    rw [habs, smul_eq_mul] at hcomp
    have hmono : ∫ x, (K ∩ T).indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x ≤ ∫ x, (K ∩ T').indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) (lam • x) := by
      apply integral_mono (integrable_ind K hK β T hTm)
        ((integrable_ind K hK β T' hT'm).comp_smul hlpos.ne')
      intro x
      dsimp only
      by_cases hx : x ∈ K ∩ T
      · have hlx : lam • x ∈ K ∩ T' := by
          refine ⟨hKc.smul_mem_of_zero_mem h0K hx.1 ⟨hlpos.le, hl1⟩, ?_⟩
          simp only [hT', Set.mem_setOf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hlpos, mul_pow, hlsq]
          have := hx.2
          simp only [hT, Set.mem_setOf_eq] at this
          rw [div_mul_eq_mul_div, div_le_iff₀ hbpos]
          nlinarith
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hlx]
        apply Real.exp_le_exp.mpr
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlpos, mul_pow]
        have hl2 : lam ^ 2 ≤ 1 := by nlinarith
        have : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
        have h3 : lam ^ 2 * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 hβ.le
        linarith
      · rw [Set.indicator_of_notMem hx]
        exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    calc lam ^ d * ∫ x, (K ∩ T).indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x ≤ lam ^ d * ∫ x, (K ∩ T').indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) (lam • x) :=
          mul_le_mul_of_nonneg_left hmono (pow_nonneg hlpos.le d)
      _ = ∫ x, (K ∩ T').indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x := by
          rw [hcomp]
          field_simp
  have hTZ := ind_le_Z K hK β T hTm
  have hTnn : 0 ≤ ∫ x, (K ∩ T).indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x :=
    integral_nonneg (fun x => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
  -- Bernoulli
  have hbern : 1 - lam ^ d ≤ d * (1 - lam) := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ lam - 1 by linarith) d
    rw [show 1 + (lam - 1) = lam by ring] at this
    linarith
  have hl2 : 1 - lam ≤ 1 - lam ^ 2 := by nlinarith
  have hl3 : 1 - lam ^ 2 ≤ b - a := by
    rw [hlsq, one_sub_div hbpos.ne', div_le_iff₀ hbpos]
    nlinarith
  have hfac : 0 ≤ 1 - lam ^ d := by
    have := pow_le_one₀ hlpos.le hl1 (n := d)
    linarith
  have hdnn : (0 : ℝ) ≤ d := by positivity
  rw [hsplit]
  calc (∫ x, (K ∩ T).indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x) - ∫ x, (K ∩ T').indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x
      ≤ (1 - lam ^ d) * ∫ x, (K ∩ T).indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) x := by linarith
    _ ≤ (1 - lam ^ d) * partitionFn K β := mul_le_mul_of_nonneg_left hTZ hfac
    _ ≤ (d * (b - a)) * partitionFn K β := by
        apply mul_le_mul_of_nonneg_right _ hZ.le
        calc 1 - lam ^ d ≤ d * (1 - lam) := hbern
          _ ≤ d * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hdnn

lemma gibbsProb_mono (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hB : Metric.closedBall 0 1 ⊆ K) (β : ℝ) (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (h1 : MeasurableSet S₁) (h2 : MeasurableSet S₂) (hsub : S₁ ⊆ S₂) :
    gibbsProb K β S₁ ≤ gibbsProb K β S₂ := by
  rw [gibbsProb_eq K hK β, gibbsProb_eq K hK β]
  apply div_le_div_of_nonneg_right _ (Z_pos K hK hB β).le
  apply integral_mono (integrable_ind K hK β S₁ h1) (integrable_ind K hK β S₂ h2)
  intro x
  by_cases hx : x ∈ K ∩ S₁
  · have hx2 : x ∈ K ∩ S₂ := ⟨hx.1, hsub hx.2⟩
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx2]
  · rw [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

lemma gibbsProb_union (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hB : Metric.closedBall 0 1 ⊆ K) (β : ℝ) (S S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (h : MeasurableSet S) (h1 : MeasurableSet S₁) (h2 : MeasurableSet S₂) (hsub : S ⊆ S₁ ∪ S₂) :
    gibbsProb K β S ≤ gibbsProb K β S₁ + gibbsProb K β S₂ := by
  rw [gibbsProb_eq K hK β, gibbsProb_eq K hK β, gibbsProb_eq K hK β, ← add_div]
  apply div_le_div_of_nonneg_right _ (Z_pos K hK hB β).le
  rw [← integral_add (integrable_ind K hK β S₁ h1) (integrable_ind K hK β S₂ h2)]
  apply integral_mono (integrable_ind K hK β S h)
    ((integrable_ind K hK β S₁ h1).add (integrable_ind K hK β S₂ h2))
  intro x
  have n1 := Set.indicator_nonneg (fun y (_ : y ∈ K ∩ S₁) => (Real.exp_pos (-β * ‖y‖ ^ 2)).le) x
  have n2 := Set.indicator_nonneg (fun y (_ : y ∈ K ∩ S₂) => (Real.exp_pos (-β * ‖y‖ ^ 2)).le) x
  by_cases hx : x ∈ K ∩ S
  · rw [Set.indicator_of_mem hx]
    rcases hsub hx.2 with hs | hs
    · have : x ∈ K ∩ S₁ := ⟨hx.1, hs⟩
      rw [Pi.add_apply, Set.indicator_of_mem this]
      linarith
    · have : x ∈ K ∩ S₂ := ⟨hx.1, hs⟩
      rw [Pi.add_apply, Set.indicator_of_mem this]
      linarith
  · rw [Set.indicator_of_notMem hx, Pi.add_apply]
    linarith

end Prob

end L105

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (β a b : ℝ),
      4 ≤ d → IsCompact K → Convex ℝ K → Metric.closedBall 0 1 ⊆ K → 0 < β →
      0 ≤ a → a < b →
      gibbsProb K β {x | a ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} ≤
        C * max (d : ℝ) (β / Real.sqrt d) * (b - a) := by

  refine ⟨16, by norm_num, ?_⟩
  intro d K β a b hd hK hKc hB hβ ha hab
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdM : (d : ℝ) ≤ max (d : ℝ) (β / Real.sqrt d) := le_max_left _ _
  have hmeas : ∀ u v : ℝ, MeasurableSet {x : EuclideanSpace ℝ (Fin d) | u ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ v} := by
    intro u v
    have h1 : Measurable fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2 := by fun_prop
    exact (measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)
  have hmeas' : ∀ u v : ℝ, MeasurableSet {x : EuclideanSpace ℝ (Fin d) | u < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ v} := by
    intro u v
    have h1 : Measurable fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2 := by fun_prop
    exact (measurableSet_lt measurable_const h1).inter (measurableSet_le h1 measurable_const)
  by_cases hb1 : b ≤ 1
  · exact L105.inner_prob hd K hK hB β a b hβ ha hab hb1
  · push Not at hb1
    by_cases ha1 : a < 1
    · have h1 := L105.inner_prob hd K hK hB β a 1 hβ ha ha1 le_rfl
      have h2 := L105.outer_open (by omega) K hK hKc hB β 1 b hβ one_pos hb1 hb1.le
      have hsub := L105.gibbsProb_union K hK hB β {x | a ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b}
        {x | a ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 1} {x | 1 < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} (hmeas a b) (hmeas a 1)
        (hmeas' 1 b) (by
          intro x hx
          by_cases h : ‖x‖ ^ 2 ≤ 1
          · exact Or.inl ⟨hx.1, h⟩
          · push Not at h
            exact Or.inr ⟨h, hx.2⟩)
      have h3 : (d : ℝ) * (b - 1) ≤ 16 * max (d : ℝ) (β / Real.sqrt d) * (b - 1) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
      calc _ ≤ _ := hsub
        _ ≤ 16 * max (d : ℝ) (β / Real.sqrt d) * (1 - a) +
            16 * max (d : ℝ) (β / Real.sqrt d) * (b - 1) := by linarith
        _ = 16 * max (d : ℝ) (β / Real.sqrt d) * (b - a) := by ring
    · push Not at ha1
      have hapos : 0 < a := by linarith
      have key : ∀ ε : ℝ, 0 < ε → ε < a →
          gibbsProb K β {x | a ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} ≤ d * (b - a) + d * ε := by
        intro ε hε hεa
        have hmono := L105.gibbsProb_mono K hK hB β {x | a ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b}
          {x | a - ε < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} (hmeas a b) (hmeas' (a - ε) b) (by
            intro x hx
            exact ⟨by linarith [hx.1], hx.2⟩)
        have h2 := L105.outer_open (by omega) K hK hKc hB β (a - ε) b hβ (by linarith) (by linarith)
          hb1.le
        calc _ ≤ _ := hmono
          _ ≤ d * (b - (a - ε)) := h2
          _ = d * (b - a) + d * ε := by ring
      have hfin : gibbsProb K β {x | a ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b} ≤ d * (b - a) := by
        apply le_of_forall_pos_le_add
        intro ε hε
        set ε' := min (ε / d) (a / 2) with hε'
        have hε'pos : 0 < ε' := lt_min (div_pos hε hdpos) (by linarith)
        have hε'a : ε' < a := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have h := key ε' hε'pos hε'a
        have : (d : ℝ) * ε' ≤ ε := by
          calc (d : ℝ) * ε' ≤ d * (ε / d) := mul_le_mul_of_nonneg_left (min_le_left _ _) hdpos.le
            _ = ε := by field_simp
        linarith
      calc _ ≤ (d : ℝ) * (b - a) := hfin
        _ ≤ 16 * max (d : ℝ) (β / Real.sqrt d) * (b - a) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          linarith
