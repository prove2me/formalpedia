-- Prove2me | solution 1 for KramerSaglam.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:24:22.841992+00:00
-- url     : https://prove2.me/submissions/7568e81a-56ff-40af-b1cd-06607f7c7ae3

import Mathlib
import Definitions.hex_46.hex_97.Def_KramerSaglam_Scalars

open Real Set

lemma kl_xlog_div (x y : ℝ) (hy : y ≠ 0) : x * log (x / y) = x * log x - x * log y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [log_div hx hy]; ring

lemma kl_cont (c : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (S : Set ℝ)
    (h : c ≠ 0 → ∀ t ∈ S, g t ≠ 0) : ContinuousOn (fun t => c * log (g t)) S := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using continuousOn_const
  · exact continuousOn_const.mul (hg.continuousOn.log (h hc))

/-- Binary Pinsker in nats. -/
lemma kl_pinsker (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b)) := by
  set C := a * log a + (1 - a) * log (1 - a)
  set φ : ℝ → ℝ := fun t => C - a * log t - (1 - a) * log (1 - t) - 2 * (a - t) ^ 2 with hφ
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt φ ((t - a) * (1 / (t * (1 - t)) - 4)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have := ((((hasDerivAt_const t C).sub ((hasDerivAt_log ht.1.ne').const_mul a)).sub
      ((h1.log (by simp; linarith [ht.2])).const_mul (1 - a))).sub
      (((hasDerivAt_id t).const_sub a).pow 2 |>.const_mul 2))
    refine this.congr_deriv ?_
    have : 1 - t ≠ 0 := by linarith [ht.2]
    have : t ≠ 0 := ht.1.ne'
    simp only [id]
    field_simp
    ring
  have hφb : φ b = a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b)) - 2 * (a - b) ^ 2 := by
    rw [kl_xlog_div _ _ hb0.ne', kl_xlog_div _ _ (by linarith)]; simp only [hφ, C]; ring
  have hφa : φ a = 0 := by simp only [hφ, C]; ring
  have hcont : ∀ S : Set ℝ, (∀ t ∈ S, a ≠ 0 → t ≠ 0) → (∀ t ∈ S, 1 - a ≠ 0 → 1 - t ≠ 0) →
      ContinuousOn φ S := by
    intro S h0 h1
    exact ((continuousOn_const.sub (kl_cont a id continuous_id S fun hc t ht => h0 t ht hc)).sub
      (kl_cont (1 - a) (fun t => 1 - t) (by fun_prop) S fun hc t ht => h1 t ht hc)).sub
      (by fun_prop)
  rcases le_total a b with hab | hab
  · have hmono : MonotoneOn φ (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · apply hcont
        · intro t ht h; exact (lt_of_lt_of_le (lt_of_le_of_ne ha0 (Ne.symm h)) ht.1).ne'
        · intro t ht _; linarith [ht.2]
      · intro t ht; rw [interior_Icc] at ht
        exact (hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have ht1 : t < 1 := by linarith [ht.2]
        rw [(hd t ⟨ht0, ht1⟩).deriv]
        apply mul_nonneg (by linarith [ht.1])
        rw [sub_nonneg, le_div_iff₀ (by nlinarith)]; nlinarith [sq_nonneg (2 * t - 1)]
    have := hmono ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
    linarith
  · have hanti : AntitoneOn φ (Icc b a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc b a)
      · apply hcont
        · intro t ht _; linarith [ht.1]
        · intro t ht h; have : a < 1 := lt_of_le_of_ne ha1 (fun e => h (by rw [e]; ring))
          linarith [ht.2]
      · intro t ht; rw [interior_Icc] at ht
        exact (hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have ht1 : t < 1 := by linarith [ht.2]
        rw [(hd t ⟨ht0, ht1⟩).deriv]
        apply mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2])
        rw [sub_nonneg, le_div_iff₀ (by nlinarith)]; nlinarith [sq_nonneg (2 * t - 1)]
    have := hanti ⟨le_refl b, hab⟩ ⟨hab, le_refl a⟩ hab
    linarith

lemma kl_Q_nonneg (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ -2 * t ^ 3 * log t - 2 * (1 - t) ^ 3 * log (1 - t) - t * (1 - t) := by
  have h1 : log t ≤ t - 1 := log_le_sub_one_of_pos ht0
  have h2 : log (1 - t) ≤ (1 - t) - 1 := log_le_sub_one_of_pos (by linarith)
  have e1 : 0 ≤ t ^ 3 * ((t - 1) - log t) := mul_nonneg (by positivity) (by linarith)
  have e2 : 0 ≤ (1 - t) ^ 3 * ((1 - t - 1) - log (1 - t)) :=
    mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
  have e3 : 0 ≤ t * (1 - t) * (2 * t - 1) ^ 2 :=
    mul_nonneg (mul_nonneg ht0.le (by linarith)) (sq_nonneg _)
  nlinarith

/-- `D(a‖b)/(a−b)²` is at most the convex combination of its values at `a = 0` and `a = 1`. -/
lemma kl_conv (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b)) ≤
      (a - b) ^ 2 * ((1 - a) * (log (1 / (1 - b)) / b ^ 2) + a * (log (1 / b) / (1 - b) ^ 2)) := by
  have hb1' : 0 < 1 - b := by linarith
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · apply le_of_eq; field_simp; ring_nf
  rcases eq_or_lt_of_le ha1 with rfl | ha1'
  · apply le_of_eq; field_simp; ring
  set G : ℝ → ℝ := fun t => -log t * ((1 + a - 2 * t) / (1 - t) ^ 2) -
    log (1 - t) * ((2 * t - a) / t ^ 2) with hG
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt G ((a - t) *
      (-2 * t ^ 3 * log t - 2 * (1 - t) ^ 3 * log (1 - t) - t * (1 - t)) /
        (t ^ 3 * (1 - t) ^ 3)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun t => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hA : HasDerivAt (fun t => (1 + a - 2 * t) / (1 - t) ^ 2)
        (((-2) * (1 - t) ^ 2 - (1 + a - 2 * t) * (2 * (1 - t) * (-1))) / ((1 - t) ^ 2) ^ 2) t := by
      have := (((hasDerivAt_id t).const_mul 2).const_sub (1 + a)).div (h1.pow 2) (pow_ne_zero 2 ht1)
      refine this.congr_deriv ?_
      simp only [id, Pi.pow_apply]; push_cast; ring
    have hB : HasDerivAt (fun t => (2 * t - a) / t ^ 2)
        ((2 * t ^ 2 - (2 * t - a) * (2 * t)) / (t ^ 2) ^ 2) t := by
      have := (((hasDerivAt_id t).const_mul 2).sub_const a).div ((hasDerivAt_id t).pow 2)
        (pow_ne_zero 2 ht0)
      refine this.congr_deriv ?_
      simp only [id, Pi.pow_apply]; push_cast; ring
    have := ((hasDerivAt_log ht0).neg.mul hA).sub ((h1.log ht1).mul hB)
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hcont : ∀ S ⊆ Ioo (0:ℝ) 1, ContinuousOn G S := fun S hS t ht =>
    (hd t (hS ht)).continuousAt.continuousWithinAt
  have hGa : a * (1 - a) * G a = -a * log a - (1 - a) * log (1 - a) := by
    simp only [hG]; have : 1 - a ≠ 0 := by linarith
    field_simp; ring
  have hGb : G b ≤ G a := by
    rcases le_total b a with hab | hab
    · have hsub : Icc b a ⊆ Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmono : MonotoneOn G (Icc b a) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc b a) (hcont _ hsub)
        · intro t ht; rw [interior_Icc] at ht
          exact (hd t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have h := hsub (Ioo_subset_Icc_self ht)
          rw [(hd t h).deriv]
          exact div_nonneg (mul_nonneg (by linarith [ht.2]) (kl_Q_nonneg t h.1 h.2))
            (mul_nonneg (pow_nonneg h.1.le 3) (pow_nonneg (by linarith [h.2]) 3))
      exact hmono ⟨le_refl b, hab⟩ ⟨hab, le_refl a⟩ hab
    · have hsub : Icc a b ⊆ Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hanti : AntitoneOn G (Icc a b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (hcont _ hsub)
        · intro t ht; rw [interior_Icc] at ht
          exact (hd t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have h := hsub (Ioo_subset_Icc_self ht)
          rw [(hd t h).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) (kl_Q_nonneg t h.1 h.2))
            (mul_nonneg (pow_nonneg h.1.le 3) (pow_nonneg (by linarith [h.2]) 3))
      exact hanti ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
  have key := mul_le_mul_of_nonneg_left hGb (mul_nonneg ha0 (by linarith : (0:ℝ) ≤ 1 - a))
  rw [hGa] at key
  simp only [hG] at key
  rw [kl_xlog_div _ _ hb0.ne', kl_xlog_div _ _ hb1'.ne', one_div, one_div, log_inv, log_inv, neg_div, neg_div]
  have e1 : log b / (1 - b) ^ 2 * (1 - b) ^ 2 = log b := by field_simp
  have e2 : log (1 - b) / b ^ 2 * b ^ 2 = log (1 - b) := by field_simp
  set X := log b / (1 - b) ^ 2
  set Y := log (1 - b) / b ^ 2
  have k2 : -log b * ((1 + a - 2 * b) / (1 - b) ^ 2) - log (1 - b) * ((2 * b - a) / b ^ 2) =
      -X * (1 + a - 2 * b) - Y * (2 * b - a) := by simp only [X, Y]; ring
  rw [k2] at key
  rw [← e1, ← e2]
  clear_value X Y
  linear_combination key

/-- For `b ∈ [1/2, 1)`: `(1−b)² ln(1/(1−b)) ≤ b² ln(1/b)`. -/
lemma kl_compare (b : ℝ) (hb0 : 1 / 2 ≤ b) (hb1 : b < 1) :
    (1 - b) ^ 2 * log (1 / (1 - b)) ≤ b ^ 2 * log (1 / b) := by
  set m : ℝ → ℝ := fun t => -(t * (t * log t)) + (1 - t) * ((1 - t) * log (1 - t)) with hm
  have hmc : Continuous m :=
    (continuous_id.mul continuous_mul_log).neg.add
      ((continuous_const.sub continuous_id).mul
        (continuous_mul_log.comp (continuous_const.sub continuous_id)))
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt m (2 * binEntropy t - 1) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun t => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun t => (1 - t) * log (1 - t)) ((log (1 - t) + 1) * (-1)) t :=
      (hasDerivAt_mul_log ht1).comp t h1
    have := ((hasDerivAt_id t).mul (hasDerivAt_mul_log ht0)).neg.add (h1.mul h2)
    refine this.congr_deriv ?_
    unfold binEntropy
    simp only [id, log_inv]
    ring
  have hconc : ConcaveOn ℝ (Icc (1 / 2 : ℝ) 1) m := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hmc.continuousOn
    · intro t ht; rw [interior_Icc] at ht
      exact (hd t ⟨by linarith [ht.1], ht.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx y hy hxy
      rw [(hd x ⟨by linarith [hx.1], hx.2⟩).deriv, (hd y ⟨by linarith [hy.1], hy.2⟩).deriv]
      have := binEntropy_strictAntiOn.antitoneOn
        (⟨by linarith [hx.1], hx.2.le⟩ : x ∈ Icc (2⁻¹ : ℝ) 1) ⟨by linarith [hy.1], hy.2.le⟩ hxy
      linarith
  have h := hconc.2 (⟨le_refl _, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1)
    (⟨by norm_num, le_refl _⟩ : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1)
    (show (0:ℝ) ≤ 2 - 2 * b by linarith) (show (0:ℝ) ≤ 2 * b - 1 by linarith)
    (show (2 - 2 * b) + (2 * b - 1) = (1:ℝ) by ring)
  have e : (2 - 2 * b) • (1 / 2 : ℝ) + (2 * b - 1) • (1 : ℝ) = b := by simp only [smul_eq_mul]; ring
  rw [e] at h
  simp only [hm, smul_eq_mul] at h
  norm_num at h
  rw [one_div, one_div, log_inv, log_inv]
  nlinarith [h]

theorem solution (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (∀ b ∈ Set.Ico (1 / 2 : ℝ) 1,
      2 * (a - b) ^ 2 / Real.log 2 ≤ KramerSaglam.D2 a b ∧
        KramerSaglam.D2 a b ≤ Real.log (1 / b) / ((1 - b) ^ 2 * Real.log 2) * (a - b) ^ 2) ∧
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, 2 * (a - b) ^ 2 / Real.log 2 ≤ KramerSaglam.D2 a b) ∧
    (∀ b ∈ Set.Ioo (0 : ℝ) (1 / 2),
      KramerSaglam.D2 a b ≤ Real.log (1 / (1 - b)) / (b ^ 2 * Real.log 2) * (a - b) ^ 2) := by
  obtain ⟨ha0, ha1⟩ := ha
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lower : ∀ b ∈ Set.Ioo (0 : ℝ) 1, 2 * (a - b) ^ 2 / Real.log 2 ≤ KramerSaglam.D2 a b :=
    fun b hb => div_le_div_of_nonneg_right (kl_pinsker a b ha0 ha1 hb.1 hb.2) hl.le
  refine ⟨fun b hb => ⟨lower b ⟨by linarith [hb.1], hb.2⟩, ?_⟩, lower, fun b hb => ?_⟩
  · obtain ⟨hb0, hb1⟩ := hb
    have hb1' : 0 < 1 - b := by linarith
    have hc := kl_compare b hb0 hb1
    have hr : log (1 / (1 - b)) / b ^ 2 ≤ log (1 / b) / (1 - b) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hv := kl_conv a b ha0 ha1 (by linarith) hb1
    have hD : a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b)) ≤
        log (1 / b) / (1 - b) ^ 2 * (a - b) ^ 2 := by
      refine hv.trans ?_
      have : (1 - a) * (log (1 / (1 - b)) / b ^ 2) ≤ (1 - a) * (log (1 / b) / (1 - b) ^ 2) :=
        mul_le_mul_of_nonneg_left hr (by linarith)
      nlinarith [sq_nonneg (a - b)]
    unfold KramerSaglam.D2
    calc _ ≤ log (1 / b) / (1 - b) ^ 2 * (a - b) ^ 2 / Real.log 2 :=
          div_le_div_of_nonneg_right hD hl.le
      _ = _ := by field_simp
  · obtain ⟨hb0, hb1⟩ := hb
    have hb1' : 0 < 1 - b := by linarith
    have hc := kl_compare (1 - b) (by linarith) (by linarith)
    rw [sub_sub_cancel] at hc
    have hr : log (1 / b) / (1 - b) ^ 2 ≤ log (1 / (1 - b)) / b ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hv := kl_conv a b ha0 ha1 hb0 (by linarith)
    have hD : a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b)) ≤
        log (1 / (1 - b)) / b ^ 2 * (a - b) ^ 2 := by
      refine hv.trans ?_
      have : a * (log (1 / b) / (1 - b) ^ 2) ≤ a * (log (1 / (1 - b)) / b ^ 2) :=
        mul_le_mul_of_nonneg_left hr ha0
      nlinarith [sq_nonneg (a - b)]
    unfold KramerSaglam.D2
    calc _ ≤ log (1 / (1 - b)) / b ^ 2 * (a - b) ^ 2 / Real.log 2 :=
          div_le_div_of_nonneg_right hD hl.le
      _ = _ := by field_simp
