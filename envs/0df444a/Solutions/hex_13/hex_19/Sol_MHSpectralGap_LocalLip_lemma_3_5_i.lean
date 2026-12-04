-- Prove2me | solution 1 for MHSpectralGap.LocalLip.lemma_3_5_i
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:50:29.533962+00:00
-- url     : https://prove2.me/submissions/4e0c953a-5973-4721-8b9c-2c6e5817cb0b

import Mathlib
import Definitions.hex_21.hex_c1.Def_MHSpectralGap_LocalLip_PathMetric

open MHSpectralGap.LocalLip

lemma mh35_dist_left {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (T : ℝ) (ψ : ℝ → H) (hψ : ψ ∈ pathSet x y T) (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
    ‖ψ t - x‖ ≤ t := by
  obtain ⟨h0, -, hc, hd⟩ := hψ
  have hcont : ContinuousOn ψ (Set.Icc 0 T) := hc.continuousOn
  have hdiff : ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ ψ s := fun s hs =>
    (hc.differentiableOn one_ne_zero s (Set.Ioo_subset_Icc_self hs)).differentiableAt
      (Icc_mem_nhds hs.1 hs.2)
  let g : ℝ → H := fun u => ψ (t - u)
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment (f := g) (a := 0) (b := t)
    (f' := fun u => -deriv ψ (t - u)) (C := 1)
    (by
      refine hcont.comp (continuousOn_const.sub continuousOn_id) ?_
      intro u hu; simp only [Set.mem_Icc] at hu ⊢; constructor <;> linarith [ht.2])
    (by
      intro u hu
      have hs : t - u ∈ Set.Ioo 0 T := by
        simp only [Set.mem_Ico] at hu; constructor <;> linarith [ht.2]
      have h2 : HasDerivAt (fun v : ℝ => t - v) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub t
      have := HasDerivAt.scomp u (hdiff _ hs).hasDerivAt h2
      simpa [g, Function.comp_def] using this.hasDerivWithinAt)
    (by
      intro u hu
      have hs : t - u ∈ Set.Ioo 0 T := by
        simp only [Set.mem_Ico] at hu; constructor <;> linarith [ht.2]
      simp [norm_neg, hd _ hs])
    t ⟨ht.1.le, le_rfl⟩
  simpa [g, h0, norm_sub_rev] using key

lemma mh35_dist_right {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (T : ℝ) (ψ : ℝ → H) (hψ : ψ ∈ pathSet x y T) (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
    ‖y - ψ t‖ ≤ T - t := by
  obtain ⟨-, h1, hc, hd⟩ := hψ
  have hcont : ContinuousOn ψ (Set.Icc 0 T) := hc.continuousOn
  have hdiff : ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ ψ s := fun s hs =>
    (hc.differentiableOn one_ne_zero s (Set.Ioo_subset_Icc_self hs)).differentiableAt
      (Icc_mem_nhds hs.1 hs.2)
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment (f := ψ) (a := t) (b := T)
    (f' := deriv ψ) (C := 1)
    (hcont.mono (Set.Icc_subset_Icc ht.1.le le_rfl))
    (by
      intro u hu
      have hs : u ∈ Set.Ioo 0 T := ⟨lt_of_lt_of_le ht.1 hu.1, hu.2⟩
      exact (hdiff _ hs).hasDerivAt.hasDerivWithinAt)
    (by
      intro u hu
      have hs : u ∈ Set.Ioo 0 T := ⟨lt_of_lt_of_le ht.1 hu.1, hu.2⟩
      rw [hd _ hs])
    T ⟨ht.2.le, le_rfl⟩
  simpa [h1] using key

theorem solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) (x y : H) (T : ℝ) (hT : 0 ≤ T) (ψ : ℝ → H)
    (hψ : ψ ∈ pathSet x y T)
    (hcost : (1 / ε) * ∫ t in (0)..T, Real.exp (η * ‖ψ t‖) < 1) :
    T ≤ Jlen η ε x y ∧ Jlen η ε x y ≤ ε := by
  have hcont : ContinuousOn ψ (Set.Icc 0 T) := hψ.2.2.1.continuousOn
  have hint : IntervalIntegrable (fun t => Real.exp (η * ‖ψ t‖)) MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    exact (continuous_const.mul continuous_norm).rexp.comp_continuousOn hcont |>.congr
      (fun _ _ => rfl)
  have hI : ∫ t in (0)..T, Real.exp (η * ‖ψ t‖) < ε := by
    rw [one_div, inv_mul_lt_iff₀ hε, mul_one] at hcost; exact hcost
  set m := max (max ‖x‖ ‖y‖ - ε) 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  have hJ : Jlen η ε x y = ε * Real.exp (-(η * m)) := rfl
  have hJle : Jlen η ε x y ≤ ε := by
    rw [hJ]
    have : Real.exp (-(η * m)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  refine ⟨?_, hJle⟩
  -- first `T < ε`
  have hTε : T < ε := by
    have : ∫ t in (0)..T, (1 : ℝ) ≤ ∫ t in (0)..T, Real.exp (η * ‖ψ t‖) :=
      intervalIntegral.integral_mono_on hT intervalIntegrable_const hint
        (fun t _ => Real.one_le_exp (by positivity))
    simp at this; linarith
  have hbound : ∀ t ∈ Set.Ioo 0 T, Real.exp (η * m) ≤ Real.exp (η * ‖ψ t‖) := by
    intro t ht
    have h1 := mh35_dist_left x y T ψ hψ t ht
    have h2 := mh35_dist_right x y T ψ hψ t ht
    have hx : ‖x‖ - t ≤ ‖ψ t‖ := by
      have := norm_sub_norm_le x (x - ψ t); rw [norm_sub_rev] at h1
      simp at this; linarith
    have hy : ‖y‖ - (T - t) ≤ ‖ψ t‖ := by
      have := norm_sub_norm_le y (y - ψ t); simp at this; linarith
    have : m ≤ ‖ψ t‖ := by
      refine max_le ?_ (norm_nonneg _)
      refine (sub_le_iff_le_add.mpr (max_le ?_ ?_)) <;> linarith [ht.1, ht.2]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left this hη.le)
  have : ∫ t in (0)..T, Real.exp (η * m) ≤ ∫ t in (0)..T, Real.exp (η * ‖ψ t‖) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hT intervalIntegrable_const hint hbound
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  rw [hJ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith
