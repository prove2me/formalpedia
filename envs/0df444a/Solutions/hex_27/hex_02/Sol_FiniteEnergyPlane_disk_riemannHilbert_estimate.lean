-- Prove2me | solution 1 for FiniteEnergyPlane.disk_riemannHilbert_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T17:36:29.915171+00:00
-- url     : https://prove2.me/submissions/5e84360d-3069-42c3-ad85-5bbb3865bbef

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_7f.hex_99.Thm_FiniteEnergyPlane_eLpNorm_fderiv_le_of_lipschitzWith
import Theorems.hex_0c.hex_60.Thm_FiniteEnergyPlane_dbar_conj_comp_inv_conj
import Theorems.hex_03.hex_2a.Thm_FiniteEnergyPlane_eLpNorm_comp_inv_conj_le
import Theorems.hex_96.hex_2b.Thm_FiniteEnergyPlane_lipschitzWith_of_closedBall_of_compl_ball
import Theorems.hex_3b.hex_00.Thm_FiniteEnergyPlane_lipschitzOnWith_mul_of_bounded
import Theorems.hex_58.hex_e1.Thm_FiniteEnergyPlane_phase_contDiffOn_lipschitzOnWith
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.LinearAlgebra.Complex.FiniteDimensional



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Complex
open scoped ContDiff ENNReal NNReal Real

/-- Leibniz rule for `∂ₛ + i ∂ₜ`. -/
lemma dbar_mul_RH16 {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    fderiv ℝ (fun y => u y * v y) z 1 + I * fderiv ℝ (fun y => u y * v y) z I =
      u z * (fderiv ℝ v z 1 + I * fderiv ℝ v z I) + v z * (fderiv ℝ u z 1 + I * fderiv ℝ u z I) := by
  have h := fderiv_mul hu hv
  change fderiv ℝ (u * v) z 1 + I * fderiv ℝ (u * v) z I = _
  rw [h]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma norm_dbar_le_RH16 (u : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ u z 1 + I * fderiv ℝ u z I‖ ≤ 2 * ‖fderiv ℝ u z‖ := by
  calc ‖fderiv ℝ u z 1 + I * fderiv ℝ u z I‖ ≤ ‖fderiv ℝ u z 1‖ + ‖I * fderiv ℝ u z I‖ :=
        norm_add_le _ _
    _ = ‖fderiv ℝ u z 1‖ + ‖fderiv ℝ u z I‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ‖fderiv ℝ u z‖ + ‖fderiv ℝ u z‖ :=
        add_le_add (by simpa using (fderiv ℝ u z).le_opNorm 1)
          (by simpa using (fderiv ℝ u z).le_opNorm I)
    _ = 2 * ‖fderiv ℝ u z‖ := by ring

theorem disk_riemannHilbert_estimate_aux (p : ℝ) (hp : 1 < p) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (k : ℤ) (hk : HasLoopWind φ k) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiffOn ℝ 1 w (closedBall 0 1) →
      (∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t) →
      eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun z => ds w z + Complex.I * dt w z) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1)) +
          eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  obtain ⟨-, hper, h0, -⟩ := hk
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  obtain ⟨ha_s, ha_n, La, ha_L⟩ := phase_contDiffOn_lipschitzOnWith φ hφ1 hper h0
  set a : ℂ → ℂ := fun z => φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π))) with ha_def
  obtain ⟨A, hA⟩ := eLpNorm_fderiv_le_of_lipschitzWith p hp
  -- the cutoff
  let χb : ContDiffBump (0 : ℂ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  set χ : ℂ → ℝ := fun z => χb z with hχ_def
  have hχ_cd : ContDiff ℝ ∞ χ := χb.contDiff
  have hχ_cs : HasCompactSupport χ := χb.hasCompactSupport
  obtain ⟨Kχ, hχL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχ_cs hχ_cd (by simp)
  have hχ1 : ∀ z, ‖z‖ ≤ 1 → χ z = 1 := fun z hz =>
    χb.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right] using hz)
  have hχ0 : ∀ z, 3 / 2 ≤ ‖z‖ → χ z = 0 := by
    intro z hz
    have : z ∉ Function.support χ := by
      change z ∉ Function.support χb
      rw [χb.support_eq]
      simpa [mem_ball, dist_zero_right] using hz
    simpa using this
  have hχb : ∀ z, ‖(χ z : ℂ)‖ ≤ 1 := by
    intro z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg χb.nonneg]
    exact χb.le_one
  -- the Lipschitz constant of `χ` as a complex map
  have hχcL : LipschitzWith Kχ (fun z => (χ z : ℂ)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
    exact hχL.dist_le_mul x y
  have hχc_d : ∀ z, DifferentiableAt ℝ (fun z => (χ z : ℂ)) z := fun z =>
    (Complex.ofRealCLM.differentiableAt).comp z ((hχ_cd.differentiable (by simp)) z)
  set C₁ : ℝ≥0 := 2 * Kχ + 2 * La with hC₁
  refine ⟨A * (17 + 16 * C₁), fun w hw hbd => ?_⟩
  -- the inversion
  set σ : ℂ → ℂ := fun z => (starRingEnd ℂ z)⁻¹ with hσ_def
  have hσn : ∀ z, ‖σ z‖ = ‖z‖⁻¹ := fun z => by simp [σ, norm_inv]
  have hσ_out : ∀ z, 1 ≤ ‖z‖ → σ z ∈ closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right, hσn]
    exact inv_le_one_of_one_le₀ hz
  have hσ_in : ∀ z, 1 < ‖z‖ → σ z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball, dist_zero_right, hσn]
    exact inv_lt_one_of_one_lt₀ hz
  have hσ_sph : ∀ z, ‖z‖ = 1 → σ z = z := by
    intro z hz
    have : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
    simp only [σ]
    exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact this)
  have hσL : LipschitzOnWith 1 σ (ball (0 : ℂ) 1)ᶜ := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simp only [Set.mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx hy
    have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
    have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; linarith
    have hcx : starRingEnd ℂ x ≠ 0 := by simpa using hx0
    have hcy : starRingEnd ℂ y ≠ 0 := by simpa using hy0
    rw [Complex.dist_eq, Complex.dist_eq, NNReal.coe_one, one_mul]
    have : σ x - σ y = (starRingEnd ℂ (y - x)) / (starRingEnd ℂ x * starRingEnd ℂ y) := by
      simp only [σ, map_sub]; field_simp
    rw [this, norm_div, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_conj,
      norm_sub_rev]
    rw [div_le_iff₀ (by positivity)]
    have hxy1 : 1 ≤ ‖x‖ * ‖y‖ := one_le_mul_of_one_le_of_one_le hx hy
    nlinarith [norm_nonneg (x - y)]
  -- the boundary condition at every point of the circle
  have hsph : ∀ z, ‖z‖ = 1 → a z * starRingEnd ℂ (w z) = w z := by
    intro z hz
    have hzt : ccwLoop 1 (arg z / (2 * π)) = z := by
      simp only [ccwLoop]
      have : ((2 * π * (arg z / (2 * π)) : ℝ) : ℂ) = (arg z : ℂ) := by
        congr 1; field_simp
      rw [this]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz]
    obtain ⟨r, hr⟩ := hbd (arg z / (2 * π))
    rw [hzt] at hr
    rw [hr]
    have hφt : starRingEnd ℂ (φ (arg z / (2 * π))) ≠ 0 := by simpa using h0 _
    simp only [a, Complex.real_smul, map_mul, Complex.conj_ofReal]
    field_simp
  -- properties of `w` on the closed disk
  have hwc : ContinuousOn w (closedBall 0 1) := hw.continuousOn
  obtain ⟨Mw, hMw⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hwc
  have hud : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  obtain ⟨Dw, hDw⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hw.continuousOn_fderivWithin hud le_rfl)
  have hwL : LipschitzOnWith (Dw.toNNReal) w (closedBall 0 1) :=
    (convex_closedBall 0 1).lipschitzOnWith_of_nnnorm_fderivWithin_le (hw.differentiableOn (by norm_num))
      (fun z hz => by
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact (hDw z hz).trans (Real.le_coe_toNNReal _))
  have hw_d : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ w z := fun z hz =>
    (hw.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hz)
      ball_subset_closedBall)).differentiableAt (by norm_num)
  -- the extension
  set E : ℂ → ℂ := fun z => (χ z : ℂ) * (a z * starRingEnd ℂ (w (σ z))) with hE_def
  set F : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then w z else E z with hF_def
  have hFw : ∀ z, ‖z‖ ≤ 1 → F z = w z := fun z hz => by simp [F, hz]
  have hFE : ∀ z, 1 ≤ ‖z‖ → F z = E z := by
    intro z hz
    rcases hz.lt_or_eq with hz | hz
    · simp [F, not_le.2 hz]
    · have h1 : ‖z‖ = 1 := hz.symm
      simp only [F, E, h1, le_refl, if_true, hχ1 z h1.le, Complex.ofReal_one, one_mul,
        hσ_sph z h1]
      exact (hsph z h1).symm
  -- Lipschitz bounds
  set Mw' : ℝ≥0 := ⟨max Mw 0, le_max_right _ _⟩
  have hG_L : LipschitzOnWith (Dw.toNNReal) (fun z => starRingEnd ℂ (w (σ z)))
      (ball (0 : ℂ) 1)ᶜ := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hx' : 1 ≤ ‖x‖ := by simpa using hx
    have hy' : 1 ≤ ‖y‖ := by simpa using hy
    rw [Complex.dist_eq, ← map_sub, Complex.norm_conj, ← Complex.dist_eq]
    calc dist (w (σ x)) (w (σ y)) ≤ Dw.toNNReal * dist (σ x) (σ y) :=
          hwL.dist_le_mul _ (hσ_out x hx') _ (hσ_out y hy')
      _ ≤ Dw.toNNReal * dist x y := by
          gcongr
          simpa using hσL.dist_le_mul x hx y hy
  have hG_b : ∀ z ∈ (ball (0 : ℂ) 1)ᶜ, ‖starRingEnd ℂ (w (σ z))‖ ≤ Mw' := by
    intro z hz
    have hz' : 1 ≤ ‖z‖ := by simpa using hz
    rw [Complex.norm_conj]
    exact (hMw _ (hσ_out z hz')).trans (le_max_left _ _)
  have haG := lipschitzOnWith_mul_of_bounded (Mu := 1) ha_L hG_L
    (fun z _ => by rw [ha_n]; simp) hG_b
  have hE_L := lipschitzOnWith_mul_of_bounded (Mu := 1) (hχcL.lipschitzOnWith) haG
    (fun z _ => by simpa using hχb z) (fun z hz => by
      rw [norm_mul, ha_n, one_mul]; exact hG_b z hz)
  obtain ⟨KE, hE_L⟩ : ∃ KE, LipschitzOnWith KE E (ball (0 : ℂ) 1)ᶜ := ⟨_, hE_L⟩
  set K : ℝ≥0 := max Dw.toNNReal KE
  have hF_L1 : LipschitzOnWith K F (closedBall 0 1) := by
    refine LipschitzOnWith.weaken ?_ (le_max_left _ _)
    intro x hx y hy
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    have hy' : ‖y‖ ≤ 1 := by simpa using hy
    rw [hFw x hx', hFw y hy']
    exact hwL hx hy
  have hF_L2 : LipschitzOnWith K F (ball 0 1)ᶜ := by
    refine LipschitzOnWith.weaken ?_ (le_max_right _ _)
    intro x hx y hy
    have hx' : 1 ≤ ‖x‖ := by simpa using hx
    have hy' : 1 ≤ ‖y‖ := by simpa using hy
    rw [hFE x hx', hFE y hy']
    exact hE_L hx hy
  have hF_L : LipschitzWith K F := lipschitzWith_of_closedBall_of_compl_ball 0 1 hF_L1 hF_L2
  have hF_0 : ∀ z, 3 / 2 ≤ ‖z‖ → F z = 0 := by
    intro z hz
    rw [hFE z (by linarith)]
    simp [E, hχ0 z hz]
  have hF_cs : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (3 / 2)) fun z hz => ?_
    simp only [mem_closedBall, dist_zero_right, not_le] at hz
    exact hF_0 z hz.le
  have hmain := hA K F hF_L hF_cs
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  -- the left side
  have hball_eq : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ F z = fderiv ℝ w z := by
    intro z hz
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact hFw y (by rw [mem_ball, dist_zero_right] at hy; exact hy.le)
  have hLHS : eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
      eLpNorm (fun z => fderiv ℝ F z) (ENNReal.ofReal p) volume := by
    calc eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))
        = eLpNorm (fun z => fderiv ℝ F z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
          apply eLpNorm_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
          exact (hball_eq z hz).symm
      _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self
  -- pointwise bound for `∂̄F`
  set dbw : ℂ → ℂ := fun z => fderiv ℝ w z 1 + I * fderiv ℝ w z I with hdbw
  set Ann : Set ℂ := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} with hAnn
  have hAnn_m : MeasurableSet Ann :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  set g₁ : ℂ → ℝ := (ball (0 : ℂ) 1).indicator (fun z => ‖dbw z‖)
  set g₂ : ℂ → ℝ := Ann.indicator (fun z => ‖w (σ z)‖)
  set g₃ : ℂ → ℝ := Ann.indicator (fun z => ‖dbw (σ z)‖)
  have hg₁ : ∀ z, 0 ≤ g₁ z := fun z => Set.indicator_nonneg (fun _ _ => norm_nonneg _) z
  have hg₂ : ∀ z, 0 ≤ g₂ z := fun z => Set.indicator_nonneg (fun _ _ => norm_nonneg _) z
  have hg₃ : ∀ z, 0 ≤ g₃ z := fun z => Set.indicator_nonneg (fun _ _ => norm_nonneg _) z
  have hpt : ∀ z, ‖z‖ ≠ 1 →
      ‖fderiv ℝ F z 1 + I * fderiv ℝ F z I‖ ≤ g₁ z + (C₁ : ℝ) * g₂ z + g₃ z := by
    intro z hz1
    by_cases h1 : ‖z‖ < 1
    · have hzb : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball, dist_zero_right]; exact h1
      have hzA : z ∉ Ann := fun h => by linarith [h.1]
      simp only [g₁, g₂, g₃, Set.indicator_of_mem hzb, Set.indicator_of_notMem hzA, mul_zero,
        add_zero, hball_eq z hzb, dbw, le_refl]
    have h1' : 1 < ‖z‖ := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hz1)
    have hzb : z ∉ ball (0 : ℂ) 1 := by rw [mem_ball, dist_zero_right]; exact h1
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at h1'; linarith
    by_cases h2 : ‖z‖ < 2
    · have hzA : z ∈ Ann := ⟨h1', h2⟩
      simp only [g₁, g₂, g₃, Set.indicator_of_mem hzA, Set.indicator_of_notMem hzb, zero_add]
      have hFE_ev : F =ᶠ[𝓝 z] E := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1'] with y hy
        exact hFE y (le_of_lt hy)
      rw [hFE_ev.fderiv_eq]
      have hda : DifferentiableAt ℝ a z :=
        ((ha_s.differentiableOn (by norm_num)) z hz0).differentiableAt
          (isOpen_compl_singleton.mem_nhds hz0)
      obtain ⟨hdG, hdbG⟩ := dbar_conj_comp_inv_conj w z hz0 (hw_d _ (hσ_in z h1'))
      have hdaG : DifferentiableAt ℝ (fun y => a y * starRingEnd ℂ (w (σ y))) z :=
        hda.mul hdG
      have hE1 := dbar_mul_RH16 (hχc_d z) hdaG
      have hE2 := dbar_mul_RH16 hda hdG
      change ‖fderiv ℝ (fun y => (χ y : ℂ) * (a y * starRingEnd ℂ (w (σ y)))) z 1 +
          I * fderiv ℝ (fun y => (χ y : ℂ) * (a y * starRingEnd ℂ (w (σ y)))) z I‖ ≤ _
      rw [hE1, hE2]
      have hfa : ‖fderiv ℝ a z‖ ≤ La :=
        norm_fderiv_le_of_lipschitzOn ℝ
          (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds h1')
            (fun y hy => by simp only [Set.mem_compl_iff, mem_ball, dist_zero_right, not_lt];
                            exact le_of_lt hy)) ha_L
      have hfχ : ‖fderiv ℝ (fun y => (χ y : ℂ)) z‖ ≤ Kχ := norm_fderiv_le_of_lipschitz ℝ hχcL
      have hGn : ‖starRingEnd ℂ (w (σ z))‖ = ‖w (σ z)‖ := Complex.norm_conj _
      have hdbGn : ‖fderiv ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z 1 +
          I * fderiv ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z I‖ ≤ ‖dbw (σ z)‖ := by
        rw [hdbG, norm_mul, norm_neg, norm_pow, norm_inv, Complex.norm_conj, Complex.norm_conj]
        have : (‖z‖⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1'.le)
        calc (‖z‖⁻¹) ^ 2 * ‖fderiv ℝ w (starRingEnd ℂ z)⁻¹ 1 + I * fderiv ℝ w (starRingEnd ℂ z)⁻¹ I‖
            ≤ 1 * ‖fderiv ℝ w (starRingEnd ℂ z)⁻¹ 1 + I * fderiv ℝ w (starRingEnd ℂ z)⁻¹ I‖ := by
              gcongr
          _ = ‖dbw (σ z)‖ := one_mul _
      have hda2 := (norm_dbar_le_RH16 a z).trans (by linarith : 2 * ‖fderiv ℝ a z‖ ≤ 2 * La)
      have hdχ2 := (norm_dbar_le_RH16 (fun y => (χ y : ℂ)) z).trans
        (by linarith : 2 * ‖fderiv ℝ (fun y => (χ y : ℂ)) z‖ ≤ 2 * Kχ)
      have hχz := hχb z
      have han := ha_n z
      calc ‖(χ z : ℂ) * (a z * (fderiv ℝ (fun y => starRingEnd ℂ (w (σ y))) z 1 +
              I * fderiv ℝ (fun y => starRingEnd ℂ (w (σ y))) z I) +
            starRingEnd ℂ (w (σ z)) * (fderiv ℝ a z 1 + I * fderiv ℝ a z I)) +
          a z * starRingEnd ℂ (w (σ z)) *
            (fderiv ℝ (fun y => (χ y : ℂ)) z 1 + I * fderiv ℝ (fun y => (χ y : ℂ)) z I)‖
          ≤ 1 * (1 * ‖dbw (σ z)‖ + ‖w (σ z)‖ * (2 * La)) + 1 * ‖w (σ z)‖ * (2 * Kχ) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul]
              refine mul_le_mul hχz ((norm_add_le _ _).trans (add_le_add ?_ ?_))
                (norm_nonneg _) zero_le_one
              · rw [norm_mul, han]; exact mul_le_mul_of_nonneg_left hdbGn zero_le_one
              · rw [norm_mul, hGn]; exact mul_le_mul_of_nonneg_left hda2 (norm_nonneg _)
            · rw [norm_mul, norm_mul, han, hGn]
              exact mul_le_mul_of_nonneg_left hdχ2 (by positivity)
        _ = (C₁ : ℝ) * ‖w (σ z)‖ + ‖dbw (σ z)‖ := by rw [hC₁]; push_cast; ring
    · have hzA : z ∉ Ann := fun h => h2 h.2
      have hF0_ev : F =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show (3 / 2 : ℝ) < ‖z‖ by linarith [not_lt.1 h2])] with y hy
        exact hF_0 y hy.le
      rw [hF0_ev.fderiv_eq]
      simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply, mul_zero, add_zero,
        norm_zero]
      exact add_nonneg (add_nonneg (hg₁ z) (mul_nonneg C₁.2 (hg₂ z))) (hg₃ z)
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), ‖z‖ ≠ 1 := by
    have := measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere (volume : Measure ℂ) 0 1)
    filter_upwards [this] with z hz
    simpa [mem_sphere, dist_zero_right] using hz
  -- measurability
  have hdbw_m : Measurable dbw :=
    (measurable_fderiv_apply_const ℝ w 1).add
      (measurable_const.mul (measurable_fderiv_apply_const ℝ w I))
  have hσ_m : Measurable σ := (Complex.continuous_conj.measurable).inv
  have hg₁_m : AEStronglyMeasurable g₁ volume :=
    (hdbw_m.norm.indicator measurableSet_ball).aestronglyMeasurable
  have hg₃_m : AEStronglyMeasurable g₃ volume :=
    (((hdbw_m.comp hσ_m).norm).indicator hAnn_m).aestronglyMeasurable
  have hg₂_m : AEStronglyMeasurable g₂ volume := by
    refine (aestronglyMeasurable_indicator_iff hAnn_m).2 ?_
    refine ContinuousOn.aestronglyMeasurable ?_ hAnn_m
    have hσc : ContinuousOn σ Ann :=
      (Complex.continuous_conj.continuousOn).inv₀ fun z hz => by
        have : z ≠ 0 := by
          intro h; have h' := hz.1; rw [h, norm_zero] at h'; linarith
        simpa using this
    exact (hwc.comp hσc fun z hz => hσ_out z hz.1.le).norm
  -- `L^p` bounds
  have hI₂ : eLpNorm g₂ (ENNReal.ofReal p) volume ≤
      16 * eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hAnn_m]
    simpa only [eLpNorm_norm] using eLpNorm_comp_inv_conj_le w p hp.le
  have hI₃ : eLpNorm g₃ (ENNReal.ofReal p) volume ≤
      16 * eLpNorm dbw (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hAnn_m]
    simpa only [eLpNorm_norm] using eLpNorm_comp_inv_conj_le dbw p hp.le
  have hI₁ : eLpNorm g₁ (ENNReal.ofReal p) volume =
      eLpNorm dbw (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball, eLpNorm_norm]
  have hRHS : eLpNorm (fun z => fderiv ℝ F z 1 + Complex.I * fderiv ℝ F z Complex.I)
      (ENNReal.ofReal p) volume ≤
      eLpNorm dbw (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
        C₁ * (16 * eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1))) +
        16 * eLpNorm dbw (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
    calc eLpNorm (fun z => fderiv ℝ F z 1 + Complex.I * fderiv ℝ F z Complex.I)
          (ENNReal.ofReal p) volume
        ≤ eLpNorm (fun z => g₁ z + (C₁ : ℝ) * g₂ z + g₃ z) (ENNReal.ofReal p) volume := by
          refine eLpNorm_mono_ae ?_
          filter_upwards [hae] with z hz
          rw [Real.norm_eq_abs]
          exact (hpt z hz).trans (le_abs_self _)
      _ ≤ eLpNorm g₁ (ENNReal.ofReal p) volume +
            eLpNorm (fun z => (C₁ : ℝ) * g₂ z) (ENNReal.ofReal p) volume +
            eLpNorm g₃ (ENNReal.ofReal p) volume := by
          refine (eLpNorm_add_le (hg₁_m.add (hg₂_m.const_mul _)) hg₃_m hp1).trans ?_
          gcongr
          exact eLpNorm_add_le hg₁_m (hg₂_m.const_mul _) hp1
      _ = eLpNorm g₁ (ENNReal.ofReal p) volume +
            C₁ * eLpNorm g₂ (ENNReal.ofReal p) volume +
            eLpNorm g₃ (ENNReal.ofReal p) volume := by
          congr 2
          have : (fun z => (C₁ : ℝ) * g₂ z) = (C₁ : ℝ) • g₂ := by ext z; simp
          rw [this, eLpNorm_const_smul]
          congr 1
          simp [Real.enorm_eq_ofReal C₁.2]
      _ ≤ _ := by
          rw [hI₁]
          gcongr
  -- assembly
  set X := eLpNorm dbw (ENNReal.ofReal p) (volume.restrict (ball 0 1))
  set Y := eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1))
  change eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
    ((A * (17 + 16 * C₁) : ℝ≥0) : ℝ≥0∞) * (X + Y)
  calc eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))
      ≤ A * (X + C₁ * (16 * Y) + 16 * X) := hLHS.trans (hmain.trans (by gcongr))
    _ ≤ A * ((17 + 16 * C₁) * (X + Y)) := by
        gcongr
        calc X + C₁ * (16 * Y) + 16 * X = 17 * X + 16 * C₁ * Y := by ring
          _ ≤ 17 * X + 16 * C₁ * Y + (17 * Y + 16 * C₁ * X) := le_self_add
          _ = (17 + 16 * C₁) * (X + Y) := by ring
    _ = ((A * (17 + 16 * C₁) : ℝ≥0) : ℝ≥0∞) * (X + Y) := by push_cast; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (p : ℝ) (hp : 1 < p) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (k : ℤ) (hk : HasLoopWind φ k) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiffOn ℝ 1 w (closedBall 0 1) →
      (∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t) →
      eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun z => ds w z + Complex.I * dt w z) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1)) +
          eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1))) :=
  disk_riemannHilbert_estimate_aux p hp φ hφ k hk
