-- Prove2me | solution 1 for LeeYangGap.SpectralGap.hurwitz_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:12:22.886451+00:00
-- url     : https://prove2.me/submissions/de9eb24f-4877-4d03-8b63-19f8ca64b096

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

open Filter Topology Metric in
theorem solution (F : ℝ → ℂ → ℂ) (R : ℝ)
    (hcont : Continuous (fun p : ℝ × ℂ => F p.1 p.2))
    (hdiff : ∀ s : ℝ, Differentiable ℂ (F s))
    (hne : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ < R → F s z ≠ 0)
    (h0 : F 1 0 ≠ 0) :
    ∀ z : ℂ, ‖z‖ < R → F 1 z ≠ 0 := by
  intro c hc hFc
  -- isolated zero of the entire function F 1 at c
  have han : AnalyticAt ℂ (F 1) c := (hdiff 1).analyticAt c
  have hiso : ∀ᶠ z in 𝓝[≠] c, F 1 z ≠ 0 := by
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have hon : AnalyticOnNhd ℂ (F 1) Set.univ := fun z _ => (hdiff 1).analyticAt z
      have := hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ c) h (Set.mem_univ (0 : ℂ))
      exact h0 this
    · exact h
  rw [eventually_nhdsWithin_iff] at hiso
  obtain ⟨δ', hδ', hδ'P⟩ := Metric.eventually_nhds_iff.mp hiso
  set δ : ℝ := min (δ' / 2) ((R - ‖c‖) / 2) with hδdef
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ < δ' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ2 : δ ≤ (R - ‖c‖) / 2 := min_le_right _ _
  have hsph : ∀ z ∈ sphere c δ, F 1 z ≠ 0 := by
    intro z hz
    have hzd : dist z c = δ := hz
    exact hδ'P (by rw [hzd]; exact hδ1) (by
      intro h; rw [Set.mem_singleton_iff] at h; subst h; simp at hzd; linarith)
  have hball : ∀ z ∈ closedBall c δ, ‖z‖ < R := by
    intro z hz
    have : dist z c ≤ δ := hz
    have h1 : ‖z‖ ≤ ‖c‖ + dist z c := by
      rw [dist_eq_norm]; linarith [norm_sub_norm_le z c]
    linarith
  -- minimum of ‖F 1‖ on the sphere
  have hK : IsCompact (sphere c δ) := isCompact_sphere c δ
  have hKne : (sphere c δ).Nonempty := NormedSpace.sphere_nonempty.mpr hδpos.le
  have hcont1 : Continuous (F 1) := (hdiff 1).continuous
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne (hcont1.norm.continuousOn)
  set m : ℝ := ‖F 1 z₀‖ with hm
  have hmpos : 0 < m := norm_pos_iff.mpr (hsph z₀ hz₀)
  have hmle : ∀ z ∈ sphere c δ, m ≤ ‖F 1 z‖ := fun z hz => hmin hz
  -- uniform approximation near s = 1
  have hG : Continuous (fun p : ℝ × ℂ => F p.1 p.2 - F 1 p.2) :=
    hcont.sub (hcont1.comp continuous_snd)
  have hunif : ∀ᶠ s in 𝓝 (1 : ℝ), ∀ z ∈ sphere c δ, ‖F s z - F 1 z‖ < m / 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro z _
    have hc' := hG.continuousAt (x := ((1 : ℝ), z))
    have h00 : F (1, z).1 (1, z).2 - F 1 (1, z).2 = 0 := by simp
    have := hc'.eventually (Metric.ball_mem_nhds (F (1, z).1 (1, z).2 - F 1 (1, z).2)
      (half_pos hmpos))
    filter_upwards [this] with p hp
    rw [h00, dist_zero_right] at hp
    exact hp
  have hcent : ∀ᶠ s in 𝓝 (1 : ℝ), ‖F s c‖ < m / 2 := by
    have hcc : Continuous (fun s : ℝ => F s c) :=
      hcont.comp (continuous_id.prodMk continuous_const)
    have := hcc.continuousAt (x := (1 : ℝ)) |>.eventually
      (Metric.ball_mem_nhds (F 1 c) (half_pos hmpos))
    filter_upwards [this] with s hs
    rw [hFc, dist_zero_right] at hs
    exact hs
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
    ((hunif.and hcent).filter_mono nhdsWithin_le_nhds |>.and hIoo).exists
  -- F s nonvanishing on the closed disc
  have hFs : ∀ z ∈ closedBall c δ, F s z ≠ 0 := fun z hz => hne s hs3 z (hball z hz)
  have hdcl : DiffContOnCl ℂ (fun z => (F s z)⁻¹) (ball c δ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hδpos.ne']
    exact ((hdiff s).differentiableOn).inv hFs
  have hbd : ∀ z ∈ frontier (ball c δ), ‖(F s z)⁻¹‖ ≤ 2 / m := by
    intro z hz
    rw [frontier_ball c hδpos.ne'] at hz
    have h1 := hs1 z hz
    have h2 := hmle z hz
    have h3 : m / 2 ≤ ‖F s z‖ := by
      have := norm_sub_norm_le (F 1 z) (F s z)
      rw [norm_sub_rev] at h1
      linarith
    rw [norm_inv]
    rw [inv_le_comm₀ (by linarith) (by positivity)]
    rw [inv_div]; exact h3
  have hcm := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdcl hbd
    (subset_closure (mem_ball_self hδpos))
  have hFsc : F s c ≠ 0 := hFs c (mem_closedBall_self hδpos.le)
  rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hFsc) (by positivity), inv_div] at hcm
  linarith
