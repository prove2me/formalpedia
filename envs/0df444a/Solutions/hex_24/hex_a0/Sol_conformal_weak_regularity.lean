-- Prove2me | solution 1 for conformal_weak_regularity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:36.625962+00:00
-- url     : https://prove2.me/submissions/c6724841-7919-4c3b-83ec-1ccb6f70c95c

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_7f.hex_4f.Thm_disk_weak_regularity
public import Theorems.hex_19.hex_84.Thm_laplacian_comp_holomorphic
public import Theorems.hex_1b.hex_b4.Thm_integral_image_holomorphic
public import Theorems.hex_6b.hex_65.Thm_ae_image_holomorphic
public import Theorems.hex_e9.hex_c3.Thm_memLp_comp_holomorphic
public import Theorems.hex_ff.hex_7a.Thm_deriv_ne_zero_of_injOn
public import Theorems.hex_6a.hex_e9.Thm_exists_holomorphic_inverse
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {R0 : ℝ} (hR0 : 1 < R0) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 R0)) (hinj : InjOn G (ball 0 R0)) {k : ℝ} {u : ℂ → ℝ}
    (hum : StronglyMeasurable u) (hu : MemLp u 2 (volume.restrict (G '' ball 0 1)))
    (hw : WeakDirichletHelmholtz G 1 k u) :
    ∃ (V : Set ℂ) (φ : ℂ → ℝ), IsOpen V ∧ G '' closedBall 0 1 ⊆ V ∧ ContDiffOn ℝ 1 φ V ∧
      ContDiffOn ℝ 2 φ (G '' ball 0 1) ∧
      (∀ z ∈ G '' ball 0 1, Laplacian.laplacian φ z + k ^ 2 * φ z = 0) ∧
      (∀ z ∈ G '' sphere 0 1, φ z = 0) ∧ u =ᵐ[volume.restrict (G '' ball 0 1)] φ := by
  set B := ball (0 : ℂ) R0
  have hBo : IsOpen B := isOpen_ball
  have hBc : IsPreconnected B := (convex_ball _ _).isPreconnected
  have hD1 : ball (0 : ℂ) 1 ⊆ B := ball_subset_ball hR0.le
  have hcl1 : closedBall (0 : ℂ) 1 ⊆ B := closedBall_subset_ball hR0
  obtain ⟨g, hgd, -, hgG, -⟩ := exists_holomorphic_inverse hBo hBc hG hinj
  have hΩ1 : IsOpen (G '' B) :=
    isOpen_image_of_injOn hBo hBc hG hinj subset_rfl hBo
  have hΩ : IsOpen (G '' ball 0 1) :=
    isOpen_image_of_injOn hBo hBc hG hinj hD1 isOpen_ball
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) g (G '' B) := (hgd.contDiffOn hΩ1).restrict_scalars ℝ
  have hG'd : DifferentiableOn ℂ (deriv G) B := hG.deriv hBo
  have hne : ∀ η ∈ B, deriv G η ≠ 0 := fun η hη =>
    deriv_ne_zero_of_injOn hBo hG hinj hη
  set ρw : ℂ → ℝ := fun η => ‖deriv G η‖ ^ 2
  have hρ : ContDiffOn ℝ 1 ρw (ball 0 1) :=
    ((contDiff_norm_sq ℝ).comp_contDiffOn
      ((hG'd.contDiffOn hBo (n := 1)).restrict_scalars ℝ)).mono hD1
  have hG'c : ContinuousOn (deriv G) (closedBall 0 1) := hG'd.continuousOn.mono hcl1
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hG'c
  have hρb : ∀ z ∈ ball (0 : ℂ) 1, |ρw z| ≤ M0 ^ 2 := fun z hz => by
    simp only [ρw, abs_pow, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM0 z (ball_subset_closedBall hz)) 2
  obtain ⟨η0, hη0, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one) (continuous_norm.comp_continuousOn hG'c)
  have hc : 0 < ‖deriv G η0‖ := norm_pos_iff.2 (hne η0 (hcl1 hη0))
  have hcG : ∀ η ∈ ball (0 : ℂ) 1, ‖deriv G η0‖ ≤ ‖deriv G η‖ := fun η hη =>
    hmin (ball_subset_closedBall hη)
  have hv : MemLp (u ∘ G) 2 (volume.restrict (ball 0 1)) :=
    memLp_comp_holomorphic isOpen_ball (hG.mono hD1) (hinj.mono hD1) hc hcG hum hu
  have hdw : DiskWeak ρw k (u ∘ G) := by
    intro W' Wt hW'o hW'sub hWt hWt0
    set V0 := G '' (B ∩ W')
    have hV0o : IsOpen V0 := isOpen_image_of_injOn hBo hBc hG hinj
      inter_subset_left (hBo.inter hW'o)
    have hV0sub : G '' closedBall 0 1 ⊆ V0 := image_mono (subset_inter hcl1 hW'sub)
    have hV0B : V0 ⊆ G '' B := image_mono inter_subset_left
    have hmaps : MapsTo g V0 W' := by
      rintro _ ⟨η, hη, rfl⟩; rw [hgG η hη.1]; exact hη.2
    have hws : ContDiffOn ℝ (⊤ : ℕ∞) (Wt ∘ g) V0 := hWt.comp (hgs.mono hV0B) hmaps
    have h0 := hw V0 (Wt ∘ g) hV0o hV0sub hws (by
      rintro _ ⟨η, hη, rfl⟩
      simp only [Function.comp_apply, hgG η (hcl1 (sphere_subset_closedBall hη))]
      exact hWt0 η hη)
    rw [integral_image_holomorphic isOpen_ball (hG.mono hD1) (hinj.mono hD1)] at h0
    refine Eq.trans ?_ h0
    refine setIntegral_congr_fun measurableSet_ball fun η hη => ?_
    have hηB := hD1 hη
    have hηW : η ∈ W' := hW'sub (ball_subset_closedBall hη)
    have hev : Wt =ᶠ[𝓝 η] (Wt ∘ g) ∘ G := by
      filter_upwards [(hBo.inter hW'o).mem_nhds ⟨hηB, hηW⟩] with y hy
      simp [Function.comp, hgG y hy.1]
    have hGη : G η ∈ V0 := ⟨η, ⟨hηB, hηW⟩, rfl⟩
    have hC2 : ContDiffAt ℝ 2 (Wt ∘ g) (G η) :=
      (hws.contDiffAt (hV0o.mem_nhds hGη)).of_le (by norm_cast)
    have hL := (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds
    rw [laplacian_comp_holomorphic hBo hηB hG hC2] at hL
    simp only [Function.comp_apply, hgG η hηB] at hL ⊢
    rw [hL]
    ring
  obtain ⟨Φ, hΦ1, hΦint, hΦ0, hΦae⟩ := disk_weak_regularity hρ hρb hv hdw
  have hgC : ∀ z ∈ G '' B, ContDiffAt ℝ 2 g z := fun z hz =>
    (hgs.contDiffAt (hΩ1.mem_nhds hz)).of_le (by norm_cast)
  refine ⟨G '' B, Φ ∘ g, hΩ1, image_mono hcl1,
    hΦ1.comp_contDiffOn (hgs.of_le (by norm_cast)), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨η, hη, rfl⟩
    have hΦη : ContDiffAt ℝ 2 Φ (g (G η)) := by rw [hgG η (hD1 hη)]; exact (hΦint η hη).1
    exact (hΦη.comp (G η) (hgC _ ⟨η, hD1 hη, rfl⟩)).contDiffWithinAt
  · rintro _ ⟨η, hη, rfl⟩
    have hηB := hD1 hη
    have hΦη : ContDiffAt ℝ 2 Φ (g (G η)) := by rw [hgG η hηB]; exact (hΦint η hη).1
    rw [laplacian_comp_holomorphic hΩ1 ⟨η, hηB, rfl⟩ hgd hΦη]
    simp only [Function.comp_apply, hgG η hηB]
    have hGd : HasDerivAt G (deriv G η) η := (hG.differentiableAt (hBo.mem_nhds hηB)).hasDerivAt
    have hgdd : HasDerivAt g (deriv g (G η)) (G η) :=
      (hgd.differentiableAt (hΩ1.mem_nhds ⟨η, hηB, rfl⟩)).hasDerivAt
    have hcomp := hgdd.comp η hGd
    have hid : HasDerivAt (g ∘ G) 1 η := by
      refine (hasDerivAt_id η).congr_of_eventuallyEq ?_
      filter_upwards [hBo.mem_nhds hηB] with y hy
      simp [hgG y hy]
    have h1 : deriv g (G η) * deriv G η = 1 := hcomp.unique hid
    have h2 : ‖deriv g (G η)‖ ^ 2 * ‖deriv G η‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, h1, norm_one, one_pow]
    have h3 := (hΦint η hη).2
    simp only [ρw] at h3
    linear_combination ‖deriv g (G η)‖ ^ 2 * h3 - k ^ 2 * Φ η * h2
  · rintro _ ⟨η, hη, rfl⟩
    simp only [Function.comp_apply, hgG η (hcl1 (sphere_subset_closedBall hη))]
    exact hΦ0 η hη
  · exact ae_image_holomorphic measurableSet_ball hΩ.measurableSet
      ((hG.mono hD1).restrictScalars ℝ) (fun η hη => hgG η (hD1 hη)) hΦae
