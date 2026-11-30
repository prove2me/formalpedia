-- Prove2me | solution 1 for integral_helmholtz_zero_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:47.582316+00:00
-- url     : https://prove2.me/submissions/a163a7a6-b8d1-4527-be18-d17765173bde

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_27.hex_40.Thm_exists_scaled_map
public import Theorems.hex_6c.hex_d6.Thm_DiskNice_contDiffAt
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_a6.hex_8e.Thm_exists_bound_closedBall
public import Theorems.hex_8d.hex_a7.Thm_integral_green_disk_zero
public import Theorems.hex_1b.hex_b4.Thm_integral_image_holomorphic
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn
public import Theorems.hex_19.hex_84.Thm_laplacian_comp_holomorphic


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) {rs : ℝ}
    (hrs : 0 < rs) (hDU : closedBall (0 : ℂ) rs ⊆ U) (hF : DifferentiableOn ℂ F U)
    (hinj : InjOn F U) {k : ℝ} {V : Set ℂ} {ψ : ℂ → ℝ} (hV : IsOpen V)
    (hVsub : F '' closedBall 0 rs ⊆ V) (hψ1 : ContDiffOn ℝ 1 ψ V)
    (hψ2 : ContDiffOn ℝ 2 ψ (F '' ball 0 rs))
    (hψH : ∀ z ∈ F '' ball 0 rs, Laplacian.laplacian ψ z + k ^ 2 * ψ z = 0)
    (hd : ∀ z ∈ F '' sphere 0 rs, ψ z = 0 ∧ fderiv ℝ ψ z = 0)
    {W' : Set ℂ} {w : ℂ → ℝ} (hW'o : IsOpen W') (hW'sub : F '' closedBall 0 rs ⊆ W')
    (hw : ContDiffOn ℝ 2 w W') :
    ∫ z in F '' ball 0 rs, ψ z * (Laplacian.laplacian w z + k ^ 2 * w z) = 0 := by
  obtain ⟨R0, hR0, -, hG, hGinj, hball, hcl, hsph⟩ := exists_scaled_map hU hrs hDU hF hinj
  set G : ℂ → ℂ := fun η => F (rs * η)
  set B := ball (0 : ℂ) R0
  have hBo : IsOpen B := isOpen_ball
  have hBc : IsPreconnected B := (convex_ball _ _).isPreconnected
  have hD1 : ball (0 : ℂ) 1 ⊆ B := ball_subset_ball hR0.le
  have hcl1 : closedBall (0 : ℂ) 1 ⊆ B := closedBall_subset_ball hR0
  have hGs : ContDiffOn ℝ 2 G B := (hG.contDiffOn hBo).restrict_scalars ℝ
  have hΩ : IsOpen (F '' ball 0 rs) := by
    rw [← hball]; exact isOpen_image_of_injOn hBo hBc hG hGinj hD1 isOpen_ball
  set O := B ∩ G ⁻¹' (V ∩ W')
  have hOo : IsOpen O := hG.continuousOn.isOpen_inter_preimage hBo (hV.inter hW'o)
  have hGcl : ∀ η ∈ closedBall (0 : ℂ) 1, G η ∈ F '' closedBall 0 rs := fun η hη => by
    rw [← hcl]; exact ⟨η, hη, rfl⟩
  have hDO : closedBall (0 : ℂ) 1 ⊆ O := fun η hη =>
    ⟨hcl1 hη, hVsub (hGcl η hη), hW'sub (hGcl η hη)⟩
  have hGball : ∀ η ∈ ball (0 : ℂ) 1, G η ∈ F '' ball 0 rs := fun η hη => by
    rw [← hball]; exact ⟨η, hη, rfl⟩
  have hΨ1 : ContDiffOn ℝ 1 (ψ ∘ G) O :=
    hψ1.comp ((hGs.of_le (by norm_num)).mono inter_subset_left) fun η hη => hη.2.1
  have hΨ2 : ContDiffOn ℝ 2 (ψ ∘ G) (ball 0 1) := hψ2.comp (hGs.mono hD1) hGball
  have hWd : ContDiffOn ℝ 2 (w ∘ G) O := hw.comp (hGs.mono inter_subset_left) fun η hη => hη.2.2
  have hlapΨ : ∀ η ∈ ball (0 : ℂ) 1, Laplacian.laplacian (ψ ∘ G) η =
      -(k ^ 2 * ‖deriv G η‖ ^ 2 * ψ (G η)) := by
    intro η hη
    rw [laplacian_comp_holomorphic hBo (hD1 hη) hG
      (hψ2.contDiffAt (hΩ.mem_nhds (hGball η hη)))]
    have := hψH _ (hGball η hη)
    linear_combination ‖deriv G η‖ ^ 2 * this
  obtain ⟨AΨ, hAΨ0, hAΨ⟩ := exists_bound_closedBall (hΨ1.continuousOn.mono hDO)
  have hG'c : ContinuousOn (deriv G) (closedBall 0 1) :=
    (hG.deriv hBo).continuousOn.mono hcl1
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hG'c
  have hΔb : ∀ η ∈ ball (0 : ℂ) 1, |Laplacian.laplacian (ψ ∘ G) η| ≤ k ^ 2 * M0 ^ 2 * AΨ := by
    intro η hη
    rw [hlapΨ η hη, abs_neg, abs_mul, abs_mul, abs_pow, abs_pow, abs_norm]
    have h1 : ‖deriv G η‖ ^ 2 ≤ M0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hM0 η (ball_subset_closedBall hη)) 2
    have h2 : |ψ (G η)| ≤ AΨ := hAΨ η (ball_subset_closedBall hη)
    rw [sq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2 (abs_nonneg _)
      (by positivity)
  have h0 : ∀ η ∈ sphere (0 : ℂ) 1, (ψ ∘ G) η = 0 ∧ fderiv ℝ (ψ ∘ G) η = 0 := by
    intro η hη
    have hGs' : G η ∈ F '' sphere 0 rs := by rw [← hsph]; exact ⟨η, hη, rfl⟩
    obtain ⟨a, b⟩ := hd _ hGs'
    refine ⟨a, ?_⟩
    have hηB := hcl1 (sphere_subset_closedBall hη)
    have hψd : DifferentiableAt ℝ ψ (G η) :=
      (hψ1.contDiffAt (hV.mem_nhds (hDO (sphere_subset_closedBall hη)).2.1)).differentiableAt
        (by norm_num)
    have hGd : DifferentiableAt ℝ G η :=
      ((hG.differentiableAt (hBo.mem_nhds hηB)).restrictScalars ℝ)
    rw [fderiv_comp η hψd hGd, b, ContinuousLinearMap.zero_comp]
  have hgreen := integral_green_disk_zero hOo hDO hΨ1 hΨ2 hWd hΔb h0
  rw [← hball, integral_image_holomorphic isOpen_ball (hG.mono hD1) (hGinj.mono hD1), ← hgreen]
  refine setIntegral_congr_fun measurableSet_ball fun η hη => ?_
  have hGW : G η ∈ W' := (hDO (ball_subset_closedBall hη)).2.2
  rw [laplacian_comp_holomorphic hBo (hD1 hη) hG (hw.contDiffAt (hW'o.mem_nhds hGW)),
    hlapΨ η hη]
  simp only [Function.comp_apply]
  ring
