-- Prove2me | solution 1 for P2M_integral_green_disk_zero__146981666de2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:51.684535+00:00
-- url     : https://prove2.me/submissions/675d33ea-4a59-4c40-b0a7-1ac4b417c3b2

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_a1.hex_b2.Thm_laplacian_eq_fderiv_fderiv_real
public import Theorems.hex_ae.hex_aa.Thm_greenJ_contDiffAt
public import Theorems.hex_0e.hex_64.Thm_fderiv_greenJ_apply
public import Theorems.hex_1d.hex_bd.Thm_continuousOn_greenJ
public import Theorems.hex_a6.hex_8e.Thm_exists_bound_closedBall
public import Theorems.hex_ba.hex_f2.Thm_continuousOn_laplacian_of_contDiffOn
public import Theorems.hex_85.hex_54.Thm_integral_div_disk_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {O : Set ℂ} (hO : IsOpen O) (hDO : closedBall (0 : ℂ) 1 ⊆ O)
    {Ψ W : ℂ → ℝ} (hΨ1 : ContDiffOn ℝ 1 Ψ O) (hΨ2 : ContDiffOn ℝ 2 Ψ (ball 0 1))
    (hW : ContDiffOn ℝ 2 W O) {M : ℝ}
    (hΔΨ : ∀ z ∈ ball (0 : ℂ) 1, |Laplacian.laplacian Ψ z| ≤ M)
    (hJ0 : ∀ v, ∀ z ∈ sphere (0 : ℂ) 1, greenJ Ψ W v z = 0) :
    ∫ z in ball (0 : ℂ) 1, (Ψ z * Laplacian.laplacian W z - W z * Laplacian.laplacian Ψ z) =
      0 := by
  have hDcl : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hΨD : ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 Ψ z := fun z hz =>
    hΨ2.contDiffAt (isOpen_ball.mem_nhds hz)
  have hWD : ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 W z := fun z hz =>
    hW.contDiffAt (hO.mem_nhds (hDO (hDcl hz)))
  have hW1 : ContDiffOn ℝ 1 W O := hW.of_le (by norm_num)
  have hdiv : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (greenJ Ψ W 1) z 1 +
      fderiv ℝ (greenJ Ψ W Complex.I) z Complex.I =
      Ψ z * Laplacian.laplacian W z - W z * Laplacian.laplacian Ψ z := by
    intro z hz
    rw [fderiv_greenJ_apply (hΨD z hz) (hWD z hz), fderiv_greenJ_apply (hΨD z hz) (hWD z hz),
      laplacian_eq_fderiv_fderiv_real W, laplacian_eq_fderiv_fderiv_real Ψ]
    ring
  obtain ⟨AΨ, hAΨ0, hAΨ⟩ := exists_bound_closedBall (hΨ1.continuousOn.mono hDO)
  obtain ⟨AW, hAW0, hAW⟩ := exists_bound_closedBall (hW1.continuousOn.mono hDO)
  obtain ⟨AL, hAL0, hAL⟩ :=
    exists_bound_closedBall ((continuousOn_laplacian_of_contDiffOn hO hW).mono hDO)
  rw [← setIntegral_congr_fun measurableSet_ball hdiv]
  refine integral_div_disk_zero (fun v z hz => greenJ_contDiffAt (hΨD z hz) (hWD z hz) v)
    (fun v => (continuousOn_greenJ hO hΨ1 hW1 v).mono hDO) hJ0 (K := AΨ * AL + AW * M)
    fun z hz => ?_
  rw [hdiv z hz]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (hAΨ z (hDcl hz)) (hAL z (hDcl hz)) (abs_nonneg _) hAΨ0)
    (mul_le_mul (hAW z (hDcl hz)) (hΔΨ z hz) (abs_nonneg _) hAW0)
