-- Prove2me | solution 1 for helmholtz_C1_le_L2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:55:40.445907+00:00
-- url     : https://prove2.me/submissions/a31ad07c-fba4-46f9-adab-3582df3b3691

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_40.hex_95.Thm_contDiff_rungeBumpC
public import Theorems.hex_2c.hex_5e.Thm_hasCompactSupport_rungeBumpC
public import Theorems.hex_dd.hex_ce.Thm_exists_rungeBump_ne_zero
public import Theorems.hex_e8.hex_b4.Thm_integral_norm_mul_norm_le
public import Theorems.hex_98.hex_5c.Thm_memLp_two_of_continuous_hasCompactSupport
public import Theorems.hex_79.hex_58.Thm_memLp_truncDisk
public import Theorems.hex_b9.hex_95.Thm_integrable_truncDisk
public import Theorems.hex_bf.hex_a8.Thm_integral_norm_truncDisk_sq
public import Theorems.hex_47.hex_da.Thm_helmholtz_eq_convolution

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ (u : ℂ → ℂ) (x : ℂ), IsHelmholtzOn k u (ball x δ) →
      ‖u x‖ ≤ C * Real.sqrt (∫ z in closedBall x (δ / 2), ‖u z‖ ^ 2) ∧
      ‖fderiv ℝ u x‖ ≤ C * Real.sqrt (∫ z in closedBall x (δ / 2), ‖u z‖ ^ 2) := by
  obtain ⟨ρk, hρk, hne⟩ := exists_rungeBump_ne_zero k
  set ρ1 := min (δ / 4) ρk with hρ1def
  have hρ1 : 0 < ρ1 := lt_min (by linarith) hρk
  have hρ1δ : ρ1 ≤ δ / 4 := min_le_left _ _
  set c := ∫ t, (rungeBump ρ1 t : ℂ) * fbWave k 0 t with hcdef
  have hc : c ≠ 0 := hne ρ1 ⟨hρ1, min_le_right _ _⟩
  set χ : ℂ → ℂ := fun t => (rungeBump ρ1 t : ℂ) with hχdef
  have hχs : HasCompactSupport χ := hasCompactSupport_rungeBumpC hρ1
  have hχc : ContDiff ℝ 1 χ := contDiff_rungeBumpC ρ1
  have hDχc : Continuous (fderiv ℝ χ) := hχc.continuous_fderiv (by norm_num)
  have hDχs : HasCompactSupport (fderiv ℝ χ) := hχs.fderiv ℝ
  set A0 := Real.sqrt (∫ t, ‖χ t‖ ^ 2)
  set A1 := Real.sqrt (∫ t, ‖fderiv ℝ χ t‖ ^ 2)
  refine ⟨(A0 + A1) / ‖c‖, fun u x hu => ?_⟩
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  set ũ := truncDisk u x (δ / 2)
  have hcl : closedBall x (δ / 2) ⊆ ball x δ := closedBall_subset_ball (by linarith)
  have hucont : ContinuousOn u (closedBall x (δ / 2)) := hu.1.continuousOn.mono hcl
  have hũ : MemLp ũ 2 := memLp_truncDisk hucont
  have hũi : Integrable ũ := integrable_truncDisk hucont
  set S := ∫ z in closedBall x (δ / 2), ‖u z‖ ^ 2
  have hS : ∫ t, ‖ũ t‖ ^ 2 = S := integral_norm_truncDisk_sq u x (δ / 2)
  have hA0 : 0 ≤ A0 := Real.sqrt_nonneg _
  have hA1 : 0 ≤ A1 := Real.sqrt_nonneg _
  have hsS : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  -- translates of `χ` and `Dχ`
  have htrχ : MemLp (fun t => χ (x - t)) 2 :=
    memLp_two_of_continuous_hasCompactSupport (hχc.continuous.comp (by fun_prop))
      (hχs.comp_homeomorph (Homeomorph.subLeft x))
  have htrD : MemLp (fun t => fderiv ℝ χ (x - t)) 2 :=
    memLp_two_of_continuous_hasCompactSupport (hDχc.comp (by fun_prop))
      (hDχs.comp_homeomorph (Homeomorph.subLeft x))
  have hint0 : ∫ t, ‖χ (x - t)‖ ^ 2 = ∫ t, ‖χ t‖ ^ 2 :=
    integral_sub_left_eq_self (fun t => ‖χ t‖ ^ 2) volume x
  have hint1 : ∫ t, ‖fderiv ℝ χ (x - t)‖ ^ 2 = ∫ t, ‖fderiv ℝ χ t‖ ^ 2 :=
    integral_sub_left_eq_self (fun t => ‖fderiv ℝ χ t‖ ^ 2) volume x
  have hx : x ∈ ball x (δ / 4) := mem_ball_self (by linarith)
  constructor
  · -- value
    have hrep := helmholtz_eq_convolution hk.ne' hu hρ1 hρ1δ hx
    rw [convolution_def] at hrep
    simp only [ContinuousLinearMap.mul_apply'] at hrep
    have hle : ‖c * u x‖ ≤ A0 * Real.sqrt S := by
      rw [← hrep]
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [norm_mul]
      refine (integral_norm_mul_norm_le hũ htrχ).trans (le_of_eq ?_)
      rw [hS, hint0]; ring
    rw [norm_mul] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ hcpos]
    nlinarith
  · -- derivative
    have hev : (fun y => c • u y) =ᶠ[𝓝 x]
        (ũ ⋆[ContinuousLinearMap.mul ℝ ℂ] χ) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [helmholtz_eq_convolution hk.ne' hu hρ1 hρ1δ hy, smul_eq_mul]
    have hconv := hχs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      hũi.locallyIntegrable hχc x
    have hdu : DifferentiableAt ℝ u x :=
      (hu.1.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
    have hfd : c • fderiv ℝ u x =
        (ũ ⋆[(ContinuousLinearMap.mul ℝ ℂ).precompR ℂ] fderiv ℝ χ) x := by
      rw [← fderiv_const_smul hdu c, ← hconv.fderiv]
      exact hev.fderiv_eq
    have hle : ‖c • fderiv ℝ u x‖ ≤ A1 * Real.sqrt S := by
      rw [hfd, convolution_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ t, ‖((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ) (ũ t) (fderiv ℝ χ (x - t))‖ ≤
          ‖ũ t‖ * ‖fderiv ℝ χ (x - t)‖ := fun t => by
        refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
        have h1 : ‖(ContinuousLinearMap.mul ℝ ℂ).precompR ℂ‖ ≤ 1 :=
          (ContinuousLinearMap.norm_precompR_le _ _).trans (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
        have h2 : 0 ≤ ‖ũ t‖ * ‖fderiv ℝ χ (x - t)‖ := by positivity
        nlinarith [norm_nonneg ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ), norm_nonneg (ũ t),
          norm_nonneg (fderiv ℝ χ (x - t))]
      have hint : Integrable fun t => ‖ũ t‖ * ‖fderiv ℝ χ (x - t)‖ := by
        have := (hũ.norm).integrable_mul (htrD.norm) (p := 2) (q := 2)
        exact this
      refine (integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hint
        (Eventually.of_forall hpt)).trans ?_
      refine (integral_norm_mul_norm_le hũ htrD).trans (le_of_eq ?_)
      rw [hS, hint1]; ring
    rw [norm_smul] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ hcpos]
    nlinarith [norm_nonneg (fderiv ℝ u x)]
