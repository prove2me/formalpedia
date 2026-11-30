-- Prove2me | solution 1 for herglotz_key_ineq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:07.903275+00:00
-- url     : https://prove2.me/submissions/b06a796e-b894-400e-93ab-76cbaedb3061

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_88.hex_02.Thm_sq_intervalIntegral_le
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_85.hex_ba.Thm_hasDerivAt_circleCurve
public import Theorems.hex_dd.hex_ce.Thm_hasFDerivAt_herglotzWave
public import Theorems.hex_6d.hex_14.Thm_herglotz_holonomy_bound


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    {k r M D : ℝ} (hcirc : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U)
    (hdAng : ∀ θ : ℝ, ‖dAng F r θ‖ ≤ M) (hD : 0 < D) (A : CircFun)
    (hpole : (D + 2) * (k ^ 2 / 4 * M ^ 2 * (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π),
            ‖herglotzWave k A (F (r * exp (θ * I)))‖ ^ 2 <
          -(∫ θ in (0 : ℝ)..(2 * π),
            conj (herglotzWave k A (F (r * exp (θ * I)))) *
              (fderiv ℝ (herglotzWave k A) (F (r * exp (θ * I))) (-I * dAng F r θ) -
                I * fderiv ℝ (herglotzWave k A) (F (r * exp (θ * I))) (dAng F r θ))).re) :
    D * ‖herglotzVec k A (F (r * exp ((0 : ℝ) * I))) -
        holV F k r (herglotzVec k A (F (r * exp ((0 : ℝ) * I))))‖ ^ 2 <
      2 * (⟪herglotzVec k A (F (r * exp ((0 : ℝ) * I))),
        holV F k r (herglotzVec k A (F (r * exp ((0 : ℝ) * I))))⟫_ℂ).im := by
  obtain ⟨hb1, hb2⟩ := herglotz_holonomy_bound F k hU hF hcirc A
  set P := -(∫ θ in (0 : ℝ)..(2 * π),
            conj (herglotzWave k A (F (r * exp (θ * I)))) *
              (fderiv ℝ (herglotzWave k A) (F (r * exp (θ * I))) (-I * dAng F r θ) -
                I * fderiv ℝ (herglotzWave k A) (F (r * exp (θ * I))) (dAng F r θ))).re with hP
  set v := herglotzVec k A (F (r * exp ((0 : ℝ) * I))) with hv
  set Λ := ∫ θ in (0 : ℝ)..(2 * π), |k| / 2 * ‖dAng F r θ‖ *
      ‖herglotzWave k A (F (r * exp (θ * I)))‖ with hΛdef
  set I2 := ∫ θ in (0 : ℝ)..(2 * π), ‖herglotzWave k A (F (r * exp (θ * I)))‖ ^ 2 with hI2
  set K := k ^ 2 / 4 * M ^ 2 * (2 * π) with hK
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hdAng 0)
  have hhc : Continuous fun θ : ℝ => herglotzWave k A (F (r * exp (θ * I))) := by
    have hγc : Continuous fun θ : ℝ => F (r * exp (θ * I)) :=
      continuous_iff_continuousAt.2 fun θ =>
        (hasDerivAt_circleCurve F hU hF (hcirc θ)).continuousAt
    exact continuous_iff_continuousAt.2 fun θ =>
      ((hasFDerivAt_herglotzWave k A _).continuousAt).comp hγc.continuousAt
  have hdc : Continuous (dAng F r) := by
    have hdF : ContinuousOn (deriv F) U := (hF.deriv hU).continuousOn
    have hc' : Continuous fun θ : ℝ => (r : ℂ) * exp (θ * I) := by fun_prop
    unfold dAng
    exact (continuous_const.mul (by fun_prop)).mul (hdF.comp_continuous hc' hcirc)
  have hΛ0 : 0 ≤ Λ := intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
  have hΛle : Λ ≤ |k| / 2 * M *
      ∫ θ in (0 : ℝ)..(2 * π), ‖herglotzWave k A (F (r * exp (θ * I)))‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity)
      ((((continuous_const.mul hdc.norm)).mul hhc.norm).intervalIntegrable _ _)
      ((continuous_const.mul hhc.norm).intervalIntegrable _ _) fun θ _ => ?_
    have := hdAng θ
    gcongr
  have hCS := sq_intervalIntegral_le (by positivity : (0 : ℝ) < 2 * π) hhc.norm
  have hΛsq : Λ ^ 2 ≤ K * I2 := by
    have h1 : Λ ^ 2 ≤ (|k| / 2 * M) ^ 2 *
        (∫ θ in (0 : ℝ)..(2 * π), ‖herglotzWave k A (F (r * exp (θ * I)))‖) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hΛ0 hΛle 2
    have h2 : (|k| / 2 * M) ^ 2 = k ^ 2 / 4 * M ^ 2 := by
      rw [mul_pow, div_pow, sq_abs]; ring
    rw [h2] at h1
    calc Λ ^ 2 ≤ k ^ 2 / 4 * M ^ 2 *
          (∫ θ in (0 : ℝ)..(2 * π), ‖herglotzWave k A (F (r * exp (θ * I)))‖) ^ 2 := h1
      _ ≤ k ^ 2 / 4 * M ^ 2 * (2 * π * I2) := by gcongr
      _ = K * I2 := by rw [hK]; ring
  have hnv : ‖v - holV F k r v‖ ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb1 2
  have e1 : (D + 2) * Λ ^ 2 ≤ (D + 2) * (K * I2) :=
    mul_le_mul_of_nonneg_left hΛsq (by linarith)
  have e2 : D * ‖v - holV F k r v‖ ^ 2 ≤ D * Λ ^ 2 := mul_le_mul_of_nonneg_left hnv hD.le
  have e3 : (D + 2) * K * I2 = (D + 2) * (K * I2) := by ring
  linarith
