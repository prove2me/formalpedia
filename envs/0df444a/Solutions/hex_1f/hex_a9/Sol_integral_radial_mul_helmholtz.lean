-- Prove2me | solution 1 for integral_radial_mul_helmholtz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:15.497975+00:00
-- url     : https://prove2.me/submissions/362dc26b-e6b9-4bfe-80b2-1f6ee6a39ede

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_f5.hex_81.Thm_continuous_fbWave
public import Theorems.hex_e1.hex_1d.Thm_angCoeff_fbWave
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_4e.hex_51.Thm_IsHelmholtzOn_comp_add
public import Theorems.hex_00.hex_72.Thm_preimage_add_ball_self
public import Theorems.hex_55.hex_44.Thm_continuous_polar_ball
public import Theorems.hex_10.hex_16.Thm_helmholtz_circle_mean
public import Theorems.hex_ab.hex_3a.Thm_integral_radial_eq_zero
public import Theorems.hex_54.hex_8d.Thm_integrable_radial_mul
public import Theorems.hex_e9.hex_b1.Thm_angCoeff_sub_smul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : k ≠ 0) {u : ℂ → ℂ} {x : ℂ} {R : ℝ}
    (hu : IsHelmholtzOn k u (ball x R)) {χ0 : ℝ → ℝ} (hχ : Continuous χ0) {ρ1 : ℝ}
    (hρR : ρ1 < R) (hχ0 : ∀ r, ρ1 ≤ r → χ0 r = 0) :
    ∫ y, (χ0 ‖y‖ : ℂ) * u (x + y) = u x * ∫ y, (χ0 ‖y‖ : ℂ) * fbWave k 0 y := by
  have hv : IsHelmholtzOn k (fun y => u (x + y)) (ball 0 R) := by
    rw [← preimage_add_ball_self x]; exact hu.comp_add x
  have hvc : ContinuousOn (fun y => u (x + y)) (ball 0 R) := hv.1.continuousOn
  set g : ℂ → ℂ := fun y => u (x + y) - u x * fbWave k 0 y with hg
  have hgc : ContinuousOn g (ball 0 R) :=
    hvc.sub (continuousOn_const.mul (continuous_fbWave k 0).continuousOn)
  have hmean : ∀ ρ ∈ Ioo 0 R, angCoeff g 0 ρ = 0 := by
    intro ρ hρ
    have hρR' : |ρ| < R := by rw [abs_of_pos hρ.1]; exact hρ.2
    rw [hg, angCoeff_sub_smul (continuous_polar_ball hvc hρR')
      ((continuous_fbWave k 0).comp (by fun_prop)), helmholtz_circle_mean hk hv hρ,
      angCoeff_fbWave, if_pos rfl]
    simp
  have hzero := integral_radial_eq_zero hχ hρR hχ0 hgc hmean
  have hcl : closedBall (0 : ℂ) ρ1 ⊆ ball 0 R := closedBall_subset_ball hρR
  have i1 := integrable_radial_mul hχ hχ0 (hvc.mono hcl)
  have i2 := integrable_radial_mul hχ hχ0 (g := fun y => u x * fbWave k 0 y)
    (continuousOn_const.mul (continuous_fbWave k 0).continuousOn)
  simp only [hg, mul_sub] at hzero
  rw [integral_sub i1 i2, sub_eq_zero] at hzero
  rw [hzero, ← integral_const_mul]
  congr 1; funext y; ring
