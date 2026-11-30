-- Prove2me | solution 1 for angCoeff_eq_smul_fbWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:06.687987+00:00
-- url     : https://prove2.me/submissions/b9ba5e9e-8d30-4e67-89cf-527bec0c4be3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_b6.hex_d7.Thm_isHelmholtzOn_herglotzWave
public import Theorems.hex_2a.hex_28.Thm_bessel_eq_smul
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_37.hex_be.Thm_IsHelmholtzOn_continuousOn_fderiv
public import Theorems.hex_ee.hex_4f.Thm_angCoeff_isBesselSol
public import Theorems.hex_e1.hex_1d.Thm_angCoeff_fbWave
public import Theorems.hex_7b.hex_7e.Thm_fbWave_exists_ne_zero
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_dc.hex_f4.Thm_norm_angCoeff_le
public import Theorems.hex_57.hex_02.Thm_norm_angCoeffD_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k R : ℝ} (hk : k ≠ 0) {ψ : ℂ → ℂ}
    (hψ : IsHelmholtzOn k ψ (ball 0 R)) (n : ℤ) (hR : 0 < R) :
    ∃ c : ℂ, ∀ ρ ∈ Ioo 0 R, angCoeff ψ n ρ = c * fbWave k n ρ := by
  obtain ⟨ρ₀, hρ₀, hne⟩ := fbWave_exists_ne_zero hk n hR
  refine ⟨angCoeff ψ n ρ₀ / fbWave k n ρ₀, fun ρ hρ => ?_⟩
  set R' := (max ρ ρ₀ + R) / 2 with hR'
  have hm1 := le_max_left ρ ρ₀
  have hm2 := le_max_right ρ ρ₀
  have hmR : max ρ ρ₀ < R := max_lt hρ.2 hρ₀.2
  have hR'R : R' < R := by rw [hR']; linarith
  have hρR' : ρ < R' := by rw [hR']; linarith
  have hρ₀R' : ρ₀ < R' := by rw [hR']; linarith
  have hsub : closedBall (0 : ℂ) R' ⊆ ball 0 R := closedBall_subset_ball hR'R
  have hfb : IsHelmholtzOn k (fbWave k n) (ball 0 R) := isHelmholtzOn_herglotzWave k _ _
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
    (hψ.continuousOn.mono hsub)
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
    (hψ.continuousOn_fderiv.mono hsub)
  obtain ⟨M3, hM3⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
    (hfb.continuousOn.mono hsub)
  obtain ⟨M4, hM4⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
    (hfb.continuousOn_fderiv.mono hsub)
  set M := max (max M1 M2) (max M3 M4)
  have habs : ∀ σ ∈ Ioo 0 R', |σ| ≤ R' := fun σ hσ => by rw [abs_of_pos hσ.1]; exact hσ.2.le
  have key := bessel_eq_smul ((angCoeff_isBesselSol hψ n).mono hR'R.le)
    ((angCoeff_isBesselSol hfb n).mono hR'R.le) (M := M)
    (fun σ hσ => ⟨norm_angCoeff_le (fun z hz => (hM1 z hz).trans (by simp [M])) n (habs σ hσ),
      norm_angCoeffD_le (fun z hz => (hM2 z hz).trans (by simp [M])) n (habs σ hσ)⟩)
    (fun σ hσ => ⟨norm_angCoeff_le (fun z hz => (hM3 z hz).trans (by simp [M])) n (habs σ hσ),
      norm_angCoeffD_le (fun z hz => (hM4 z hz).trans (by simp [M])) n (habs σ hσ)⟩)
    ⟨hρ₀.1, hρ₀R'⟩ (by rw [angCoeff_fbWave, if_pos rfl]; exact hne) ρ ⟨hρ.1, hρR'⟩
  simpa [angCoeff_fbWave] using key
