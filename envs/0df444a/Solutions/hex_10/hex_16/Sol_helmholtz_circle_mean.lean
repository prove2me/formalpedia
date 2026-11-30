-- Prove2me | solution 1 for helmholtz_circle_mean
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:27.962134+00:00
-- url     : https://prove2.me/submissions/e2c80095-5035-4449-8a58-e25166a3733d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_f5.hex_81.Thm_continuous_fbWave
public import Theorems.hex_21.hex_84.Thm_fbWave_zero_zero
public import Theorems.hex_18.hex_d6.Thm_angCoeff_eq_smul_fbWave
public import Theorems.hex_67.hex_02.Thm_tendsto_angCoeff_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : k ≠ 0) {v : ℂ → ℂ} {R : ℝ}
    (hv : IsHelmholtzOn k v (ball 0 R)) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 R) :
    angCoeff v 0 ρ = v 0 * fbWave k 0 ρ := by
  have hR : 0 < R := hρ.1.trans hρ.2
  obtain ⟨c, hc⟩ := angCoeff_eq_smul_fbWave hk hv 0 hR
  have h1 := tendsto_angCoeff_zero hR hv.1.continuousOn
  have h2 : Tendsto (fun ρ : ℝ => c * fbWave k 0 ρ) (𝓝[>] 0) (𝓝 c) := by
    have : Tendsto (fun ρ : ℝ => fbWave k 0 ρ) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun ρ : ℝ => fbWave k 0 ρ :=
        (continuous_fbWave k 0).comp Complex.continuous_ofReal
      have := hc.tendsto 0
      simp only [Complex.ofReal_zero, fbWave_zero_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using this.const_mul c
  have hev : angCoeff v 0 =ᶠ[𝓝[>] 0] fun ρ => c * fbWave k 0 ρ := by
    filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ using hc ρ hρ
  have := tendsto_nhds_unique (h1.congr' hev) h2
  rw [hc ρ hρ, this]
