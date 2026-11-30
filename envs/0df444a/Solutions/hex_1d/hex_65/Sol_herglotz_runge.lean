-- Prove2me | solution 1 for herglotz_runge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:14:33.270582+00:00
-- url     : https://prove2.me/submissions/bfa525ca-3895-41d3-bc1e-b23cf1e5f2e6

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e9.hex_f0.Thm_helmholtz_runge_entire
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_a1.hex_1d.Thm_herglotz_approx_ball


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) {φ : ℂ → ℂ}
    (hφ : IsHelmholtzOn k φ (F '' ball 0 rs)) {r : ℝ} (hr : r ∈ Ioo 0 rs) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ a : CircFun, ∀ z ∈ F '' closedBall 0 r,
      ‖herglotzWave k a z - φ z‖ < ε ∧ ‖fderiv ℝ (herglotzWave k a) z - fderiv ℝ φ z‖ < ε := by
  obtain ⟨ψ, hψ, happrox⟩ :=
    helmholtz_runge_entire F U hU hDU hF hinj hk hrs hφ hr (half_pos hε)
  have hsubU : closedBall (0 : ℂ) r ⊆ U :=
    (closedBall_subset_closedBall (hr.2.le.trans hrs.2)).trans hDU
  obtain ⟨R', hR'⟩ := ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
    (hF.continuousOn.mono hsubU)).isBounded.subset_closedBall 0
  obtain ⟨a, ha⟩ := herglotz_approx_ball hk.ne'
    (hψ.mono (subset_univ (ball (0 : ℂ) (R' + 1)))) (lt_add_one R') (half_pos hε)
  refine ⟨a, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := ha z (hR' hz)
  obtain ⟨h3, h4⟩ := happrox z hz
  constructor
  · calc ‖herglotzWave k a z - φ z‖ ≤ ‖herglotzWave k a z - ψ z‖ + ‖ψ z - φ z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h3
      _ = ε := add_halves ε
  · calc ‖fderiv ℝ (herglotzWave k a) z - fderiv ℝ φ z‖ ≤
          ‖fderiv ℝ (herglotzWave k a) z - fderiv ℝ ψ z‖ + ‖fderiv ℝ ψ z - fderiv ℝ φ z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h2 h4
      _ = ε := add_halves ε
