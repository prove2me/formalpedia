-- Prove2me | solution 1 for bessel_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:34:23.295303+00:00
-- url     : https://prove2.me/submissions/89c3595c-504b-498d-9bac-4a7d2242fb18

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2f.hex_b3.Thm_IsBesselSol_sub_smul
public import Theorems.hex_d1.hex_c0.Thm_bessel_wronskian_eq_zero
public import Theorems.hex_e3.hex_6d.Thm_bessel_eq_zero_of_cauchy

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter Topology
theorem _root_.solution {k : ℝ} {n : ℤ} {R : ℝ} {f f' g g' : ℝ → ℂ}
    (hf : IsBesselSol k n R f f') (hg : IsBesselSol k n R g g') {M : ℝ}
    (hfM : ∀ ρ ∈ Ioo 0 R, ‖f ρ‖ ≤ M ∧ ‖f' ρ‖ ≤ M) (hgM : ∀ ρ ∈ Ioo 0 R, ‖g ρ‖ ≤ M ∧ ‖g' ρ‖ ≤ M)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo 0 R) (hg0 : g ρ₀ ≠ 0) :
    ∀ ρ ∈ Ioo 0 R, f ρ = f ρ₀ / g ρ₀ * g ρ := by
  set c := f ρ₀ / g ρ₀
  have hW := bessel_wronskian_eq_zero hf hg hfM hgM ρ₀ hρ₀
  have hh := hf.sub_smul hg c
  have h0 : f ρ₀ - c * g ρ₀ = 0 := by simp [c, hg0]
  have h0' : f' ρ₀ - c * g' ρ₀ = 0 := by
    have : (f' ρ₀ - c * g' ρ₀) * g ρ₀ = 0 := by
      simp only [c]; field_simp; linear_combination -hW
    simpa [hg0] using this
  intro ρ hρ
  have := bessel_eq_zero_of_cauchy hh hρ₀ h0 h0' ρ hρ
  linear_combination this
