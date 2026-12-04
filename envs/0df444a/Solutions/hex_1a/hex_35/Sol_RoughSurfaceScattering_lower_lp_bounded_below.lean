-- Prove2me | solution 1 for RoughSurfaceScattering.lower_lp_bounded_below
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T00:37:37.654416+00:00
-- url     : https://prove2.me/submissions/f4b0d867-78ec-46ef-972f-2ce6a3acd5f5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_07.hex_03.Thm_RoughSurfaceScattering_lower_ansatz_strip_value
import Theorems.hex_cc.hex_2e.Thm_RoughSurfaceScattering_lower_lp_bounded_far

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ C : ℝ, ∀ x ∈ Dminus f, ‖(μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x)‖ ≤ C := by
  obtain ⟨-, C1, hC1⟩ := lower_ansatz_strip_value f hf km μ hkm hμ α hα0 hα1 hp hhp φ ψ hφ hψ
    (finf f - 1) (by linarith)
  obtain ⟨C2, hC2⟩ := lower_lp_bounded_far f hf km μ hkm hμ α hα0 hα1 hp hhp φ ψ hφ hψ
    (finf f - 1) (by linarith)
  refine ⟨max C1 C2, fun x hx => ?_⟩
  by_cases hxh : x 1 < finf f - 1
  · exact (hC2 x hxh.le).trans (le_max_right _ _)
  · have hs : x ∈ stripMinus f (finf f - 1) := ⟨subset_closure hx, hxh⟩
    have := hC1 x hs
    have hx' : x 1 < f (x 0) := hx
    simp only [hx', if_true, add_zero] at this
    exact this.trans (le_max_left _ _)
