-- Prove2me | solution 1 for RoughSurfaceScattering.upper_lp_bounded_above
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T00:37:36.797526+00:00
-- url     : https://prove2.me/submissions/798a1e32-5127-4fcc-b9a7-8402f84a22ab
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_61.hex_b5.Thm_RoughSurfaceScattering_upper_ansatz_strip_value
import Theorems.hex_62.hex_cc.Thm_RoughSurfaceScattering_upper_lp_bounded_far

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ C : ℝ, ∀ x ∈ Dplus f, ‖doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x‖ ≤ C := by
  obtain ⟨-, C1, hC1⟩ := upper_ansatz_strip_value f hf kp hkp α hα0 hα1 hm hhm φ ψ hφ hψ
    (fsup f + 1) (by linarith)
  obtain ⟨C2, hC2⟩ := upper_lp_bounded_far f hf kp hkp α hα0 hα1 hm hhm φ ψ hφ hψ
    (fsup f + 1) (by linarith)
  refine ⟨max C1 C2, fun x hx => ?_⟩
  by_cases hxh : fsup f + 1 < x 1
  · exact (hC2 x hxh.le).trans (le_max_right _ _)
  · have hs : x ∈ stripPlus f (fsup f + 1) := ⟨subset_closure hx, hxh⟩
    have := hC1 x hs
    have hx' : f (x 0) < x 1 := hx
    simp only [hx', if_true, add_zero] at this
    exact this.trans (le_max_left _ _)
