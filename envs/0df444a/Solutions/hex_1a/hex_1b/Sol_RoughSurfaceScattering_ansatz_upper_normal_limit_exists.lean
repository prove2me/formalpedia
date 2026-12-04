-- Prove2me | solution 1 for RoughSurfaceScattering.ansatz_upper_normal_limit_exists
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T00:03:01.634249+00:00
-- url     : https://prove2.me/submissions/a6767985-0359-4c1e-b246-46afb682c67c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_29.hex_68.Thm_RoughSurfaceScattering_layer_jump_relations

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ)
    :
    ∃ a : ℂ, Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x
        (normal f s)) (𝓝[Dplus f] (gpt f s)) (𝓝 a) := by
  obtain ⟨-, ⟨c, d, hc, -, -⟩⟩ :=
    layer_jump_relations f hf kp hpar.1 α hα0 hα1 hm hhm φ ψ hφ hψ s
  refine ⟨-c, hc.neg.congr fun x => ?_⟩
  have : normal f s = -normalUp f s := by simp [normalUp]
  rw [this, map_neg]
