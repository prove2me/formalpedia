-- Prove2me | solution 1 for RoughSurfaceScattering.tsp_zero_of_trace_zero
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T12:21:12.035769+00:00
-- url     : https://prove2.me/submissions/113f5d83-7911-43bb-929f-d04ec3055cd4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_f3.hex_e2.Thm_RoughSurfaceScattering_dirichlet_unique_upper
import Theorems.hex_38.hex_28.Thm_RoughSurfaceScattering_dirichlet_unique_lower

open MeasureTheory
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (wp wm : R2 → ℂ) (hp hm : ℝ) (Dwp Dwm : R2 → (R2 →L[ℝ] ℂ))
    (hhp : fsup f < hp) (hhm : hm < finf f)
    (hcp : ContDiffOn ℝ 2 wp (Dplus f)) (hcm : ContDiffOn ℝ 2 wm (Dminus f))
    (hbp : IsBC1On (stripPlus f hp) wp Dwp) (hbm : IsBC1On (stripMinus f hm) wm Dwm)
    (hHp : IsHelmholtzOn (Dplus f) kp wp) (hHm : IsHelmholtzOn (Dminus f) km wm)
    (ht1 : ∀ s, wp (gpt f s) - wm (gpt f s) = 0)
    (ht2 : ∀ s, Dwp (gpt f s) (normal f s) - (μ : ℂ) * Dwm (gpt f s) (normal f s) = 0)
    (hgr : ∃ β C : ℝ, (∀ x ∈ Dplus f, 1 ≤ |x 1| → |x 1| ^ β * ‖wp x‖ ≤ C) ∧
      ∀ x ∈ Dminus f, 1 ≤ |x 1| → |x 1| ^ β * ‖wm x‖ ≤ C)
    (hup : IsUPRC (Dplus f) kp wp) (hdm : IsDPRC (Dminus f) km wm)
    (hw : ∀ s, wm (gpt f s) = 0) :
    (∀ x ∈ Dplus f, wp x = 0) ∧ ∀ x ∈ Dminus f, wm x = 0 := by
  obtain ⟨β, C, hgp, hgm⟩ := hgr
  have hm0 : ∀ x ∈ Dminus f, wm x = 0 :=
    dirichlet_unique_lower f hf km hpar.2.1 wm hm hhm Dwm hcm hbm hHm ⟨β, C, hgm⟩ hdm hw
  refine ⟨?_, hm0⟩
  refine dirichlet_unique_upper f hf kp hpar.1 wp hp hhp Dwp hcp hbp hHp ⟨β, C, hgp⟩ hup ?_
  intro s
  have := ht1 s
  rw [hw s, sub_zero] at this
  exact this
