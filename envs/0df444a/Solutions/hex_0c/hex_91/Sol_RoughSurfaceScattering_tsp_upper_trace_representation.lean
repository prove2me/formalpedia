-- Prove2me | solution 1 for RoughSurfaceScattering.tsp_upper_trace_representation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T15:24:57.811925+00:00
-- url     : https://prove2.me/submissions/ca4a1fa5-26e0-4c37-a5d9-de45afb468c2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_7d.hex_ce.Thm_RoughSurfaceScattering_uprc_lemma24
import Theorems.hex_4c.hex_e2.Thm_RoughSurfaceScattering_tsp_upper_strip_bounded

open MeasureTheory
open RoughSurfaceScattering



theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (g1 g2 : ℝ → ℂ) (up um : R2 → ℂ)
    (hu : IsTSPSolution f kp km μ g1 g2 up um) (h : ℝ) (hh : fsup f < h) :
    ∀ x ∈ Uplus h, up x = 2 * ∫ t, dPhi_dy2 kp x (pt t h) * up (pt t h) := by
  set H := (fsup f + h) / 2 with hHdef
  have hH1 : fsup f < H := by rw [hHdef]; linarith
  have hH2 : H < h := by rw [hHdef]; linarith
  have hu' := hu
  obtain ⟨hp, hm, Dup, Dum, -, -, hcu, -, -, -, hHu, -, -, -, -, ⟨-, h0, φ, hφ, -, hrep⟩, -⟩ := hu
  have hbdd : BddAbove (Set.range f) := by
    obtain ⟨C, hC⟩ := hf.2.2.1
    exact ⟨C, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (hC t)⟩
  have hsub : Uplus H ⊆ Dplus f := by
    intro x hx
    show f (x 0) < x 1
    have : f (x 0) ≤ fsup f := le_ciSup hbdd (x 0)
    have hx' : H < x 1 := hx
    linarith
  exact uprc_lemma24 kp hpar.1 H up (hcu.mono hsub) (fun x hx => hHu x (hsub hx))
    (tsp_upper_strip_bounded f hf kp km μ hpar g1 g2 up um hu' H hH1)
    ⟨h0, φ, hφ, hrep⟩ h hH2
