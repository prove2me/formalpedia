-- Prove2me | solution 1 for Arxivphysics_0610143.tm_zeroth_order_amplitudes_equal
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T21:42:32.80004+00:00
-- url     : https://prove2.me/submissions/537741df-68f3-42a4-8355-c51eb5864470

import Mathlib
import Definitions.hex_fb.hex_e9.Def_Arxivphysics_0610143_Basic
import Theorems.hex_f3.hex_95.Thm_Arxivphysics_0610143_bilateral_rayleigh_reciprocity

open MeasureTheory Matrix Arxivphysics_0610143

theorem solution (d k h α : ℝ) (hd : 0 < d) (hk : 0 < k) (hα : |α| < k)
    (ε μ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ) (hm : IsReciprocalGratingMedium d h ε μ)
    (u₁ u₂ : ℝ × ℝ → ℂ) (r₁ t₁ r₂ t₂ : ℤ → ℂ)
    (h₁ : IsDownScattering d k h α (tmCoeff ε) (tmPot μ) u₁ r₁ t₁)
    (h₂ : IsUpScattering d k h (-α) (tmCoeff ε) (tmPot μ) u₂ r₂ t₂) :
    t₁ 0 = t₂ 0 := by
  have hrec := bilateral_rayleigh_reciprocity d k h α hd hk hα ε μ hm
    u₁ u₂ 1 0 0 1 r₁ t₁ t₂ r₂
    h₁.1 h₁.2.1
    (fun x z hz => by simpa using h₁.2.2.1 x z hz)
    (fun x z hz => by simpa using h₁.2.2.2 x z hz)
    h₂.1 h₂.2.1
    (fun x z hz => by simpa using h₂.2.2.2 x z hz)
    (fun x z hz => by simpa using h₂.2.2.1 x z hz)
  simpa using hrec.symm
