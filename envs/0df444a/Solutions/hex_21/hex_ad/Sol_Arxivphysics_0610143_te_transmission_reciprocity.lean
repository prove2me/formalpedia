-- Prove2me | solution 1 for Arxivphysics_0610143.te_transmission_reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T21:42:46.270469+00:00
-- url     : https://prove2.me/submissions/b95dafc0-a915-4c43-8b0a-3a5be6872351

import Mathlib
import Definitions.hex_fb.hex_e9.Def_Arxivphysics_0610143_Basic
import Theorems.hex_a0.hex_c1.Thm_Arxivphysics_0610143_tm_transmission_reciprocity

open MeasureTheory Matrix Arxivphysics_0610143

theorem solution (d k h α : ℝ) (hd : 0 < d) (hk : 0 < k) (hα : |α| < k)
    (ε μ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ) (hm : IsReciprocalGratingMedium d h ε μ)
    (u₁ u₂ v₁ v₂ : ℝ × ℝ → ℂ) (r₁ t₁ r₂ t₂ ρ₁ τ₁ ρ₂ τ₂ : ℤ → ℂ)
    (h₁ : IsDownScattering d k h α (teCoeff μ) (tePot ε) u₁ r₁ t₁)
    (h₂ : IsUpScattering d k h (-α) (teCoeff μ) (tePot ε) u₂ r₂ t₂)
    (hv₁ : IsDownScattering d k h α (teCoeff vacuumTensor) (tePot vacuumTensor) v₁ ρ₁ τ₁)
    (hv₂ : IsUpScattering d k h (-α) (teCoeff vacuumTensor) (tePot vacuumTensor) v₂ ρ₂ τ₂) :
    τ₁ 0 = τ₂ 0 ∧ ampRatioSq (t₁ 0) (τ₁ 0) = ampRatioSq (t₂ 0) (τ₂ 0) :=
  tm_transmission_reciprocity d k h α hd hk hα μ ε ⟨hm.2, hm.1⟩
    u₁ u₂ v₁ v₂ r₁ t₁ r₂ t₂ ρ₁ τ₁ ρ₂ τ₂ h₁ h₂ hv₁ hv₂
