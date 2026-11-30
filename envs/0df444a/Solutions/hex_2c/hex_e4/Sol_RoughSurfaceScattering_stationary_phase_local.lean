-- Prove2me | solution 1 for RoughSurfaceScattering.stationary_phase_local
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T07:44:49.888178+00:00
-- url     : https://prove2.me/submissions/25285fd8-aefd-4e92-9943-d20577ff016a

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_f1.hex_e6.Thm_RoughSurfaceScattering_morse_change_of_variables
import Theorems.hex_5b.hex_c8.Thm_RoughSurfaceScattering_quadratic_phase_asymptotics

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering

theorem solution (φ g : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (hc : deriv φ c = 0) (h2 : deriv (deriv φ) c < 0) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
      Filter.Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) *
        (∫ t in (c - δ)..(c + δ), Complex.exp (Complex.I * (x * φ t)) * (g t : ℂ)) -
        ((Real.sqrt (2 * Real.pi / |deriv (deriv φ) c|) * g c : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x * φ c - Real.pi / 4))) Filter.atTop (nhds 0) := by
  obtain ⟨δ0, hδ0, hM⟩ := morse_change_of_variables φ g hφ hg c hc h2
  refine ⟨δ0, hδ0, fun δ hδ hδle => ?_⟩
  obtain ⟨σ1, σ2, η, h1, h2', hη, G, hG, hG0, hid⟩ := hM δ hδ hδle
  set μ : ℝ := |deriv (deriv φ) c| / 2 with hμdef
  have hμ : 0 < μ := by have := abs_pos.mpr h2.ne; positivity
  have Q := quadratic_phase_asymptotics μ hμ σ1 σ2 η h1 h2' hη G hG
  rw [tendsto_zero_iff_norm_tendsto_zero] at Q ⊢
  refine Q.congr fun x => ?_
  rw [hid x, hG0]
  have hsq : Real.sqrt (Real.pi / μ) = Real.sqrt (2 * Real.pi / |deriv (deriv φ) c|) := by
    congr 1; rw [hμdef]; field_simp
  rw [hsq]
  have e : (Real.sqrt x : ℂ) * (Complex.exp (Complex.I * (x * φ c)) *
      ∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (G s : ℂ)) -
      ((Real.sqrt (2 * Real.pi / |deriv (deriv φ) c|) * g c : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x * φ c - Real.pi / 4)) =
      Complex.exp (Complex.I * (x * φ c)) * ((Real.sqrt x : ℂ) *
      (∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (G s : ℂ)) -
      ((Real.sqrt (2 * Real.pi / |deriv (deriv φ) c|) * g c : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * Real.pi / 4))) := by
    rw [show Complex.I * ((x : ℂ) * (φ c : ℂ) - (Real.pi : ℂ) / 4) =
      Complex.I * (x * φ c) + -(Complex.I * Real.pi / 4) by ring, Complex.exp_add]
    ring
  push_cast at e ⊢
  rw [e, norm_mul]
  have hn : ‖Complex.exp (Complex.I * ((x : ℂ) * (φ c : ℂ)))‖ = 1 := by
    rw [show Complex.I * ((x : ℂ) * (φ c : ℂ)) = ((x * φ c : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hn, one_mul]
