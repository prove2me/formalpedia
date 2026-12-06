-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceNotAntitoneOfPositiveExponentSlopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:26:09.779289+00:00
-- url     : https://prove2.me/submissions/daf8f0d3-972f-4a85-a9e9-79c6fbbf0a64

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Topology.Algebra.Order.Field
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- A source process with positive asymptotic Laplace slope cannot have
nonincreasing paths almost surely. No sign assumption on ψ(1) is needed. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (hZero : X 0 = fun _ => 0)
    (hLap : HasLaplaceExponent P X ψ)
    (hd : 0 < d) (hSlope : Tendsto (fun θ => ψ θ / θ) atTop (𝓝 d)) :
    ¬ (∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => X t w)) := by
  intro hAnti
  have hDpos : ∀ᶠ θ in atTop, 0 < ψ θ / θ := hSlope.eventually (Ioi_mem_nhds hd)
  obtain ⟨θ, hθ, hD⟩ := (show ∀ᶠ θ in atTop, (1 : ℝ) ≤ θ ∧ 0 < ψ θ / θ
    from (eventually_ge_atTop (1 : ℝ)).and hDpos).exists
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  have hψ0 : 0 < ψ θ := (div_pos_iff_of_pos_right hθ0).mp hD
  obtain ⟨hInt, hFormula⟩ := hLap θ hθ0.le (1 : ℝ≥0)
  have hp : ∀ᵐ w ∂P, Real.exp (θ * X 1 w) ≤ 1 := by
    filter_upwards [hAnti] with w hw
    have hx : X 1 w ≤ X 0 w := hw (zero_le_one : (0 : ℝ≥0) ≤ 1)
    have h0 := congrFun hZero w
    change X 0 w = 0 at h0
    rw [h0] at hx
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ0.le hx)
  have hBound := integral_mono_ae hInt (integrable_const (1 : ℝ)) hp
  rw [hFormula] at hBound
  exact (Real.one_lt_exp_iff.mpr hψ0).not_ge (by simpa using hBound)
