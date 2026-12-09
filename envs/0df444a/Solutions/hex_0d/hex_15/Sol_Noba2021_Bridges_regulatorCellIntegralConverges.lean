-- Prove2me | solution 1 for Noba2021.Bridges.regulatorCellIntegralConverges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:26:10.075091+00:00
-- url     : https://prove2.me/submissions/7e9b4583-f10b-47a5-8548-6f89526835a9

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → Measure ℝ) (T C : ℝ) (hC : 0≤C)
    (A : Ω → ℝ) (hA : Integrable A P)
    (hν : ∀ᵐ ω ∂P, ν ω (Ioc 0 T)<⊤ ∧ (ν ω (Ioc 0 T)).toReal≤A ω)
    (f : ℕ → Ω → ℝ → ℝ) (g : Ω → ℝ → ℝ)
    (hm : ∀ᵐ ω ∂P, (∀ n, AEStronglyMeasurable (f n ω) ((ν ω).restrict (Ioc 0 T))) ∧
                       AEStronglyMeasurable (g ω) ((ν ω).restrict (Ioc 0 T)))
    (hb : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ s ∂(ν ω).restrict (Ioc 0 T), ‖f n ω s‖≤C)
    (hlim : ∀ᵐ ω ∂P, ∀ᵐ s ∂(ν ω).restrict (Ioc 0 T),
      Tendsto (fun n => f n ω s) atTop (𝓝 (g ω s)))
    (hmeas : ∀ n, AEStronglyMeasurable (fun ω => ∫ s in Ioc 0 T,f n ω s ∂ν ω) P) :
    Tendsto (fun n => ∫ ω, ∫ s in Ioc 0 T,f n ω s ∂ν ω ∂P) atTop
      (𝓝 (∫ ω, ∫ s in Ioc 0 T,g ω s ∂ν ω ∂P)) := by
  have hin : ∀ᵐ ω ∂P, Tendsto (fun n => ∫ s in Ioc 0 T, f n ω s ∂ν ω) atTop
      (𝓝 (∫ s in Ioc 0 T,g ω s ∂ν ω)) := by
    filter_upwards [hν,hm,hb,hlim] with ω hω hμ hB ht
    let μ := (ν ω).restrict (Ioc 0 T)
    have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using hω.1⟩
    exact tendsto_integral_of_dominated_convergence (fun _ => C) hμ.1
      (integrable_const C) hB ht
  have hbound (n : ℕ) : ∀ᵐ ω ∂P, ‖∫ s in Ioc 0 T,f n ω s ∂ν ω‖ ≤ C*A ω := by
    filter_upwards [hν,hb] with ω hω hB
    let μ := (ν ω).restrict (Ioc 0 T)
    have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using hω.1⟩
    calc
      _ ≤ ∫ s, C ∂μ := norm_integral_le_of_norm_le (integrable_const C) (hB n)
      _ = C*(ν ω (Ioc 0 T)).toReal := by rw [integral_const,smul_eq_mul,measureReal_def]; simp [μ,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hω.2 hC
  exact tendsto_integral_of_dominated_convergence (fun ω => C*A ω) hmeas (hA.const_mul C) hbound hin
