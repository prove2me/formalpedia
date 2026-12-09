-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.upperExitContraction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:11:14.764704+00:00
-- url     : https://prove2.me/submissions/c4f2f6af-c0e5-42e7-b885-66dede4a1eec

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem solution {E : Type*} [MeasurableSpace E]
    (S : Set E) (K : E → Measure E) (r : ℝ) (hr : 0 ≤ r) (hc : r < 1)
    (u v : E → ℝ)
    (hu : ∀ x ∈ S, Integrable u (K x)) (hv : ∀ x ∈ S, Integrable v (K x))
    (hcap : ∀ x ∈ S, (K x) Sᶜ = 0 ∧ (K x) univ < ⊤ ∧ (K x).real univ ≤ r)
    (hsize : ∀ x ∈ S, |u x-v x| ≤ 1)
    (heq : ∀ x ∈ S, u x-v x = ∫ y, (u y-v y) ∂K x) :
    ∀ x ∈ S, u x = v x := by
  have hb (n : ℕ) : ∀ x ∈ S, |u x-v x| ≤ r^n := by
    induction n with
    | zero => simpa only [pow_zero] using hsize
    | succ n ih =>
      intro x hx
      obtain ⟨hs, hfinite, hmass⟩ := hcap x hx
      letI : IsFiniteMeasure (K x) := ⟨hfinite⟩
      have hμ : ∀ᵐ y ∂K x, y ∈ S := by
        exact ae_iff.2 hs
      have hin : Integrable (fun y => |u y-v y|) (K x) := ((hu x hx).sub (hv x hx)).abs
      calc
        |u x-v x| = |∫ y, (u y-v y) ∂K x| := by rw [heq x hx]
        _ ≤ ∫ y, |u y-v y| ∂K x := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := K x) (fun y => u y - v y)
        _ ≤ ∫ _y, r^n ∂K x := integral_mono_ae hin (integrable_const _) (hμ.mono ih)
        _ = (K x).real univ * r^n := by rw [integral_const]; rfl
        _ ≤ r^(n+1) := by
          rw [pow_succ, mul_comm (r ^ n) r]
          exact mul_le_mul_of_nonneg_right hmass (pow_nonneg hr n)
  intro x hx
  have hlim : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr hc
  have hnon := ge_of_tendsto hlim (Eventually.of_forall (fun n => hb n x hx))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hnon)
