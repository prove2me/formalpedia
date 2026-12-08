-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.real_dominated_path_budget_limits
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:12:41.475659+00:00
-- url     : https://prove2.me/submissions/580cf5c4-5270-44eb-bc25-6276caeb595d

import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ) (G H : Ω → ℝ) (hH : Integrable H P)
    (hF : ∀ n, AEStronglyMeasurable (F n) P)
    (hBound : ∀ n, ∀ᵐ w ∂P, ‖F n w‖ ≤ H w)
    (hLim : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 (G w))) :
    Integrable G P ∧ (∀ n, Integrable (F n) P) ∧
      Tendsto (fun n => ∫ w, F n w ∂P) atTop (𝓝 (∫ w, G w ∂P)) := by
  have hFi : ∀ n, Integrable (F n) P := fun n => hH.mono' (hF n) (hBound n)
  have hGm : AEStronglyMeasurable G P := aestronglyMeasurable_of_tendsto_ae atTop hF hLim
  have hGb : ∀ᵐ w ∂P, ‖G w‖ ≤ H w := by
    filter_upwards [hLim, ae_all_iff.2 hBound] with w hw hb
    exact le_of_tendsto hw.norm (Filter.Eventually.of_forall hb)
  exact ⟨hH.mono' hGm hGb, hFi, tendsto_integral_of_dominated_convergence H hF hH hBound hLim⟩

