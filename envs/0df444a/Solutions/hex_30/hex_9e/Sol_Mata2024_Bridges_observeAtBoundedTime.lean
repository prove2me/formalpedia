-- Prove2me | solution 1 for Mata2024.Bridges.observeAtBoundedTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:18.530518+00:00
-- url     : https://prove2.me/submissions/42d54903-679e-4a10-9c5f-705a43ece272

import Theorems.hex_b7.hex_ee.Thm_Mata2024_Bridges_rightContinuousJointEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (hX : Adapted F X)
    (hC : ∀ ω s, ContinuousWithinAt (fun u => X u ω) (Ici s) s)
    (t : ℝ≥0) (T : Ω → ℝ≥0) (hm : Measurable[F t] T) (hT : ∀ ω, T ω ≤ t) :
    Measurable[F t] (fun ω => X (T ω) ω) := by
  let V (s : ℝ≥0) (ω : Ω) := X (min t s) ω
  have hc (ω : Ω) (s : ℝ≥0) : ContinuousWithinAt (fun u => V u ω) (Ici s) s :=
    ContinuousWithinAt.comp (f := fun u : ℝ≥0 => min t u)
      (g := fun u : ℝ≥0 => X u ω) (hC ω (min t s))
      (continuous_const.min continuous_id).continuousWithinAt
      (fun _ hu => show min t s ≤ min t _ from min_le_min_left t hu)
  have hJ : Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod (F t)] (fun z : ℝ≥0 × Ω => V z.1 z.2) :=
    @Mata2024.Bridges.rightContinuousJointEvaluation Ω (F t) V
      (fun s => (hX (min t s)).mono (F.mono (min_le_left _ _)) le_rfl) hc
  have hQ : Measurable[F t] (fun ω => V (T ω) ω) := hJ.comp (hm.prodMk measurable_id)
  have he (ω : Ω) : V (T ω) ω = X (T ω) ω := by simp [V,min_eq_right (hT ω)]
  simpa only [he] using hQ
