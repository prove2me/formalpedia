-- Prove2me | solution 1 for BramsonQueueing.Instability.no_simultaneous_service
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:12:12.99099+00:00
-- url     : https://prove2.me/submissions/9a361123-a782-46ed-8a67-82486897985c

import Mathlib
import Definitions.hex_90.hex_f2.Def_BramsonQueueing_Instability_LuKumarRun
import Theorems.hex_71.hex_69.Thm_BramsonQueueing_Instability_queue_separation

open MeasureTheory ProbabilityTheory Filter BramsonQueueing.Instability
open scoped ENNReal

theorem solution {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {d : LuKumarParameters} {p : LuKumarPrimitives Ω d}
    {z₀ : Fin 4 → ℕ} (r : LuKumarRun p z₀) :
    ∀ᵐ ω, tauZero r ω < ⊤ ∧
      ∀ t : ℝ, 0 ≤ t → tauZero r ω ≤ ENNReal.ofReal t →
        ¬ (0 < serviceRate (r.Z t ω) 1 ∧ 0 < serviceRate (r.Z t ω) 3) := by
  filter_upwards [queue_separation r] with ω h
  refine ⟨h.1, fun t ht hτ hs => ?_⟩
  rcases h.2 t ht hτ with h1 | h3
  · have := hs.1
    simp [serviceRate, h1] at this
  · have := hs.2
    simp [serviceRate, h3] at this
