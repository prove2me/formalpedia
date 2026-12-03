-- Prove2me | solution 1 for MonteCarloBound.LowerBound.theorem2_loo_expectation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:01.058038+00:00
-- url     : https://prove2.me/submissions/522cc765-69b6-4554-b5a3-9845792a6be3

import Mathlib
import Definitions.hex_8c.hex_f5.Def_SolutionQuality_SRP_Setting
import Definitions.hex_e3.hex_6c.Def_MonteCarloBound_LowerBound_Setting

open MeasureTheory ProbabilityTheory SolutionQuality.SRP MonteCarloBound.LowerBound

theorem solution {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → Ξ) (hξ : IsIIDSample P μ ξ)
    (f : E d → Ξ → ℝ) (X : Set (E d)) (n : ℕ)
    (hzmeas : Measurable (fun s : ℕ → Ξ => saaValue f X s n))
    (i : ℕ) :
    ∫ ω, looValue f X (fun j => ξ j ω) n i ∂P =
      ∫ ω, saaValue f X (fun j => ξ j ω) n ∂P := by
  rcases hξ with ⟨hξmeas, hξind, hξlaw⟩
  have hskip : Function.Injective (skipIndex i) := by
    intro a b hab
    by_cases ha : a < i <;> by_cases hb : b < i <;>
      simp [skipIndex, ha, hb] at hab <;> omega
  have hdeleted : iIndepFun (fun j => ξ (skipIndex i j)) P :=
    iIndepFun.precomp hskip hξind
  have hdeletedmeas : ∀ j, Measurable (ξ (skipIndex i j)) :=
    fun j => hξmeas (skipIndex i j)
  have hpaths : IdentDistrib
      (fun ω j => ξ (skipIndex i j) ω) (fun ω j => ξ j ω) P P := by
    refine ⟨(measurable_pi_iff.2 hdeletedmeas).aemeasurable,
      (measurable_pi_iff.2 hξmeas).aemeasurable, ?_⟩
    rw [hdeleted.map_fun_eq_infinitePi_map hdeletedmeas,
      hξind.map_fun_eq_infinitePi_map hξmeas]
    simp only [hξlaw]
  simpa only [Function.comp_def, looValue] using (hpaths.comp hzmeas).integral_eq
