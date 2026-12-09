-- Prove2me | solution 1 for Noba2021.Bridges.cashGapConvergenceFromSingularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:05:35.695046+00:00
-- url     : https://prove2.me/submissions/8c72d2f1-40bd-4409-9aca-1adff5e4ac5c

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_91.hex_1c.Thm_Noba2021_Bridges_commonDecreasingCashLimitZero
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A B : ℕ → ℝ≥0 → ℝ)
    (hnA : ∀ n t, 0 ≤ A n t) (hnB : ∀ n t, 0 ≤ B n t)
    (hmA : ∀ n, Monotone (A n)) (hmB : ∀ n, Monotone (B n))
    (hrA : ∀ n t, ContinuousWithinAt (A n) (Ici t) t)
    (hrB : ∀ n t, ContinuousWithinAt (B n) (Ici t) t)
    (haA : ∀ t, Antitone (fun n => A n t))
    (haB : ∀ t, Antitone (fun n => B n t))
    (hgA : ∀ n m, n ≤ m → Monotone (fun t => A n t-A m t))
    (hgB : ∀ n m, n ≤ m → Monotone (fun t => B n t-B m t))
    (he : ∀ t, Tendsto (fun n => A n t-B n t) atTop (𝓝 0))
    (μ ν : Measure ℝ) (hAμ : pathMeasure (A 0) ≤ μ) (hBν : pathMeasure (B 0) ≤ ν)
    (hSing : μ ⟂ₘ ν) :
    ∀ t, Tendsto (fun n => A n t) atTop (𝓝 0) ∧ Tendsto (fun n => B n t) atTop (𝓝 0) := by
  obtain ⟨S,_,hS,hSc⟩ := hSing
  have hSn : pathMeasure (A 0) S = 0 := le_antisymm ((hAμ S).trans hS.le) bot_le
  have hTn : pathMeasure (B 0) Sᶜ = 0 := le_antisymm ((hBν Sᶜ).trans hSc.le) bot_le
  refine Noba2021.Bridges.commonDecreasingCashLimitZero A B hnA hnB hmA hmB hrA hrB haA haB
    hgA hgB he (fun _ => S) (fun _ => Sᶜ) ?_ (fun _ => ⟨0,hSn⟩) (fun _ => ⟨0,hTn⟩)
  simpa only [iUnion_const] using union_compl_self S
