-- Prove2me | solution 1 for AutobidSPPE.theorem_2_19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:16:08.799269+00:00
-- url     : https://prove2.me/submissions/e4226428-a134-4051-ad1e-14c1b2fc22d3

import Mathlib
import Definitions.hex_07.hex_8e.Def_AutobidSPPE_Lib_Dyn
open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ) :
    ∀ α0 : Fin n → ℝ, (∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ N : ℕ, 1 ≤ N → ∃ t < N,
        ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 t)‖ ^ 2 ≤ Cres vhat ρ τ / N) ∧
      Summable (fun t => ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 t)‖ ^ 2) ∧
      ∃ αstar : Fin n → ℝ, IsBayesianSPPE vbar ρ tie αstar ∧
        (∀ β, IsBayesianSPPE vbar ρ tie β → β = αstar) ∧
        Filter.Tendsto (iterate vbar ρ tie τ α0) Filter.atTop (nhds αstar) := by
  apply AutobidSPPE.theorem_2_19_core <;> assumption
