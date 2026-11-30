-- Prove2me | solution 1 for AutobidSPPE.theorem_2_21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:34:30.427704+00:00
-- url     : https://prove2.me/submissions/d21e1023-991e-4dde-9684-1d52e3385f7f

import Mathlib
import Definitions.hex_07.hex_8e.Def_AutobidSPPE_Lib_Dyn
open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ) :
    ∀ α0 : Fin n → ℝ, (∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ αstar : Fin n → ℝ, IsBayesianSPPE vbar ρ tie αstar → ∀ t : ℕ, T0 τ ≤ t →
        ‖iterate vbar ρ tie τ α0 t - αstar‖ ≤ Perr vhat ρ * theta vhat ρ τ ^ (t - T0 τ) ∧
        ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 t)‖ ≤
          Qres vhat ρ * theta vhat ρ τ ^ (t - T0 τ) := by
  apply AutobidSPPE.theorem_2_21_core <;> assumption
