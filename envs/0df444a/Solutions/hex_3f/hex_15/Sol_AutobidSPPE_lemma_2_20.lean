-- Prove2me | solution 1 for AutobidSPPE.lemma_2_20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:34:30.353953+00:00
-- url     : https://prove2.me/submissions/e21663f4-d53c-4f11-b3f1-530e4017ee83

import Mathlib
import Definitions.hex_07.hex_8e.Def_AutobidSPPE_Lib_Dyn
open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) :
    ∀ αstar : Fin n → ℝ, IsBayesianSPPE vbar ρ tie αstar →
      ∀ α : Fin n → ℝ, (fun i => vbar i * α i) ∈ endpointBox vbar ρ →
        ‖α - αstar‖ ≤ Perr vhat ρ * Real.sqrt (potential vbar vhat ρ α) := by
  apply AutobidSPPE.lemma_2_20_core <;> assumption
