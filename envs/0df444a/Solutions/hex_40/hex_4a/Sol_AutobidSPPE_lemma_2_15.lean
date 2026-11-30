-- Prove2me | solution 1 for AutobidSPPE.lemma_2_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:34:04.235254+00:00
-- url     : https://prove2.me/submissions/1696b289-c571-44d5-bd9e-789b7532a8a7

import Mathlib
import Definitions.hex_bb.hex_07.Def_AutobidSPPE_Lib_Ind
open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    ∀ (i : Fin n) (yh : Fin n → ℝ), IsCondEq vbar ρ (i.val + 1) yh →
      ∀ yt : Fin n → ℝ, IsCondEq vbar ρ i.val yt → (∀ j : Fin n, i < j → yt j = yh j) →
        (yt i = yh i → yt i - endpointResponse vbar ρ yt i = 0) ∧
        (yt i ≠ yh i →
          gammaLow vhat ρ ≤ (yt i - endpointResponse vbar ρ yt i) / (yt i - yh i) ∧
          (yt i - endpointResponse vbar ρ yt i) / (yt i - yh i) ≤ b0 vhat ρ) := by
  apply AutobidSPPE.lemma_2_15_core <;> assumption
