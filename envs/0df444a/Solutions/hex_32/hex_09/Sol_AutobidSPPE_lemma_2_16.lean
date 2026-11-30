-- Prove2me | solution 1 for AutobidSPPE.lemma_2_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:23:10.991269+00:00
-- url     : https://prove2.me/submissions/2623018e-fa82-4236-a1f8-ea68d19dcb69

import Mathlib
import Definitions.hex_07.hex_8e.Def_AutobidSPPE_Lib_Dyn
open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    (∀ y ∈ endpointBox vbar ρ, ∀ i : Fin n,
      ‖fun j : {j : Fin n // j < i} => y j - condEq vbar ρ i.val y j‖ ≤
        Ctri vhat ρ * ⨆ k : {k : Fin n // k < i}, |condError vbar ρ k.1 y|) ∧
    (∀ y ∈ endpointBox vbar ρ, ∀ ystar : Fin n → ℝ, IsCondEq vbar ρ n ystar →
      ‖y - ystar‖ ≤ Ctri vhat ρ * ⨆ i, |condError vbar ρ i y| ∧
      Ctri vhat ρ * ⨆ i, |condError vbar ρ i y| ≤
        Ctri vhat ρ * W vhat ρ ^ (n - 1) * weightedError vbar vhat ρ y) := by
  apply AutobidSPPE.lemma_2_16_core <;> assumption
