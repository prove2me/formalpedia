-- Prove2me | solution 1 for AutobidSPPE.section_2_2_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:20:37.943842+00:00
-- url     : https://prove2.me/submissions/0c19751f-b8c0-4104-8bfb-ea83022f453b

import Mathlib
import Definitions.hex_62.hex_46.Def_AutobidSPPE_Lib_RespModel
open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) :
    (∀ α : Fin n → ℝ, (∀ i, α i ∈ Set.Icc (0 : ℝ) 1) → ∀ i,
      spend vbar tie α i = endpointSpend (fun j => vbar j * α j) i ∧
      endpointResponse vbar ρ (fun j => vbar j * α j) i = vbar i * response vbar ρ tie α i) ∧
    ∀ α : Fin n → ℝ, IsBayesianSPPE vbar ρ tie α ↔
      ((∀ i, α i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, response vbar ρ tie α i = α i) := by
  apply AutobidSPPE.section_2_2_core <;> assumption
