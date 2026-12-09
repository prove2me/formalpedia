-- Prove2me | solution 2 for SignlessLaplacianCore.chebV_mono_and_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:22:01.617927+00:00
-- url     : https://prove2.me/submissions/f74f3cd6-53f4-4075-bac4-593c3fad0ec7

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R
import Theorems.hex_e3.hex_54.Thm_SignlessLaplacianCore_chebV_succ_succ

open SignlessLaplacianCore

theorem solution (m : Nat) :
    chebV m ≤ chebV (m + 1) ∧ chebV m % 2 = m % 2 ∧ chebV (m + 1) % 2 = (m + 1) % 2 := by
  induction m with
  | zero => exact ⟨by decide, rfl, rfl⟩
  | succ j ih =>
    rcases ih with ⟨hle, hp0, hp1⟩
    have hrec : chebV (j + 2) = 4 * chebV (j + 1) - chebV j := chebV_succ_succ j
    refine ⟨?_, hp1, ?_⟩
    · rw [hrec]; omega
    · rw [hrec]; omega
