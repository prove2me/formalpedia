-- Prove2me | Definitions.hex_93.hex_89.Def_DerivativeChainContinuation_Sixth11TwoBounds
-- name    : DerivativeChainContinuation_Sixth11TwoBounds
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:52:54.463477+00:00
-- url     : https://prove2.me/theorems/9389870f-d17e-4313-a570-afd01cceef6c
-- title:
--   Sixth11Two Bounds supporting facts
-- statement:
--   Exact coefficient norm bounds on the stated parameter disk for the specified normalized sixth-power inverse branch. These proved estimates are used inside its branch-function definitions, with all disk and radius hypotheses retained.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11Two_bound_0 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth11TwoC0 t‖ ≤ 1 / 1000000000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Two_bound_1 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth11TwoC1 t‖ ≤ 1 / 20
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Two_bound_2 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth11TwoC2 t‖ ≤ 6
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Two_bound_3 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth11TwoC3 t‖ ≤ 2
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoBounds.lean, lines 13-15, SHA-256 e265a0ec6520fece4b089caba6698351d30722a53597a4a09ab8eb34aa830de9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoBounds.lean, lines 17-19, SHA-256 e265a0ec6520fece4b089caba6698351d30722a53597a4a09ab8eb34aa830de9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoBounds.lean, lines 21-23, SHA-256 e265a0ec6520fece4b089caba6698351d30722a53597a4a09ab8eb34aa830de9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoBounds.lean, lines 9-11, SHA-256 e265a0ec6520fece4b089caba6698351d30722a53597a4a09ab8eb34aa830de9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_6c.hex_bc.Def_DerivativeChainContinuation_Sixth11TwoData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth11Two_bound_0 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth11TwoC0 t‖≤1/1000000000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth11TwoC0Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth11TwoC0Coeffs,Fin.sum_univ_succ]

theorem sixth11Two_bound_1 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth11TwoC1 t‖≤1/20 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth11TwoC1Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth11TwoC1Coeffs,Fin.sum_univ_succ]

theorem sixth11Two_bound_2 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth11TwoC2 t‖≤6 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth11TwoC2Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth11TwoC2Coeffs,Fin.sum_univ_succ]

theorem sixth11Two_bound_3 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth11TwoC3 t‖≤2 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth11TwoC3Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth11TwoC3Coeffs,Fin.sum_univ_succ]
end DerivativeChainContinuation


