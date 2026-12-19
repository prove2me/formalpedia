-- Prove2me | Definitions.hex_b4.hex_10.Def_DerivativeChainContinuation_Sixth12OneBounds
-- name    : DerivativeChainContinuation_Sixth12OneBounds
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:54:17.056978+00:00
-- url     : https://prove2.me/theorems/b4103f68-4cdc-40e3-ae2b-73bde6597452
-- title:
--   Sixth12One Bounds supporting facts
-- statement:
--   Exact coefficient norm bounds on the stated parameter disk for the specified normalized sixth-power inverse branch. These proved estimates are used inside its branch-function definitions, with all disk and radius hypotheses retained.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12One_bound_0 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12OneC0 t‖ ≤ 3 / 500000000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12One_bound_1 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12OneC1 t‖ ≤ 1 / 20
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12One_bound_2 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12OneC2 t‖ ≤ 13
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12One_bound_3 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12OneC3 t‖ ≤ 15
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12One_bound_4 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12OneC4 t‖ ≤ 1
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneBounds.lean, lines 13-15, SHA-256 a759cc55b623a291321027c6e9777aa04e9bb96037138b9d3fbcae0d0a51af33. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneBounds.lean, lines 17-19, SHA-256 a759cc55b623a291321027c6e9777aa04e9bb96037138b9d3fbcae0d0a51af33. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneBounds.lean, lines 21-23, SHA-256 a759cc55b623a291321027c6e9777aa04e9bb96037138b9d3fbcae0d0a51af33. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneBounds.lean, lines 25-27, SHA-256 a759cc55b623a291321027c6e9777aa04e9bb96037138b9d3fbcae0d0a51af33. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneBounds.lean, lines 9-11, SHA-256 a759cc55b623a291321027c6e9777aa04e9bb96037138b9d3fbcae0d0a51af33. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_60.hex_fe.Def_DerivativeChainContinuation_Sixth12OneData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth12One_bound_0 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12OneC0 t‖≤3/500000000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12OneC0Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12OneC0Coeffs,Fin.sum_univ_succ]

theorem sixth12One_bound_1 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12OneC1 t‖≤1/20 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12OneC1Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12OneC1Coeffs,Fin.sum_univ_succ]

theorem sixth12One_bound_2 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12OneC2 t‖≤13 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12OneC2Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12OneC2Coeffs,Fin.sum_univ_succ]

theorem sixth12One_bound_3 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12OneC3 t‖≤15 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12OneC3Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12OneC3Coeffs,Fin.sum_univ_succ]

theorem sixth12One_bound_4 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12OneC4 t‖≤1 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12OneC4Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12OneC4Coeffs,Fin.sum_univ_succ]
end DerivativeChainContinuation


