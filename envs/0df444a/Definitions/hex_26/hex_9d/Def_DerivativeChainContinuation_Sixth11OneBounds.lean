-- Prove2me | Definitions.hex_26.hex_9d.Def_DerivativeChainContinuation_Sixth11OneBounds
-- name    : DerivativeChainContinuation_Sixth11OneBounds
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:53:59.680072+00:00
-- url     : https://prove2.me/theorems/269de790-fc55-4374-b044-c83dd217e55e
-- title:
--   Sixth11One Bounds supporting facts
-- statement:
--   Exact coefficient norm bounds on the stated parameter disk for the specified normalized sixth-power inverse branch. These proved estimates are used inside its branch-function definitions, with all disk and radius hypotheses retained.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11One_bound_0 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth11OneC0 t‖ ≤ 1 / 1000000000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11One_bound_1 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth11OneC1 t‖ ≤ 1 / 20
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11One_bound_2 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth11OneC2 t‖ ≤ 6
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11One_bound_3 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth11OneC3 t‖ ≤ 2
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneBounds.lean, lines 13-15, SHA-256 08d13f4d7e34b34fb98a31e9073adbe9192e225dc2ec17e716b506119619012e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneBounds.lean, lines 17-19, SHA-256 08d13f4d7e34b34fb98a31e9073adbe9192e225dc2ec17e716b506119619012e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneBounds.lean, lines 21-23, SHA-256 08d13f4d7e34b34fb98a31e9073adbe9192e225dc2ec17e716b506119619012e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneBounds.lean, lines 9-11, SHA-256 08d13f4d7e34b34fb98a31e9073adbe9192e225dc2ec17e716b506119619012e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_85.hex_45.Def_DerivativeChainContinuation_Sixth11OneData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth11One_bound_0 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth11OneC0 t‖≤1/1000000000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth11OneC0Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth11OneC0Coeffs,Fin.sum_univ_succ]

theorem sixth11One_bound_1 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth11OneC1 t‖≤1/20 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth11OneC1Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth11OneC1Coeffs,Fin.sum_univ_succ]

theorem sixth11One_bound_2 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth11OneC2 t‖≤6 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth11OneC2Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth11OneC2Coeffs,Fin.sum_univ_succ]

theorem sixth11One_bound_3 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth11OneC3 t‖≤2 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth11OneC3Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth11OneC3Coeffs,Fin.sum_univ_succ]
end DerivativeChainContinuation


