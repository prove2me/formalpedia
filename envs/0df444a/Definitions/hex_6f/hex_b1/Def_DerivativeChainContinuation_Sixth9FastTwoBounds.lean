-- Prove2me | Definitions.hex_6f.hex_b1.Def_DerivativeChainContinuation_Sixth9FastTwoBounds
-- name    : DerivativeChainContinuation_Sixth9FastTwoBounds
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:53:00.423844+00:00
-- url     : https://prove2.me/theorems/6fb11561-eb25-46c9-9e8f-7602c1f51bd5
-- title:
--   Sixth9Fast Two Bounds supporting facts
-- statement:
--   Exact coefficient norm bounds on the stated parameter disk for the specified normalized sixth-power inverse branch. These proved estimates are used inside its branch-function definitions, with all disk and radius hypotheses retained.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth9FastTwo_bound_0 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth9FastTwoC0 t‖ ≤ 1 / 1000000000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastTwo_bound_1 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth9FastTwoC1 t‖ ≤ 1 / 1000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastTwo_bound_2 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth9FastTwoC2 t‖ ≤ 1
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastTwo_bound_3 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth9FastTwoC3 t‖ ≤ 1
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoBounds.lean, lines 13-15, SHA-256 86e11f73a7bd7a42627d84d4d4f3bef08bf96593786b427e76d6ca3200497bea. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoBounds.lean, lines 17-19, SHA-256 86e11f73a7bd7a42627d84d4d4f3bef08bf96593786b427e76d6ca3200497bea. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoBounds.lean, lines 21-23, SHA-256 86e11f73a7bd7a42627d84d4d4f3bef08bf96593786b427e76d6ca3200497bea. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoBounds.lean, lines 9-11, SHA-256 86e11f73a7bd7a42627d84d4d4f3bef08bf96593786b427e76d6ca3200497bea. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_71.hex_c0.Def_DerivativeChainContinuation_Sixth9FastTwoData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth9FastTwo_bound_0 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth9FastTwoC0 t‖≤1/1000000000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth9FastTwoC0Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastTwoC0Coeffs,Fin.sum_univ_succ]

theorem sixth9FastTwo_bound_1 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth9FastTwoC1 t‖≤1/1000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth9FastTwoC1Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastTwoC1Coeffs,Fin.sum_univ_succ]

theorem sixth9FastTwo_bound_2 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth9FastTwoC2 t‖≤1 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth9FastTwoC2Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastTwoC2Coeffs,Fin.sum_univ_succ]

theorem sixth9FastTwo_bound_3 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth9FastTwoC3 t‖≤1 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth9FastTwoC3Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastTwoC3Coeffs,Fin.sum_univ_succ]
end DerivativeChainContinuation


