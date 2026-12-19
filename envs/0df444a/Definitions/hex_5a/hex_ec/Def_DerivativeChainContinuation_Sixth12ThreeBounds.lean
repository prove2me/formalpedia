-- Prove2me | Definitions.hex_5a.hex_ec.Def_DerivativeChainContinuation_Sixth12ThreeBounds
-- name    : DerivativeChainContinuation_Sixth12ThreeBounds
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:54:37.085621+00:00
-- url     : https://prove2.me/theorems/5aec8e73-691a-419f-b2e3-f380aef359dd
-- title:
--   Sixth12Three Bounds supporting facts
-- statement:
--   Exact coefficient norm bounds on the stated parameter disk for the specified normalized sixth-power inverse branch. These proved estimates are used inside its branch-function definitions, with all disk and radius hypotheses retained.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12Three_bound_0 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12ThreeC0 t‖ ≤ 3 / 500000000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Three_bound_1 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12ThreeC1 t‖ ≤ 1 / 20
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Three_bound_2 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12ThreeC2 t‖ ≤ 13
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Three_bound_3 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12ThreeC3 t‖ ≤ 15
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Three_bound_4 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12ThreeC4 t‖ ≤ 1
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeBounds.lean, lines 13-15, SHA-256 4959928df835e8efb997e6b291ed5209791fd4c9bebe44d0080c7e23857fab44. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeBounds.lean, lines 17-19, SHA-256 4959928df835e8efb997e6b291ed5209791fd4c9bebe44d0080c7e23857fab44. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeBounds.lean, lines 21-23, SHA-256 4959928df835e8efb997e6b291ed5209791fd4c9bebe44d0080c7e23857fab44. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeBounds.lean, lines 25-27, SHA-256 4959928df835e8efb997e6b291ed5209791fd4c9bebe44d0080c7e23857fab44. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeBounds.lean, lines 9-11, SHA-256 4959928df835e8efb997e6b291ed5209791fd4c9bebe44d0080c7e23857fab44. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_58.hex_a2.Def_DerivativeChainContinuation_Sixth12ThreeData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth12Three_bound_0 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12ThreeC0 t‖≤3/500000000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12ThreeC0Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12ThreeC0Coeffs,Fin.sum_univ_succ]

theorem sixth12Three_bound_1 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12ThreeC1 t‖≤1/20 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12ThreeC1Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12ThreeC1Coeffs,Fin.sum_univ_succ]

theorem sixth12Three_bound_2 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12ThreeC2 t‖≤13 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12ThreeC2Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12ThreeC2Coeffs,Fin.sum_univ_succ]

theorem sixth12Three_bound_3 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12ThreeC3 t‖≤15 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12ThreeC3Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12ThreeC3Coeffs,Fin.sum_univ_succ]

theorem sixth12Three_bound_4 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12ThreeC4 t‖≤1 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12ThreeC4Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12ThreeC4Coeffs,Fin.sum_univ_succ]
end DerivativeChainContinuation


