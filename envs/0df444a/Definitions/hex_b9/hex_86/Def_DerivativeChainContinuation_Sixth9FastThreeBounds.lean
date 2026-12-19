-- Prove2me | Definitions.hex_b9.hex_86.Def_DerivativeChainContinuation_Sixth9FastThreeBounds
-- name    : DerivativeChainContinuation_Sixth9FastThreeBounds
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:53:43.399319+00:00
-- url     : https://prove2.me/theorems/b986a086-93cc-4500-80df-b9fa153b54ba
-- title:
--   Sixth9Fast Three Bounds supporting facts
-- statement:
--   Exact coefficient norm bounds on the stated parameter disk for the specified normalized sixth-power inverse branch. These proved estimates are used inside its branch-function definitions, with all disk and radius hypotheses retained.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth9FastThree_bound_0 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth9FastThreeC0 t‖ ≤ 1 / 1000000000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastThree_bound_1 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth9FastThreeC1 t‖ ≤ 1 / 1000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastThree_bound_2 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth9FastThreeC2 t‖ ≤ 1
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastThree_bound_3 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth9FastThreeC3 t‖ ≤ 1
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeBounds.lean, lines 13-15, SHA-256 d806b2dca51977854957e4fcd0af2ddba6a570572269105f02432947cd3d0c8e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeBounds.lean, lines 17-19, SHA-256 d806b2dca51977854957e4fcd0af2ddba6a570572269105f02432947cd3d0c8e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeBounds.lean, lines 21-23, SHA-256 d806b2dca51977854957e4fcd0af2ddba6a570572269105f02432947cd3d0c8e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeBounds.lean, lines 9-11, SHA-256 d806b2dca51977854957e4fcd0af2ddba6a570572269105f02432947cd3d0c8e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_73.hex_cc.Def_DerivativeChainContinuation_Sixth9FastThreeData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth9FastThree_bound_0 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth9FastThreeC0 t‖≤1/1000000000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth9FastThreeC0Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastThreeC0Coeffs,Fin.sum_univ_succ]

theorem sixth9FastThree_bound_1 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth9FastThreeC1 t‖≤1/1000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth9FastThreeC1Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastThreeC1Coeffs,Fin.sum_univ_succ]

theorem sixth9FastThree_bound_2 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth9FastThreeC2 t‖≤1 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth9FastThreeC2Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastThreeC2Coeffs,Fin.sum_univ_succ]

theorem sixth9FastThree_bound_3 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth9FastThreeC3 t‖≤1 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth9FastThreeC3Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastThreeC3Coeffs,Fin.sum_univ_succ]
end DerivativeChainContinuation


