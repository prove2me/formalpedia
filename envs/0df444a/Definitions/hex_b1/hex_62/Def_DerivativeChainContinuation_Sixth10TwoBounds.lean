-- Prove2me | Definitions.hex_b1.hex_62.Def_DerivativeChainContinuation_Sixth10TwoBounds
-- name    : DerivativeChainContinuation_Sixth10TwoBounds
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:53:36.534571+00:00
-- url     : https://prove2.me/theorems/b16211be-7b79-4d47-98b9-64e1dbb42b25
-- title:
--   Sixth10Two Bounds supporting facts
-- statement:
--   Exact coefficient norm bounds on the stated parameter disk for the specified normalized sixth-power inverse branch. These proved estimates are used inside its branch-function definitions, with all disk and radius hypotheses retained.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth10Two_bound_0 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth10TwoC0 t‖ ≤ 1 / 1000000000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10Two_bound_1 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth10TwoC1 t‖ ≤ 1 / 1000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10Two_bound_2 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth10TwoC2 t‖ ≤ 2
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10Two_bound_3 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth10TwoC3 t‖ ≤ 1
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoBounds.lean, lines 13-15, SHA-256 9f6c8cbb19f803c7fcf8ed6b6617032f9b7dca5796e0c211055bfdaa461b989a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoBounds.lean, lines 17-19, SHA-256 9f6c8cbb19f803c7fcf8ed6b6617032f9b7dca5796e0c211055bfdaa461b989a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoBounds.lean, lines 21-23, SHA-256 9f6c8cbb19f803c7fcf8ed6b6617032f9b7dca5796e0c211055bfdaa461b989a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoBounds.lean, lines 9-11, SHA-256 9f6c8cbb19f803c7fcf8ed6b6617032f9b7dca5796e0c211055bfdaa461b989a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_31.hex_c6.Def_DerivativeChainContinuation_Sixth10TwoData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth10Two_bound_0 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth10TwoC0 t‖≤1/1000000000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth10TwoC0Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth10TwoC0Coeffs,Fin.sum_univ_succ]

theorem sixth10Two_bound_1 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth10TwoC1 t‖≤1/1000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth10TwoC1Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth10TwoC1Coeffs,Fin.sum_univ_succ]

theorem sixth10Two_bound_2 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth10TwoC2 t‖≤2 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth10TwoC2Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth10TwoC2Coeffs,Fin.sum_univ_succ]

theorem sixth10Two_bound_3 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth10TwoC3 t‖≤1 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth10TwoC3Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth10TwoC3Coeffs,Fin.sum_univ_succ]
end DerivativeChainContinuation


