-- Prove2me | Definitions.hex_61.hex_9a.Def_DerivativeChainContinuation_Sixth12TwoBounds
-- name    : DerivativeChainContinuation_Sixth12TwoBounds
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:55:24.030224+00:00
-- url     : https://prove2.me/theorems/619a977b-3fdc-495a-8878-269573270230
-- title:
--   Sixth12Two Bounds supporting facts
-- statement:
--   Exact coefficient norm bounds on the stated parameter disk for the specified normalized sixth-power inverse branch. These proved estimates are used inside its branch-function definitions, with all disk and radius hypotheses retained.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12Two_bound_0 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12TwoC0 t‖ ≤ 3 / 500000000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Two_bound_1 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12TwoC1 t‖ ≤ 1 / 20
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Two_bound_2 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12TwoC2 t‖ ≤ 13
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Two_bound_3 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12TwoC3 t‖ ≤ 15
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Two_bound_4 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12TwoC4 t‖ ≤ 1
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoBounds.lean, lines 13-15, SHA-256 e886fdb14ce00c53a9eab99fece6790cb78b1c5be9939afd02f77173aa94f802. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoBounds.lean, lines 17-19, SHA-256 e886fdb14ce00c53a9eab99fece6790cb78b1c5be9939afd02f77173aa94f802. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoBounds.lean, lines 21-23, SHA-256 e886fdb14ce00c53a9eab99fece6790cb78b1c5be9939afd02f77173aa94f802. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoBounds.lean, lines 25-27, SHA-256 e886fdb14ce00c53a9eab99fece6790cb78b1c5be9939afd02f77173aa94f802. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoBounds.lean, lines 9-11, SHA-256 e886fdb14ce00c53a9eab99fece6790cb78b1c5be9939afd02f77173aa94f802. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_1c.hex_e7.Def_DerivativeChainContinuation_Sixth12TwoData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth12Two_bound_0 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12TwoC0 t‖≤3/500000000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12TwoC0Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12TwoC0Coeffs,Fin.sum_univ_succ]

theorem sixth12Two_bound_1 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12TwoC1 t‖≤1/20 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12TwoC1Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12TwoC1Coeffs,Fin.sum_univ_succ]

theorem sixth12Two_bound_2 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12TwoC2 t‖≤13 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12TwoC2Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12TwoC2Coeffs,Fin.sum_univ_succ]

theorem sixth12Two_bound_3 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12TwoC3 t‖≤15 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12TwoC3Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12TwoC3Coeffs,Fin.sum_univ_succ]

theorem sixth12Two_bound_4 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12TwoC4 t‖≤1 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12TwoC4Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12TwoC4Coeffs,Fin.sum_univ_succ]
end DerivativeChainContinuation


