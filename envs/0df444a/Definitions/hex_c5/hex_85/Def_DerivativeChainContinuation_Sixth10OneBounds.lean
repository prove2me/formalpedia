-- Prove2me | Definitions.hex_c5.hex_85.Def_DerivativeChainContinuation_Sixth10OneBounds
-- name    : DerivativeChainContinuation_Sixth10OneBounds
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:54:55.979506+00:00
-- url     : https://prove2.me/theorems/c585c885-f2cd-48f0-9bf6-66310a521897
-- title:
--   Sixth10One Bounds supporting facts
-- statement:
--   Exact coefficient norm bounds on the stated parameter disk for the specified normalized sixth-power inverse branch. These proved estimates are used inside its branch-function definitions, with all disk and radius hypotheses retained.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth10One_bound_0 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth10OneC0 t‖ ≤ 1 / 1000000000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10One_bound_1 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth10OneC1 t‖ ≤ 1 / 1000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10One_bound_2 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth10OneC2 t‖ ≤ 2
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10One_bound_3 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth10OneC3 t‖ ≤ 1
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10OneBounds.lean, lines 13-15, SHA-256 e98e72b6a9aae8c828c31224b9cb712ec7df17da5e7ce0c840f796804f007cc3. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10OneBounds.lean, lines 17-19, SHA-256 e98e72b6a9aae8c828c31224b9cb712ec7df17da5e7ce0c840f796804f007cc3. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10OneBounds.lean, lines 21-23, SHA-256 e98e72b6a9aae8c828c31224b9cb712ec7df17da5e7ce0c840f796804f007cc3. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10OneBounds.lean, lines 9-11, SHA-256 e98e72b6a9aae8c828c31224b9cb712ec7df17da5e7ce0c840f796804f007cc3. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_c9.hex_ad.Def_DerivativeChainContinuation_Sixth10OneData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth10One_bound_0 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth10OneC0 t‖≤1/1000000000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth10OneC0Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth10OneC0Coeffs,Fin.sum_univ_succ]

theorem sixth10One_bound_1 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth10OneC1 t‖≤1/1000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth10OneC1Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth10OneC1Coeffs,Fin.sum_univ_succ]

theorem sixth10One_bound_2 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth10OneC2 t‖≤2 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth10OneC2Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth10OneC2Coeffs,Fin.sum_univ_succ]

theorem sixth10One_bound_3 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth10OneC3 t‖≤1 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth10OneC3Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth10OneC3Coeffs,Fin.sum_univ_succ]
end DerivativeChainContinuation


