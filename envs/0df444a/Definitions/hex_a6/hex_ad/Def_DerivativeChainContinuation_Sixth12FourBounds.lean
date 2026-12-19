-- Prove2me | Definitions.hex_a6.hex_ad.Def_DerivativeChainContinuation_Sixth12FourBounds
-- name    : DerivativeChainContinuation_Sixth12FourBounds
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:55:19.790191+00:00
-- url     : https://prove2.me/theorems/a6ad95ad-3d61-477e-96e0-d67332cb2d6b
-- title:
--   Sixth12Four Bounds supporting facts
-- statement:
--   Exact coefficient norm bounds on the stated parameter disk for the specified normalized sixth-power inverse branch. These proved estimates are used inside its branch-function definitions, with all disk and radius hypotheses retained.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12Four_bound_0 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12FourC0 t‖ ≤ 3 / 500000000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Four_bound_1 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12FourC1 t‖ ≤ 1 / 20
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Four_bound_2 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12FourC2 t‖ ≤ 13
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Four_bound_3 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12FourC3 t‖ ≤ 15
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Four_bound_4 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth12FourC4 t‖ ≤ 1
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourBounds.lean, lines 13-15, SHA-256 9a20806910a7dc2f8460adfd7e9cfa4579ac311998ee5eaec8a45bd6e13af864. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourBounds.lean, lines 17-19, SHA-256 9a20806910a7dc2f8460adfd7e9cfa4579ac311998ee5eaec8a45bd6e13af864. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourBounds.lean, lines 21-23, SHA-256 9a20806910a7dc2f8460adfd7e9cfa4579ac311998ee5eaec8a45bd6e13af864. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourBounds.lean, lines 25-27, SHA-256 9a20806910a7dc2f8460adfd7e9cfa4579ac311998ee5eaec8a45bd6e13af864. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourBounds.lean, lines 9-11, SHA-256 9a20806910a7dc2f8460adfd7e9cfa4579ac311998ee5eaec8a45bd6e13af864. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_c3.hex_64.Def_DerivativeChainContinuation_Sixth12FourData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth12Four_bound_0 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12FourC0 t‖≤3/500000000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12FourC0Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12FourC0Coeffs,Fin.sum_univ_succ]

theorem sixth12Four_bound_1 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12FourC1 t‖≤1/20 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12FourC1Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12FourC1Coeffs,Fin.sum_univ_succ]

theorem sixth12Four_bound_2 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12FourC2 t‖≤13 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12FourC2Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12FourC2Coeffs,Fin.sum_univ_succ]

theorem sixth12Four_bound_3 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12FourC3 t‖≤15 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12FourC3Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12FourC3Coeffs,Fin.sum_univ_succ]

theorem sixth12Four_bound_4 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth12FourC4 t‖≤1 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth12FourC4Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth12FourC4Coeffs,Fin.sum_univ_succ]
end DerivativeChainContinuation


