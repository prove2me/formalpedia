-- Prove2me | Definitions.hex_3a.hex_b6.Def_DerivativeChainContinuation_Sixth11ThreeBounds
-- name    : DerivativeChainContinuation_Sixth11ThreeBounds
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:52:45.579303+00:00
-- url     : https://prove2.me/theorems/3ab6f515-7067-4127-b461-dd46ddcb2e25
-- title:
--   Sixth11Three Bounds supporting facts
-- statement:
--   Exact coefficient norm bounds on the stated parameter disk for the specified normalized sixth-power inverse branch. These proved estimates are used inside its branch-function definitions, with all disk and radius hypotheses retained.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11Three_bound_0 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth11ThreeC0 t‖ ≤ 1 / 1000000000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Three_bound_1 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth11ThreeC1 t‖ ≤ 1 / 20
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Three_bound_2 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth11ThreeC2 t‖ ≤ 6
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Three_bound_3 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth11ThreeC3 t‖ ≤ 2
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeBounds.lean, lines 13-15, SHA-256 5ffa6de2d012386700882de3264e2b344fbae138ecdcf82f5c7309fbdebeed4e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeBounds.lean, lines 17-19, SHA-256 5ffa6de2d012386700882de3264e2b344fbae138ecdcf82f5c7309fbdebeed4e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeBounds.lean, lines 21-23, SHA-256 5ffa6de2d012386700882de3264e2b344fbae138ecdcf82f5c7309fbdebeed4e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeBounds.lean, lines 9-11, SHA-256 5ffa6de2d012386700882de3264e2b344fbae138ecdcf82f5c7309fbdebeed4e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_ee.hex_73.Def_DerivativeChainContinuation_Sixth11ThreeData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth11Three_bound_0 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth11ThreeC0 t‖≤1/1000000000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth11ThreeC0Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth11ThreeC0Coeffs,Fin.sum_univ_succ]

theorem sixth11Three_bound_1 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth11ThreeC1 t‖≤1/20 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth11ThreeC1Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth11ThreeC1Coeffs,Fin.sum_univ_succ]

theorem sixth11Three_bound_2 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth11ThreeC2 t‖≤6 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth11ThreeC2Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth11ThreeC2Coeffs,Fin.sum_univ_succ]

theorem sixth11Three_bound_3 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth11ThreeC3 t‖≤2 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth11ThreeC3Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth11ThreeC3Coeffs,Fin.sum_univ_succ]
end DerivativeChainContinuation


