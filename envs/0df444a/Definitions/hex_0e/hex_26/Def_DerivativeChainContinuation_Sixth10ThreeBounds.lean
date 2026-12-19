-- Prove2me | Definitions.hex_0e.hex_26.Def_DerivativeChainContinuation_Sixth10ThreeBounds
-- name    : DerivativeChainContinuation_Sixth10ThreeBounds
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:54:42.43297+00:00
-- url     : https://prove2.me/theorems/0e26205b-c5ac-443d-a186-3a1a20f331b7
-- title:
--   Sixth10Three Bounds supporting facts
-- statement:
--   Exact coefficient norm bounds on the stated parameter disk for the specified normalized sixth-power inverse branch. These proved estimates are used inside its branch-function definitions, with all disk and radius hypotheses retained.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth10Three_bound_0 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth10ThreeC0 t‖ ≤ 1 / 1000000000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10Three_bound_1 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth10ThreeC1 t‖ ≤ 1 / 1000
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10Three_bound_2 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth10ThreeC2 t‖ ≤ 2
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10Three_bound_3 : ∀ (t : ℂ), ‖t‖ ≤ 2 → ‖DerivativeChainContinuation.sixth10ThreeC3 t‖ ≤ 1
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeBounds.lean, lines 13-15, SHA-256 25b10528c34272499d394c0e2607d4e995a30602f495b87fa08df2886027a768. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeBounds.lean, lines 17-19, SHA-256 25b10528c34272499d394c0e2607d4e995a30602f495b87fa08df2886027a768. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeBounds.lean, lines 21-23, SHA-256 25b10528c34272499d394c0e2607d4e995a30602f495b87fa08df2886027a768. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeBounds.lean, lines 9-11, SHA-256 25b10528c34272499d394c0e2607d4e995a30602f495b87fa08df2886027a768. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_56.hex_8a.Def_DerivativeChainContinuation_Sixth10ThreeData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem sixth10Three_bound_0 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth10ThreeC0 t‖≤1/1000000000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth10ThreeC0Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth10ThreeC0Coeffs,Fin.sum_univ_succ]

theorem sixth10Three_bound_1 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth10ThreeC1 t‖≤1/1000 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth10ThreeC1Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth10ThreeC1Coeffs,Fin.sum_univ_succ]

theorem sixth10Three_bound_2 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth10ThreeC2 t‖≤2 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth10ThreeC2Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth10ThreeC2Coeffs,Fin.sum_univ_succ]

theorem sixth10Three_bound_3 (t : ℂ) (ht : ‖t‖≤2) : ‖sixth10ThreeC3 t‖≤1 := by
  apply (DerivativeChainPrivate.norm_real_power_sum_le sixth10ThreeC3Coeffs t 2 (by norm_num) ht).trans
  norm_num (config := {maxSteps := 1000000}) [sixth10ThreeC3Coeffs,Fin.sum_univ_succ]
end DerivativeChainContinuation


