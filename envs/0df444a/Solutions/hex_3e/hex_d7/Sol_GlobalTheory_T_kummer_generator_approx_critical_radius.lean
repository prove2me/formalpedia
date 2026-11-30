-- Prove2me | solution 1 for GlobalTheory.T.kummer_generator_approx_critical_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:23:03.410615+00:00
-- url     : https://prove2.me/submissions/93313db2-8afc-476d-bb31-bac801f2e0f7

import Mathlib
import Definitions.hex_43.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerGeneratorApproxCriticalRadius
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_9f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerGeneratorApproxCriticalRadiusStatement
import Theorems.hex_be.hex_b1.Thm_GlobalTheory_AlmostEt_kummer_approx_critical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ F : Subfield L, ApproxRoot p v F → v (p : L) < 1 → ∀ α : L, α ^ p ∈ F → 0 < v (p : L) → ∀ s : ℝ≥0, 1 < s → ∃ y ∈ F, v (α - y) ^ (p - 1) ≤ s * v (p : L) * v α ^ (p - 1) := by
  first | exact @GlobalTheory.AlmostEt.kummer_approx_critical | exact GlobalTheory.AlmostEt.kummer_approx_critical | (intros; apply GlobalTheory.AlmostEt.kummer_approx_critical <;> assumption)
end _root_.GlobalTheory.T
