-- Prove2me | solution 1 for GlobalTheory.T.schurComplementExtensionFunction_blockDiag_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:06:36.867487+00:00
-- url     : https://prove2.me/submissions/d87ca2f7-6fe8-4f67-8690-256083647a8d

import Mathlib
import Definitions.hex_ee.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurComplementExtensionFunctionBlockDiagApply
import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_12.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurComplementExtensionFunctionBlockDiagApplyStatement
import Theorems.hex_09.hex_9c.Thm_GlobalTheory_SchurExt_schurF_blockGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (m r : ℕ) (β : GA E (m + 1) → ℂ) (b₁ : GA E (r + 1) → ℂ) (χ : (Fin (r + 1) → Fin (m + 1) → Cinf E) → ℝ), ∀ h : GA E (m + 1), schurF β b₁ χ (GroundTheory.Automorphic.FourierWhittaker.blockGL (by omega : m + 1 ≤ m + r + 1 + 1) h) = β h * b₁ 1 * (χ 0 : ℂ) := by
  first | (exact @GlobalTheory.SchurExt.schurF_blockGL) | (exact GlobalTheory.SchurExt.schurF_blockGL) | (intros; apply GlobalTheory.SchurExt.schurF_blockGL  <;> assumption)
end _root_.GlobalTheory.T
