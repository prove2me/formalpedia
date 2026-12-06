-- Prove2me | solution 1 for GlobalTheory.T.cuspFormRapidKernelSmoothSpan_smooth_cuspidal_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:31:16.308716+00:00
-- url     : https://prove2.me/submissions/d6f9f489-c4e5-470e-bd77-051d4c788946

import Mathlib
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_82.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBoundStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a2.hex_7e.Thm_GlobalTheory_JSW_mspanR_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), GlobalTheory.Published.CuspFormsBoundedGL → ∀ (π : CuspSub E a), π.IsUnitary → ∀ F ∈ GlobalTheory.JSW.mspanR π, ∃ φ : Sm E a, φ.1 = F ∧ (∀ l : List (Lie E a), (GlobalTheory.GLFin.word l φ).1 ∈ GlobalTheory.JSW.mspanR π) ∧ IsCuspidal F ∧ ∃ C : ℝ, ∀ g, ‖F g‖ ≤ C := by
  first | exact @GlobalTheory.JSW.mspanR_smooth | exact GlobalTheory.JSW.mspanR_smooth | (intros; apply GlobalTheory.JSW.mspanR_smooth <;> assumption)
end _root_.GlobalTheory.T
