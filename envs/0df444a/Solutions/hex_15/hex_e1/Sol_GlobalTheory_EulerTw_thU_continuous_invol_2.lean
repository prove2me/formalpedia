-- Prove2me | solution 2 for GlobalTheory.EulerTw.thU_continuous_invol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:24.927189+00:00
-- url     : https://prove2.me/submissions/4d4cd025-5429-4489-942a-34d51f5f16d6

import Mathlib
import Definitions.hex_a3.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsum
import Definitions.hex_47.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSrcMemOrb
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_25.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThUContinuousInvol
import Theorems.hex_d1.hex_4b.Thm_GlobalTheory_EulerTw_continuous_prjG
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_30.hex_fa.Thm_GlobalTheory_CuspRep_continuous_conjFin
import Theorems.hex_94.hex_68.Thm_GlobalTheory_EulerTw_Comm_thF_thF
import Theorems.hex_81.hex_a2.Thm_GlobalTheory_EulerTw_Comm_thU_val
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTw
namespace GlobalTheory.EulerTw
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (u : Pl E),
    Continuous (GlobalTheory.EulerTw.thU E n u) ∧ ∀ g, GlobalTheory.EulerTw.thU E n u (GlobalTheory.EulerTw.thU E n u g) = g := by
  intro E _ _ _ n u
  refine ⟨?_, fun g => Subtype.ext ?_⟩
  · have hT : Continuous (thF E n) := GlobalTheory.ThetaPull.continuous_thetaGL _ (continuous_conjFin _)
    exact (((continuous_prjG E n (orb E u)).comp hT).comp continuous_subtype_val).subtype_mk _
  · rw [Comm.thU_val, Comm.thU_val, Comm.thF_thF]
end GlobalTheory.EulerTw
