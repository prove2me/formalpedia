-- Prove2me | solution 1 for GlobalTheory.T.kp_implies_cuspidal_spectrum_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:24:12.485409+00:00
-- url     : https://prove2.me/submissions/ee3c83ed-f316-4830-acc9-bf0554ecc53f

import Mathlib
import Definitions.hex_03.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KpImpliesCuspidalSpectrumGL
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_bc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KpImpliesCuspidalSpectrumGLStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_22.hex_01.Thm_GlobalTheory_ThK_cuspidalSpectrumGL_of_KP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → GlobalTheory.Published.CuspidalSpectrumGL := by
  first | exact @GlobalTheory.ThK.cuspidalSpectrumGL_of_KP | exact GlobalTheory.ThK.cuspidalSpectrumGL_of_KP | (intros; apply GlobalTheory.ThK.cuspidalSpectrumGL_of_KP <;> assumption)
end _root_.GlobalTheory.T
