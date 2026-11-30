-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.long_orbital_integral_multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:51:20.540069+00:00
-- url     : https://prove2.me/submissions/70d8f646-cbcf-4ea3-bc3e-c081c96ee8be

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_cf.hex_f8.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_hMat_rev
import Theorems.hex_a0.hex_8e.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_omLong_eq
import Theorems.hex_a2.hex_66.Thm_Formalism_FourierDecayAlt_P_PBJ_nnpow_ne
import Theorems.hex_2b.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_hMat_inj
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ
open Formalism.FourierDecayAlt.P.PBJ.Om
namespace Formalism.FourierDecayAlt.P.PBJ
theorem _root_.solution : OmLongTop := by
  intro β hβ n
  refine ⟨_, nnpow_ne β hβ (Fintype.card (G.UT (n + 1))), ?_⟩
  intro σ d z V _ _ _ Φ hz hM
  obtain ⟨rfl, rfl⟩ := Fub.hMat_inj σ Fin.revPerm d (fun _ => z) (fun _ => hz) (hM.trans (hMat_rev (n + 1) z).symm)
  exact omLong_eq β n z Φ
end Formalism.FourierDecayAlt.P.PBJ
