-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.shift_extra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:32.406147+00:00
-- url     : https://prove2.me/submissions/82f24244-b348-4a8a-a308-6997f96f3b12

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_4a.hex_4b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_hyp_of_rel
import Theorems.hex_f3.hex_90.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_ssDown
import Theorems.hex_64.hex_a2.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_ssMixed
import Theorems.hex_85.hex_df.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_ssComm
import Theorems.hex_4c.hex_49.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_curv
import Theorems.hex_d2.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx4_curv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.NF.SExtra := by
  intro P A _ _ _ d hP _ hRel hS
  have hd := NFx4.SX.hyp_of_rel d hRel
  have hND := fun l (hl : l ∈ Finset.Icc 1 (P.k - 1)) => NFx4.SX.ssDown hd hP hS hl
  exact ⟨NFx4.SX.curv hd hP hS hND, fun l hl => ⟨hND l hl, fun j hj hjl =>
    ⟨NFx4.SX.ssComm hd hP hS hl hj hjl, NFx4.SX.ssMixed hd hP hS hl hj hjl⟩⟩⟩
end Formalism.FourierDecayAlt.P
