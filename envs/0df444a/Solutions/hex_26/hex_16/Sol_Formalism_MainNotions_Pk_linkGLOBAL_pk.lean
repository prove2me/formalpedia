-- Prove2me | solution 1 for Formalism.MainNotions.Pk.linkGLOBAL_pk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:44:35.266154+00:00
-- url     : https://prove2.me/submissions/efae40fb-efa9-4367-b427-6756e4a0d6ab

import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_51.hex_77.Def_Formalism_SharpRestriction_SmoothDesignExistence_LinkGLOBALPk
import Theorems.hex_3d.hex_af.Thm_Formalism_MainNotions_Pk_closed_CH
import Theorems.hex_ee.hex_ac.Thm_Formalism_MainNotions_Pk_settingF_pk
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and
import Theorems.hex_a9.hex_86.Thm_Formalism_MainNotions_linkGLOBAL_pk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory
namespace Formalism.MainNotions.Pk
theorem _root_.solution (𝒞 : FamClass) (Cabs C0 eL C3 crystallineComparison C22 : ℝ) (hCabs : 0 ≤ Cabs) (heL : 0 ≤ eL) (hC0 : 1 ≤ C0)
    (h : FamGL 𝒞 C0 eL C3 crystallineComparison C22) :
    Closed 𝒞 fun Fm CH => Fm.CoverAll → TuSize Fm → DGamSize Fm → LinkGLOBAL Fm Cabs CH C0 Cabs eL :=
  ((closed_CH 𝒞).and (h.s59.and (h.s22.and (h.s23.and (h.s24.and (h.s10.and (h.provedFourF.and (h.provedFiveF.and (h.hF3.and (h.tVol.and (h.tOm.and (h.tFree.and (h.tTh.and (h.t7.and (h.tCV.and h.t10))))))))))))))).imp
    fun Fm CH _ ⟨hCH, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ hCov hT =>
      Formalism.MainNotions.linkGLOBAL_pk Fm Cabs CH C0 eL C3 crystallineComparison C22 hCabs hCH heL hC0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
        (settingF_pk Fm hT) b14 b15 hCov hT
end Formalism.MainNotions.Pk
