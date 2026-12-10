-- Prove2me | solution 1 for Formalism.MainNotions.Wire.FamGLmin.nuFull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:15:27.397544+00:00
-- url     : https://prove2.me/submissions/19a41120-90eb-4be5-aec7-a5f605c47aee

import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_51.hex_77.Def_Formalism_SharpRestriction_SmoothDesignExistence_LinkGLOBALPk
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_84.hex_c9.Def_Formalism_SharpRestriction_GlobalSchurBounds_PropositionTwoFiveFamilyOfAdmitted
import Definitions.hex_6f.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_Imports
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_01.hex_12.Def_Formalism_SharpRestriction_SmoothDesignExistence_AtMostOneExceptionalRealCharacter
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares
import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLd
import Definitions.hex_d7.hex_32.Def_Formalism_LocalToGlobal_Divisibility_BrJoint
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Theorems.hex_ac.hex_05.Thm_Formalism_MainNotions_Wire_family_theorems_two_and_five
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_3a.hex_6b.Thm_Formalism_MainNotions_FamU_and
import Theorems.hex_84.hex_11.Thm_Formalism_MainNotions_Lnk_nuFullF_of
import Theorems.hex_10.hex_c7.Thm_Formalism_MainNotions_Pk_Closed_of_class
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_04.hex_73.Thm_Formalism_MainNotions_lvlF_of
import Theorems.hex_1f.hex_4d.Thm_Formalism_MainNotions_nuCommensF_min


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Wire
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.Lnk Formalism.L2.GlobalTheoryTheory
namespace Formalism.MainNotions.Wire
namespace FamGLmin
theorem _root_.solution {𝒞 : FamClass} {C5 : ℝ} (h : FamGLmin 𝒞 C5)
    (hTu : ∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → TuSize Fm) : Closed 𝒞 fun Fm _ => NuFullF Fm :=
  ((h.hW.and (h.hμ.and (h.hI.and (h.hR.and h.hB)))).and
    (Closed.of_class (P := fun Fm _ => TuSize Fm) fun Fm _ hc => hTu Fm hc)).imp
    fun Fm _ _ ⟨⟨hW, hμ, hI, hR, hB⟩, hT⟩ => by
      obtain ⟨hT2, hT5⟩ := family_theorems_two_and_five Fm hW hμ hI hR hB
      exact nuFullF_of Fm (nuCommensF_min Fm (lvlF_of Fm (Formalism.L2.GlobalTheoryTheory.Places.settingF_of Fm hT) hT2 hT5))
end FamGLmin
end Formalism.MainNotions.Wire
