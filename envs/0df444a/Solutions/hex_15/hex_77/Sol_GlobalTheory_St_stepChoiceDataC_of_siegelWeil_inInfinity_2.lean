-- Prove2me | solution 2 for GlobalTheory.St.stepChoiceDataC_of_siegelWeil_inInfinity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:44:19.322407+00:00
-- url     : https://prove2.me/submissions/fdb56b8a-a9d0-449c-a025-e8909baa337f

import Mathlib
import Definitions.hex_2d.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataChoiceLeaves
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_83.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdConvHoldsGen
import Definitions.hex_99.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SwxsOfSiegelWeil
import Definitions.hex_6b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepChoiceConstantsCOfSiegelWeilAtInfinity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_12.hex_7a.Thm_Formalism_L2_SG_Pf_ProdConvCut2_prodConv_onTied
import Theorems.hex_76.hex_01.Thm_Formalism_L2_SG_Pf_choice_massData
import Theorems.hex_fc.hex_5b.Thm_GlobalTheory_St_swxs_of_siegelWeil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.St
namespace GlobalTheory.St
theorem _root_.solution :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent →
    (∀ (D : Formalism.BasicNotions.D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word),
      Formalism.L2.SG.ConcreteSettingExists.GapHyp D → Formalism.L2.SG.RealObj.InInfinityX X u u' 1) →
    Formalism.L2.SG.NGAnalytic.StepChoiceConstantsC :=
  fun h hI => Formalism.L2.SG.Pf.choice_massData (GlobalTheory.St.swxs_of_siegelWeil h)
    Formalism.L2.SG.Pf.ProdConvCut2.prodConv_onTied hI
end GlobalTheory.St
