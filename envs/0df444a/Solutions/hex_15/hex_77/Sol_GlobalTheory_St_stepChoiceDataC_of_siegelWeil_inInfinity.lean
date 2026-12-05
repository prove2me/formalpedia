-- Prove2me | solution 1 for GlobalTheory.St.stepChoiceDataC_of_siegelWeil_inInfinity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:21:17.773046+00:00
-- url     : https://prove2.me/submissions/b7c6fae9-3135-4c73-8d26-ba66eca88e5f

import Mathlib
import Definitions.hex_2d.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataChoiceLeaves
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_83.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdConvHoldsGen
import Definitions.hex_99.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SwxsOfSiegelWeil
import Definitions.hex_6b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepChoiceConstantsCOfSiegelWeilAtInfinity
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
theorem solution :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent →
    (∀ (D : Formalism.BasicNotions.D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word),
      Formalism.L2.SG.ConcreteSettingExists.GapHyp D → Formalism.L2.SG.RealObj.InInfinityX X u u' 1) →
    Formalism.L2.SG.NGAnalytic.StepChoiceConstantsC := by
  exact fun h hI => Formalism.L2.SG.Pf.choice_massData (GlobalTheory.St.swxs_of_siegelWeil h)
    Formalism.L2.SG.Pf.ProdConvCut2.prodConv_onTied hI
