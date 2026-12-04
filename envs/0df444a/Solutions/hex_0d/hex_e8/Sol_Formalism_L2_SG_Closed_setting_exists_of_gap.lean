-- Prove2me | solution 1 for Formalism.L2.SG.Closed.setting_exists_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:40:13.681219+00:00
-- url     : https://prove2.me/submissions/b33dcd6c-3f7f-4a8f-8728-3162d7ff48b2

import Definitions.hex_06.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_CoefWeightedLocHolds
import Definitions.hex_0e.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFromLoc
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Definitions.hex_46.hex_5d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NUnimodLoc
import Definitions.hex_a6.hex_5d.Def_Formalism_PeriodIntegrals_NUnimodLoc
import Definitions.hex_be.hex_72.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotProdK
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_aa.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_SettingExistsOfGap
import Theorems.hex_f8.hex_29.Thm_Formalism_L2_SG_Closed_NUnimodLoc_holds
import Theorems.hex_03.hex_92.Thm_Formalism_L2_SG_Closed_QuotProdK_holds
import Theorems.hex_c4.hex_10.Thm_Formalism_L2_SG_Closed_BesselNVGap_holds
import Theorems.hex_c2.hex_e3.Thm_Formalism_L2_SG_Closed_BunExists_holds
import Theorems.hex_1a.hex_1c.Thm_Formalism_L2_SG_Closed_CoefWeightedLoc_holds
import Theorems.hex_04.hex_02.Thm_Formalism_L2_SG_Closed_GapBigOfGapHyp_holds
import Theorems.hex_70.hex_83.Thm_Formalism_L2_SG_Closed_InstExists_holds
import Theorems.hex_ab.hex_c3.Thm_Formalism_L2_SG_Closed_LatExists_of_primesInClasses
import Theorems.hex_ff.hex_3b.Thm_Formalism_L2_SG_Closed_MExists_holds
import Theorems.hex_a9.hex_6a.Thm_Formalism_L2_SG_Closed_MuExists_holds
import Theorems.hex_12.hex_f8.Thm_Formalism_L2_SG_Closed_PiExists_holds
import Theorems.hex_d9.hex_17.Thm_Formalism_L2_SG_Closed_PsiExists_holds
import Theorems.hex_84.hex_7b.Thm_Formalism_L2_SG_Closed_RefExists_holds
import Theorems.hex_f8.hex_49.Thm_Formalism_L2_SG_Closed_WlocExists_holds
import Theorems.hex_ef.hex_05.Thm_Formalism_L2_SG_Closed_XuExists_holds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_SG_Pf_WFL_locHNProps_holds
import Theorems.hex_ee.hex_56.Thm_Formalism_L2_SG_Pf_WFL_weighted_block_exists_of_local_data


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.SplitPrimeNormLemmas
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
open Formalism.L2.SG.Pf.WFL
variable [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.HighestWeightExists] [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.DiscreteSeriesExistsG] [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram] [Fact Formalism.L2.SG.SplitPrimeNormLemmas.BesselNVGap]
namespace Formalism.L2.SG.Closed
theorem _root_.solution (hPC : Formalism.L2.SG.Pf.LatEx.PrimesInClasses)
    (D : D7) (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) :
    ∃ X : Formalism.L2.SG.HidaSetting.HidaSetting D, ∃ hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I, X.MeasTie hb := by
  obtain ⟨A⟩ := InstExists_holds D
  obtain ⟨L⟩ := LatExists_of_primesInClasses hPC D
  obtain ⟨P⟩ := PsiExists_holds D A
  obtain ⟨Rf⟩ := RefExists_holds D A L
  obtain ⟨Xu⟩ := XuExists_holds D A L Rf
  obtain ⟨Bu⟩ := BunExists_holds D CoefWeightedLoc_holds hG A L P Rf
  obtain ⟨Pi⟩ := PiExists_holds D A L
  obtain ⟨Mu⟩ := MuExists_holds D A L
  obtain ⟨Wb⟩ := weighted_block_exists_of_local_data QuotProdK_holds locHNProps_holds NUnimodLoc_holds D BesselNVGap_holds
    CoefWeightedLoc_holds WlocExists_holds (GapBigOfGapHyp_holds D) hG A L P Rf Bu Pi Mu
  obtain ⟨Mb, hb, hM⟩ := MExists_holds D A L P Rf Xu Bu Pi Mu Wb
  exact ⟨mk A L P Rf Xu Bu Pi Mu Wb Mb, hb, hM⟩
end Formalism.L2.SG.Closed
