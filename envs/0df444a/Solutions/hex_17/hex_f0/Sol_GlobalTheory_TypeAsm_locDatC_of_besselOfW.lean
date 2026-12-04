-- Prove2me | solution 1 for GlobalTheory.TypeAsm.locDatC_of_besselOfW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:04:42.924482+00:00
-- url     : https://prove2.me/submissions/7ab26699-3c19-402f-9c0b-07c007b2884f

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_b9.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GoodLoc
import Definitions.hex_13.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopLocPf
import Definitions.hex_80.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ChoiceFinal
import Definitions.hex_af.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefWeightedLocUncond
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstFactDecLow
import Definitions.hex_ba.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocDatCOfBesselOfW
import Theorems.hex_43.hex_44.Thm_Formalism_L2_SG_LocWSOf_goodS_of
import Theorems.hex_24.hex_0c.Thm_Formalism_L2_SG_LocWSOf_goodW_of
import Theorems.hex_d1.hex_03.Thm_Formalism_L2_SG_Pf_LocF_locFactor_holds
import Theorems.hex_55.hex_6b.Thm_Formalism_L2_SG_Pf_choiceExists
import Theorems.hex_ae.hex_be.Thm_Formalism_L2_SG_Pf_colsTypeTr
import Theorems.hex_6f.hex_b7.Thm_Formalism_L2_SG_Pf_dsTr
import Theorems.hex_86.hex_a3.Thm_Formalism_L2_SG_Pf_goodSRest_all
import Theorems.hex_e3.hex_94.Thm_Formalism_L2_SG_Pf_haarTr
import Theorems.hex_ba.hex_d2.Thm_Formalism_L2_SG_Pf_wuBesselOfLoc_all
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open GlobalTheory GlobalTheory.TypeAsm
namespace GlobalTheory.TypeAsm
theorem _root_.solution (hBW : Formalism.L2.SG.LocWSOf.BesselOfW) : LocDatC := by
  haveI : Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc := ⟨GlobalTheory.Sloc.CoefWeighted.coefWeightedLoc_uncond⟩
  haveI : Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow := ⟨GlobalTheory.DecTransport.decLow_main⟩
  intro D X hne hG hT
  obtain ⟨C⟩ := Formalism.L2.SG.Pf.choiceExists X 1 one_pos
  have hB : WuBessel C := Formalism.L2.SG.Pf.wuBesselOfLoc_all C hG hBW
    (Formalism.L2.SG.Pf.LocF.locFactor_holds hG C) (fun τ => Formalism.L2.SG.Pf.dsTr C τ)
    (fun τ => Formalism.L2.SG.Pf.haarTr C τ) (fun u τ => Formalism.L2.SG.Pf.colsTypeTr C u τ)
  refine ⟨C, hB, Formalism.L2.SG.Pf.LocF.locFactor_holds hG C, fun u τ => ⟨?_, ?_⟩⟩
  · exact goodW_of C u u τ (Formalism.L2.SG.Pf.colsTypeTr C u τ) (Formalism.L2.SG.Pf.colsTypeTr C u τ)
      (Formalism.L2.SG.Pf.zTr C u τ) (Formalism.L2.SG.Pf.zTr C u τ) (Formalism.L2.SG.Pf.haarTr C τ)
  · exact goodS_of _ u u τ (Formalism.L2.SG.Pf.goodSRest_all hG hT _ u u τ)
end GlobalTheory.TypeAsm
