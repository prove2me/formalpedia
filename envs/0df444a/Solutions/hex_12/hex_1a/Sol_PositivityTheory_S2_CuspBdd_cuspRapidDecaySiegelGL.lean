-- Prove2me | solution 1 for PositivityTheory.S2.CuspBdd.cuspRapidDecaySiegelGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:01:43.170745+00:00
-- url     : https://prove2.me/submissions/0bcffedf-1892-47f1-89ce-ac7bdc241b73

import Definitions.hex_69.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothAutomorphicOpenInvariant
import Definitions.hex_5d.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RapidDecayOfOneParabolicBounds
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenLevel
import Definitions.hex_07.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAddHaarMeasureUnipMeasure
import Definitions.hex_0f.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGrowthUniform
import Definitions.hex_c5.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchLieDerivativeExists
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_b7.hex_a2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CuspRapidDecayGL_CuspRapidDecaySiegelGL
import Theorems.hex_85.hex_1f.Thm_GlobalTheory_CompanionTheory_ArchSmooth_sm_mem_archSmooth
import Theorems.hex_30.hex_ad.Thm_GlobalTheory_CompanionTheory_AutLevel_exists_open_level
import Theorems.hex_24.hex_6a.Thm_GlobalTheory_CompanionTheory_BoxBound_box_bound
import Theorems.hex_ca.hex_05.Thm_GlobalTheory_CompanionTheory_CuspBridge_isCuspidal_of_isCuspForm
import Theorems.hex_48.hex_01.Thm_GlobalTheory_CompanionTheory_GGPS_ggps_bound
import Theorems.hex_16.hex_53.Thm_GlobalTheory_CompanionTheory_HCRep_uJ_eq_conv
import Theorems.hex_fc.hex_e9.Thm_GlobalTheory_CompanionTheory_LeftInv_isLeftInvariant_of_isAutForm
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_CompanionTheory_SiegelDecay_rapid_decay_of_one_parabolic_bounds
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.S2 PositivityTheory.S2.CuspBdd
namespace PositivityTheory.S2.CuspBdd
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecaySiegelGL := by
  intro E _ _ _ a φ hφ
  have hs := GlobalTheory.CompanionTheory.ArchSmooth.sm_mem_archSmooth E a φ
  exact GlobalTheory.CompanionTheory.SiegelDecay.rapid_decay_of_one_parabolic_bounds E a φ.1 (ContAut.continuous_of_isOpen_stab E a φ hφ.1.level)
    (GlobalTheory.CompanionTheory.GGPS.ggps_bound E a φ.1 hs (GlobalTheory.CompanionTheory.LeftInv.isLeftInvariant_of_isAutForm E a φ hφ.1) (GlobalTheory.CompanionTheory.AutLevel.exists_open_level E a φ hφ.1) (GlobalTheory.CompanionTheory.CuspBridge.isCuspidal_of_isCuspForm E a φ hφ)
      (GlobalTheory.CompanionTheory.HCRep.uJ_eq_conv E a φ hs hφ.1) (GlobalTheory.CompanionTheory.BoxBound.box_bound E a φ hφ.1))
end PositivityTheory.S2.CuspBdd
