-- Prove2me | solution 1 for CompanionTheory.Lime.BM.besselOfW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:19.01249+00:00
-- url     : https://prove2.me/submissions/e20bf3e1-1c3b-452e-b336-42b56bdbf1a4

import Definitions.hex_f6.hex_21.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_WuFinal
import Definitions.hex_22.hex_d1.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AmplitudeOrbitalIntegral
import Definitions.hex_43.hex_86.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSchurOfDec
import Definitions.hex_51.hex_1d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfUniqGap
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_b8.hex_cd.Def_CompanionTheory_AutomorphicTheory_RankOneTori_KDense
import Definitions.hex_6f.hex_12.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_UniqGapOfBmu
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0f.hex_ad.Thm_Formalism_MainNotions_BridgeCS3dBOW_besselOfW_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM
namespace CompanionTheory.Lime.BM
theorem _root_.solution (h : CompanionTheory.Bmu.BesselMapUniqGap) : Formalism.L2.SG.LocWSOf.BesselOfW :=
  Formalism.MainNotions.BridgeCS3dBOW.besselOfW_gap h
end CompanionTheory.Lime.BM
