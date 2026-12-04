-- Prove2me | solution 1 for GlobalTheory.DecInputs.decLow_and_decInf_and_kFinSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:12:21.095175+00:00
-- url     : https://prove2.me/submissions/4a009cae-ffbf-4abd-b615-1aa617af7b83

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_f9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecLowAndKFinDecayOfGapOfDecAll
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecLowAndDecInfAndKFinSmooth
import Theorems.hex_ae.hex_54.Thm_Formalism_L2_SG_BesselDiscreteSeries_decInf
import Theorems.hex_c5.hex_28.Thm_Formalism_L2_SG_LitS_kFinSmooth_pi
import Theorems.hex_34.hex_ed.Thm_GlobalTheory_DecTransport_decLow_holds
import Theorems.hex_fd.hex_8e.Thm_P2M_Formalism_L2_SG_Pf_admitted_kFinSmooth__aad424e35ea4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DecInputs
namespace GlobalTheory.DecInputs
theorem _root_.solution :
    Formalism.FourierDecayAlt.ThreeDimData.DecLow ∧ Formalism.FourierDecayAlt.ThreeDimData.DecInf ∧ PI.KFinSmooth :=
  ⟨GlobalTheory.DecTransport.decLow_holds, Formalism.L2.SG.BesselDiscreteSeries.decInf,
    Formalism.L2.SG.LitS.kFinSmooth_pi Formalism.L2.SG.Pf.admitted.kFinSmooth'⟩
end GlobalTheory.DecInputs
