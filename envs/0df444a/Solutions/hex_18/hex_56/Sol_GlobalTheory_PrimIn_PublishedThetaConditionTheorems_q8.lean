-- Prove2me | solution 1 for GlobalTheory.PrimIn.PublishedThetaConditionTheorems.q8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:46:35.338759+00:00
-- url     : https://prove2.me/submissions/a45dd48a-c28c-45dd-bad5-2341924e303d

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatticeFramesOfHyps
import Definitions.hex_c1.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_HeckeFormOfDoubling
import Definitions.hex_bd.hex_51.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_Hypotheses3
import Theorems.hex_69.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_sw
import Theorems.hex_55.hex_91.Thm_Formalism_InvariantFactorPaths_PW_GlRel_sw
import Theorems.hex_72.hex_15.Thm_GlobalTheory_Core_Rk_SW_heckeFormNS_of_heckeForm
import Theorems.hex_ce.hex_71.Thm_P2M_GlobalTheory_Core_Rk_IP_heckeForm_of_doubling__e7079b580362


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimIn
namespace GlobalTheory.PrimIn
namespace PublishedThetaConditionTheorems
theorem _root_.solution (h : _root_.GlobalTheory.PrimIn.PublishedThetaConditionTheorems) : ∀ D : Formalism.BasicNotions.D7, GlobalTheory.Core.Rk.SW.HeckeFormNS D := fun D =>
  GlobalTheory.Core.Rk.SW.heckeFormNS_of_heckeForm
    (_root_.GlobalTheory.Core.Rk.IP.heckeForm_of_doubling' h.q13 h.q2 h.q7 h.sw h.q9 h.q10 D)
end PublishedThetaConditionTheorems
end GlobalTheory.PrimIn
