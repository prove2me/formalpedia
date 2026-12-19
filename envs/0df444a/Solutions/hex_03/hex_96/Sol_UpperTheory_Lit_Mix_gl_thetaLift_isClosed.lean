-- Prove2me | solution 1 for UpperTheory.Lit.Mix.gl_thetaLift_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T09:52:56.232123+00:00
-- url     : https://prove2.me/submissions/f351ca33-4352-421c-b7d1-f9418bf59db3

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_1a.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnMixed
import Definitions.hex_0b.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaLiftGeneralLinearStatement
import Definitions.hex_8d.hex_61.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaLiftGlOfZelevinskyClassification
import Definitions.hex_24.hex_a4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_GlThetaLiftIsClosed
import Theorems.hex_07.hex_1b.Thm_UpperTheory_Lit_HoweDuality_thetaLift_gl_of_zelevinsky_classification


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Mix
namespace UpperTheory.Lit.Mix
theorem _root_.solution : _root_.GlobalTheory.ThetaLiftGL.ThetaLiftGeneralLinearStatement := _root_.UpperTheory.Lit.HoweDuality.thetaLift_gl_of_zelevinsky_classification polynomialRing
end UpperTheory.Lit.Mix
