-- Prove2me | solution 1 for GlobalTheory.HeckePointLaw.heckePointLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:41:03.438091+00:00
-- url     : https://prove2.me/submissions/72065060-d355-4365-8358-63c344b9ffd6

import Mathlib
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_92.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransportStatement
import Definitions.hex_98.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLaws
import Theorems.hex_cc.hex_82.Thm_GlobalTheory_HeckePointLaw_heckePointLaws_of_transport
import Theorems.hex_79.hex_3b.Thm_GlobalTheory_T_heckeIsogeny_thetaGenerator_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.HeckePointLaw
namespace GlobalTheory.HeckePointLaw
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection.HeckePointLaws :=
  heckePointLaws_of_transport GlobalTheory.T.heckeIsogeny_thetaGenerator_transport
end GlobalTheory.HeckePointLaw
