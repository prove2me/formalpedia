-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_cup_alexanderWhitney_leibniz_of_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:02:43.889002+00:00
-- url     : https://prove2.me/submissions/592eab2b-c1ad-4bef-88c6-e2044b377d25

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_53.hex_53.Def_Development_EtaleCohomology_TateTwists_EtaleCupAlexanderWhitneyLeibnizEvalDegreeZero
import Definitions.hex_7c.hex_50.Def_Development_EtaleCohomology_TateTwists_EtaleCupAlexanderWhitneyLeibnizOfSucc
import Theorems.hex_82.hex_39.Thm_LateralTheory_EtaleFoundations_awleib_ext_pf
import Theorems.hex_8e.hex_a9.Thm_LateralTheory_EtaleFoundations_etale_cup_alexanderWhitney_leibniz_of_ext_and_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hs : EtaleAlexanderWhitneyLeibnizPositiveSimplexDegree) : EtaleAlexanderWhitneyCupLeibnizRule :=
  etale_cup_alexanderWhitney_leibniz_of_ext_and_succ awleib_ext_pf hs
end LateralTheory.EtaleFoundations
