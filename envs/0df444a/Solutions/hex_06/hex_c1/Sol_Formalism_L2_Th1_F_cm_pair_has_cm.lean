-- Prove2me | solution 1 for Formalism.L2.Th1.F.cm_pair_has_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T21:35:07.68325+00:00
-- url     : https://prove2.me/submissions/5529aef1-e519-48f0-baec-bea23d320792

import Definitions.hex_e4.hex_77.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinS2LimitFormula
import Definitions.hex_05.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstIsogeny
import Definitions.hex_b5.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HasCMByIsogenyOf
import Theorems.hex_15.hex_e2.Thm_Formalism_L2_Th1_F_cmPairHasCMBy_of
import Theorems.hex_49.hex_0d.Thm_Formalism_L2_Th1_F_cmStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism.L2.Th1.CM (omegaK HasCMBy)
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
namespace Formalism.L2.Th1.F
theorem _root_.solution : CmPairHasCMBy := cmPairHasCMBy_of cmStable
end Formalism.L2.Th1.F
