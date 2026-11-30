-- Prove2me | solution 1 for Formalism.L2.Th1.E.analytic_translate_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:08:31.406306+00:00
-- url     : https://prove2.me/submissions/6b26014c-1a42-4cf1-9ed0-7dd51e299108

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_69.hex_d0.Thm_Formalism_L2_Th1_E_AnalyticTransW_of
import Theorems.hex_da.hex_ba.Thm_Formalism_L2_Th1_E_analytic_point_eq_zero_iff
import Theorems.hex_3a.hex_53.Thm_Formalism_L2_Th1_E_analytic_point_map_add
import Theorems.hex_f8.hex_f9.Thm_Formalism_L2_Th1_E_analytic_translate_system_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open TransW
namespace Formalism.L2.Th1.E
theorem _root_.solution : AnalyticTransW := AnalyticTransW_of analytic_translate_system_model analytic_point_map_add analytic_point_eq_zero_iff
end Formalism.L2.Th1.E
