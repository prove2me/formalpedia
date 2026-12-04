-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.operator_capelli_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:50:53.271095+00:00
-- url     : https://prove2.me/submissions/99803543-5596-4e5a-af74-90558fe6d182

import Definitions.hex_c4.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpCapLOfOf
import Definitions.hex_52.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordFamilySymbolHolds
import Theorems.hex_9e.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_word_family_apply_holds
import Theorems.hex_0c.hex_23.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_word_family_symbol_holds
import Theorems.hex_74.hex_4e.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_trace_real_lie_holds
import Theorems.hex_18.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_smooth_on_levels_holds
import Theorems.hex_f1.hex_54.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_opCVOf_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
theorem _root_.solution : OpCVOf := opCVOf_of word_family_apply_holds word_family_symbol_holds trace_real_lie_holds smooth_on_levels_holds
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
