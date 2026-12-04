-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.BXiAsm.any_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:43:38.348503+00:00
-- url     : https://prove2.me/submissions/71248753-d1a4-4dd3-963d-56267642dfaa

import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Theorems.hex_63.hex_05.Thm_Formalism_FourierDecayAlt_P_BXiAsm_norm_of
import Theorems.hex_02.hex_9c.Thm_Formalism_FourierDecayAlt_Final_integral_norm_bound_variant_b
import Theorems.hex_9a.hex_7e.Thm_Formalism_FourierDecayAlt_Final_lemma_b_from_norm_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BXiAsm
open Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace Formalism.FourierDecayAlt.P.BXiAsm
theorem _root_.solution (hX : XiExists) : LemmaBAny :=
  Formalism.FourierDecayAlt.Final.lemma_b_from_norm_bound (norm_of hX) Formalism.FourierDecayAlt.Final.integral_norm_bound_variant_b
end Formalism.FourierDecayAlt.P.BXiAsm
