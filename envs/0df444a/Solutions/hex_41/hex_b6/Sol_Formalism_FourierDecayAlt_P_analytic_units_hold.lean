-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.analytic_units_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:53:36.046153+00:00
-- url     : https://prove2.me/submissions/36a06cd5-a1a6-40b0-acb7-2569cbd9c833

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_bc.hex_ec.Thm_Formalism_FourierDecayAlt_P_MAx1_An_isUnit_of_ne
import Theorems.hex_ad.hex_54.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_ne
import Theorems.hex_c5.hex_35.Thm_Formalism_FourierDecayAlt_P_MAx1_An_gg_ne
import Theorems.hex_24.hex_dd.Thm_Formalism_FourierDecayAlt_P_Mx2_gg_ne
import Theorems.hex_8b.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx4_gg_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt MAx1.An
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.AnUnits := by
  intro r TT hTT
  exact ⟨fun v => isUnit_of_ne _ fun q => coordE_ne q.2 hTT v, isUnit_of_ne (ggQ r TT) fun q => gg_ne q⟩
end Formalism.FourierDecayAlt.P
