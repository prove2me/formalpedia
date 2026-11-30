-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.theorem_S_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T02:34:23.139684+00:00
-- url     : https://prove2.me/submissions/c7ea9854-16be-4b66-9273-a3ea62668884

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_81.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsPFSum
import Definitions.hex_4e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConnectionRaisingConstantEq
import Theorems.hex_ac.hex_9d.Thm_Formalism_FourierDecayAlt_P_NFx2_sb_main
import Theorems.hex_51.hex_18.Thm_Formalism_FourierDecayAlt_P_NFx2_sn_main
import Theorems.hex_15.hex_aa.Thm_Formalism_FourierDecayAlt_P_NFx2_sc_main
import Theorems.hex_a3.hex_b8.Thm_Formalism_FourierDecayAlt_P_NFx2_relIsCoreNorm
import Theorems.hex_e4.hex_13.Thm_Formalism_FourierDecayAlt_P_NFx2_thmSOfSteps
import Theorems.hex_3c.hex_1a.Thm_Formalism_FourierDecayAlt_P_Mx3_nrmFacts
import Theorems.hex_d2.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx3_realPoints
import Theorems.hex_48.hex_0b.Thm_Formalism_FourierDecayAlt_P_Mx3_rhoUp
import Theorems.hex_db.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx3_tyComplete
import Theorems.hex_99.hex_ea.Thm_Formalism_FourierDecayAlt_P_Mx3_tyInterlaces
import Theorems.hex_64.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx3_wExact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.NF.ThmSRing :=
  NFx2.thmSOfSteps Mx3.tyInterlaces Mx3.tyComplete Mx3.rhoUp Mx3.nrmFacts Mx3.realPoints Mx3.wExact
    NFx2.sb_main NFx2.sc_main NFx2.sn_main NFx2.relIsCoreNorm
end Formalism.FourierDecayAlt.P
