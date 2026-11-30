-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.shift_connection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:18.921064+00:00
-- url     : https://prove2.me/submissions/92f66b27-848f-4e7f-b485-eeebaccae27f

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_81.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsPFSum
import Definitions.hex_4e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConnectionRaisingConstantEq
import Theorems.hex_15.hex_aa.Thm_Formalism_FourierDecayAlt_P_NFx2_sc_main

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
theorem _root_.solution : Formalism.FourierDecayAlt.NF.SConn := NFx2.sc_main
end Formalism.FourierDecayAlt.P
