-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.JA.FFS.adjoint_integral_identity_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:08:59.516486+00:00
-- url     : https://prove2.me/submissions/55343370-355d-4a66-b1bb-fb6677ab3659

import Definitions.hex_f9.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableRhoUni
import Definitions.hex_24.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableFormAdj
import Definitions.hex_18.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjIntAsm
import Definitions.hex_fd.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjInt
import Theorems.hex_fc.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_adjInt_of_parts
import Theorems.hex_82.hex_79.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_form_adjoint_holds
import Theorems.hex_51.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_hermitian_curvature_adjoint_integral
import Theorems.hex_4a.hex_2e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_unitary_rho_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.FFS
namespace Formalism.FourierDecayAlt.P.CutMP.JA.FFS
theorem _root_.solution : AdjInt := adjInt_of_parts hermitian_curvature_adjoint_integral unitary_rho_holds form_adjoint_holds
end Formalism.FourierDecayAlt.P.CutMP.JA.FFS
