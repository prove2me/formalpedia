-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.FFS.adjoint_integral_identity_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:53:47.507831+00:00
-- url     : https://prove2.me/submissions/e36f8d4b-d136-4798-9fae-b45eb3ddc295

import Definitions.hex_f9.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableRhoUni
import Definitions.hex_24.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableFormAdj
import Definitions.hex_18.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjIntAsm
import Definitions.hex_fd.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjInt
import Theorems.hex_fc.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_adjInt_of_parts
import Theorems.hex_51.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_hermitian_curvature_adjoint_integral
import Theorems.hex_4a.hex_2e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_unitary_rho_holds
import Theorems.hex_82.hex_79.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_form_adjoint_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.FFS
theorem solution : AdjInt := by
  exact Formalism.FourierDecayAlt.P.CutMP.JA.FFS.adjInt_of_parts (Formalism.FourierDecayAlt.P.CutMP.JA.FFS.hermitian_curvature_adjoint_integral) (Formalism.FourierDecayAlt.P.CutMP.JA.FFS.unitary_rho_holds) (Formalism.FourierDecayAlt.P.CutMP.JA.FFS.form_adjoint_holds)
