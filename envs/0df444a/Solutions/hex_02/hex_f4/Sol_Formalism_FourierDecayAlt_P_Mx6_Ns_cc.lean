-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx6.Ns_cc
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:57:55.206976+00:00
-- url     : https://prove2.me/submissions/9b625763-5a19-4c59-abe3-3a9351fbce48

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Theorems.hex_b6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_abs_Nsc
import Theorems.hex_ec.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_zeta_mem_function_algebra
import Theorems.hex_e3.hex_52.Thm_Formalism_FourierDecayAlt_P_Mx6_mem_zb
import Theorems.hex_64.hex_88.Thm_Formalism_FourierDecayAlt_P_Mx6_fcomm
import Theorems.hex_98.hex_2a.Thm_Formalism_FourierDecayAlt_P_Mx6_gG
import Theorems.hex_36.hex_de.Thm_Formalism_FourierDecayAlt_P_Mx6_g_def
import Theorems.hex_5b.hex_7a.Thm_Formalism_FourierDecayAlt_P_Mx6_Ns_zb
import Theorems.hex_27.hex_a8.Thm_Formalism_FourierDecayAlt_P_Mx6_nabla_star_gamma_inv_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx6
open Matrix Finset Polynomial Formalism.FourierDecayAlt.M
noncomputable section
variable (P : Par)
namespace Formalism.FourierDecayAlt.P.Mx6
theorem _root_.solution : nabsA P * cc P = cc P * nabsA P + (P.TT : ℂ) • (ggiA P * ggiA P) :=
  abs_Nsc _ _ _ _ _ _ (g_def P) (gG P) (Ns_zb P) (nabla_star_gamma_inv_comm P) (fcomm P (mem_zb P) (zeta_mem_function_algebra P))
end Formalism.FourierDecayAlt.P.Mx6
