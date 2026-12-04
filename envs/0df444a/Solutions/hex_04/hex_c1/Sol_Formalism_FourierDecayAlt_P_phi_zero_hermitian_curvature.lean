-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.phi_zero_hermitian_curvature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:48:57.417584+00:00
-- url     : https://prove2.me/submissions/d65a66e7-5c73-488e-a60a-a2d53498a8f9

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
import Definitions.hex_f3.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FibreIntegralCells
import Definitions.hex_c4.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Theorems.hex_57.hex_44.Thm_Formalism_FourierDecayAlt_P_fibre_integral_cells
import Theorems.hex_ca.hex_44.Thm_Formalism_FourierDecayAlt_P_fibre_integral_smooth
import Theorems.hex_88.hex_2c.Thm_Formalism_FourierDecayAlt_P_pbi_sectionExists_proof
import Theorems.hex_33.hex_e6.Thm_Formalism_FourierDecayAlt_P_phi_zero_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.KB.PhiZero :=
  phi_zero_of_parts pbi_sectionExists_proof fibre_integral_smooth fibre_integral_cells
end Formalism.FourierDecayAlt.P
