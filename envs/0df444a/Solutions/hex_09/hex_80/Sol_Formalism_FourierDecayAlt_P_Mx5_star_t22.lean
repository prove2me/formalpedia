-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx5.star_t22
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T06:31:58.947997+00:00
-- url     : https://prove2.me/submissions/3028b8c0-610a-4785-9387-ed03b731a41d

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_28.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingConstantEqNablaStar
import Theorems.hex_80.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx5_star_gg
import Theorems.hex_80.hex_57.Thm_Formalism_FourierDecayAlt_P_Mx5_star_xA
import Theorems.hex_7f.hex_de.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_gg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx5
variable (P : Par)
namespace Formalism.FourierDecayAlt.P.Mx5
theorem _root_.solution (Y : ℂ) : star (t22 P Y) = t22 P (star Y) := by
  unfold t22
  rw [star_mul, star_gg, star_xA]
  exact kap_gg P _
end Formalism.FourierDecayAlt.P.Mx5
