-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx5.leading_term_lower_left
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T07:53:16.901833+00:00
-- url     : https://prove2.me/submissions/1ad1f181-6675-494a-9066-7b66fd6828cb

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_28.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingConstantEqNablaStar
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_68.hex_af.Thm_Formalism_FourierDecayAlt_P_Mx5_leading_coeff_S21
import Theorems.hex_ed.hex_0b.Thm_Formalism_FourierDecayAlt_P_Mx5_leading_coeff_l0
import Theorems.hex_e0.hex_4d.Thm_Formalism_FourierDecayAlt_P_Mx5_gg_zb_ggi
import Theorems.hex_87.hex_9a.Thm_Formalism_FourierDecayAlt_P_Mx5_leading_coeff_t22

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
theorem _root_.solution (hk : 1 ≤ P.k) : Lead P.k (-zbA P) (t21 P) := by
  have h1 := ((leading_coeff_t22 P).mul (leading_coeff_l0 P)).congr (Nat.sub_add_cancel hk) rfl fun Y => rfl
  refine (h1.add (leading_coeff_S21 P P.k (by omega))).congr rfl ?_ fun Y => rfl
  rw [add_zero, mul_neg, gg_zb_ggi]
end Formalism.FourierDecayAlt.P.Mx5
