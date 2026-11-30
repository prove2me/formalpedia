-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx6.lowering_relation_diagonal_right
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T21:00:30.733801+00:00
-- url     : https://prove2.me/submissions/2245476c-54f1-4cca-b68c-19b333025476

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Theorems.hex_0a.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_sc
import Theorems.hex_e2.hex_29.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_nab
import Theorems.hex_c3.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx6_lA_eq
import Theorems.hex_1d.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx6_commutator_identity_two
import Theorems.hex_64.hex_f9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam2
import Theorems.hex_98.hex_6b.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_constant_eq_shift
import Theorems.hex_a1.hex_a0.Thm_Formalism_FourierDecayAlt_P_Mx6_Lam_sc
import Theorems.hex_7b.hex_76.Thm_Formalism_FourierDecayAlt_P_Mx6_N_G
import Theorems.hex_28.hex_32.Thm_Formalism_FourierDecayAlt_P_Mx6_G_cc
import Theorems.hex_fc.hex_0b.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_cc
import Theorems.hex_61.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx6_half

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
theorem _root_.solution (u v : ℂ) (hu : Good P u) (hv : Good P v) :
    (u - v) • (dA P u * lA P v - lA P v * dA P u) = dA P u * (lA P u - lA P v) := by
  have h := commutator_identity_two (nabA P) (cc P) (ggiA P) (kap P fun π => (xC P π (u + 1))⁻¹) (abelian₂ P u) (abelian₂ P v)
    (u + 1 / 2) (v + 1 / 2) (qC P u)
    (N_G P) (kap_nab P _).symm (G_cc P) (kap_sc P _ _) (kap_cc P _)
    (Lam_sc P _ _) (Lam_sc P _ _) (by rw [half]; exact L3.Lam2 P u v hu hv)
  rw [half] at h
  rw [dA, lA_eq, lA_eq, lowering_constant_eq_shift, lowering_constant_eq_shift]
  exact h
end Formalism.FourierDecayAlt.P.Mx6
