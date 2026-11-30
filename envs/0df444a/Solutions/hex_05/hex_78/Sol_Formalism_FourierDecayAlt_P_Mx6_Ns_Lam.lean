-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx6.Ns_Lam
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T06:27:44.880934+00:00
-- url     : https://prove2.me/submissions/41fa0e99-071a-4ebf-bf57-12bdc7399ccd

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Theorems.hex_0a.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_sc
import Theorems.hex_2e.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_nabs
import Theorems.hex_6b.hex_98.Thm_Formalism_FourierDecayAlt_P_Mx6_cz_sc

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
theorem _root_.solution (hS : NabSS) (u : ℂ) : nabsA P * abelian₂ P u = abelian₂ P u * nabsA P - cz P * abelian₂ P u := by
  unfold abelian₂; rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold lam
  rw [← mul_assoc, ← kap_nabs, mul_assoc, (hS P j hj).2, mul_sub, cz_sc, ← mul_assoc (sc P _), ← kap_sc, ← cz_sc]
  simp only [mul_assoc, cz]
end Formalism.FourierDecayAlt.P.Mx6
