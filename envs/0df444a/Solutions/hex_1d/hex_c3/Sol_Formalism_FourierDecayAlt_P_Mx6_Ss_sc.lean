-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx6.Ss_sc
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T06:24:22.743713+00:00
-- url     : https://prove2.me/submissions/63f6b5f7-7043-41b8-9df6-161e83c38f37

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Theorems.hex_e3.hex_7b.Thm_Formalism_FourierDecayAlt_P_Mx6_S_sc
import Theorems.hex_45.hex_97.Thm_Formalism_FourierDecayAlt_P_Mx1_star_sc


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
theorem _root_.solution (l : ℕ) (w : Pr P.r) : star (SS P l) * sc P w = sc P w * star (SS P l) := by
  have h2 := congrArg star (S_sc P l (star w))
  rw [star_mul, star_mul, Mx1.star_sc, star_star] at h2
  exact h2.symm
end Formalism.FourierDecayAlt.P.Mx6
