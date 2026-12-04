-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.An.coordE_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:39:54.080153+00:00
-- url     : https://prove2.me/submissions/4c1c4054-6fb0-4f0b-8de3-bf48b11d8e9c

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_97.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx1.An
theorem _root_.solution (w : M.Var r) (x : E r) : DifferentiableAt ℝ (coordE w) x := by
  rw [coordE_eq]; exact (cL w).differentiableAt
end Formalism.FourierDecayAlt.P.MAx1.An
