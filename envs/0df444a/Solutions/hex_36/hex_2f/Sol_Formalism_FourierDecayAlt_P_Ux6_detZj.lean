-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Ux6.detZj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T15:34:37.247895+00:00
-- url     : https://prove2.me/submissions/4a1fdf51-4c7b-4ae9-a5d1-bd670a647e7e

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Theorems.hex_78.hex_fc.Thm_Formalism_FourierDecayAlt_P_Ux6_block2_det_lower_triangular
import Theorems.hex_44.hex_67.Thm_Formalism_FourierDecayAlt_P_Ux6_block2_det_upper_triangular
import Theorems.hex_3f.hex_1c.Thm_Formalism_FourierDecayAlt_P_Ux6_det_upper
import Theorems.hex_21.hex_c8.Thm_Formalism_FourierDecayAlt_P_Ux6_det_lowW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Ux6
namespace Formalism.FourierDecayAlt.P.Ux6
theorem _root_.solution : DetZj := by
  intro p s σ d η Z
  unfold ZjH Zj headH hMat G.detM
  rw [Matrix.det_mul, Matrix.det_mul, block2_det_lower_triangular, block2_det_lower_triangular, block2_det_upper_triangular]
  simp only [Matrix.det_mul, det_upper, det_lowW, Matrix.det_one]
  ring
end Formalism.FourierDecayAlt.P.Ux6
