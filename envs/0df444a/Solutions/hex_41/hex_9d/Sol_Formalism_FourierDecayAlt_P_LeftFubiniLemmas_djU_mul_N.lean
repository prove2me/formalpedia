-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.djU_mul_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:06:18.093667+00:00
-- url     : https://prove2.me/submissions/94e8512f-da32-4c78-94d2-a9a6702a64c8

import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
import Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Theorems.hex_6f.hex_48.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_zh_mul_N
import Theorems.hex_c0.hex_87.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_det_N_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p m : ℕ}
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution (g nn : B.Mat k (p + m)) (hn : nn ∈ Nset k (p + m)) : U.DjU k p m (g * nn) = U.DjU k p m g := by
  unfold U.DjU
  rw [zh_mul_N g nn hn, Matrix.det_mul, det_N_block nn hn, mul_one]
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
