-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.JSW.mfs_dZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:03.754477+00:00
-- url     : https://prove2.me/submissions/b46ef3ef-5687-41f3-aa37-4d12632eee23

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF
import Theorems.hex_cb.hex_44.Thm_Formalism_FourierDecayAlt_P_CutSE_JSW_dZ_exponential_character
import Theorems.hex_53.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutSE_JSW_fsv_diff
import Theorems.hex_73.hex_8e.Thm_Formalism_FourierDecayAlt_P_CutSE_JSW_dZ_mul_leibniz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.JSW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE.JSW
theorem _root_.solution {m : ℂ → ℂ} {t : ℂ} (s : ℂ) (hm : DifferentiableAt ℝ m t) :
    NF.dZ (fun w => m w * fsv s w) t = (NF.dZ m t + s * m t) * fsv s t := by
  rw [dZ_mul_leibniz hm (fsv_diff s t), dZ_exponential_character]; ring
end Formalism.FourierDecayAlt.P.CutSE.JSW
