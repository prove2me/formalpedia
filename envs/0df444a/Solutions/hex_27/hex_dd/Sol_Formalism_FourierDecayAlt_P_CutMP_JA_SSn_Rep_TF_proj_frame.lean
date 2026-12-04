-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.proj_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:39:46.985416+00:00
-- url     : https://prove2.me/submissions/daa8a380-dbdb-47dd-8769-eb13eb803a2e

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_25.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_prWv_inW
import Theorems.hex_42.hex_58.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_herm_prWv
import Theorems.hex_20.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_eq_sum_herm_smul_frame_of_inW
import Theorems.hex_4b.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_frame_inW
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
    {F : Fin k → Fin (2 * r + k + 1) → ℂ} (hF : Q.IsFrameOf k r [z] F) (y : Fin (2 * r + k + 1) → ℂ) :
    ∑ p, herm (Hpk k r) y (F p) • F p = SSn.prWv k r z y := by
  conv_rhs => rw [eq_sum_herm_smul_frame_of_inW hz hT hF (prWv_inW hz hT y)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← herm_prWv (frame_inW hF p)]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
