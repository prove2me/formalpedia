-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.tht_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:29:16.322694+00:00
-- url     : https://prove2.me/submissions/ba1e1d93-16c7-409b-9a7d-51518b150aea

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_25.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_prWv_inW
import Theorems.hex_4b.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_frame_inW
import Theorems.hex_27.hex_dd.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_proj_frame
import Theorems.hex_0e.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_ebM_sum_left
import Theorems.hex_a2.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_GW_ebM
import Theorems.hex_3e.hex_ee.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_ecOp_sum
import Theorems.hex_63.hex_bc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_sandw_sum_left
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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {z z' : Fin (2 * r + k + 1) → ℂ}
  {π : B.Mat k r → (Wp →L[ℂ] Wp)} {π' : B.Mat k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) (hR : Qr.IsRepW k r z π)
    {F F' : Fin k → Fin (2 * r + k + 1) → ℂ} (hF : Q.IsFrameOf k r [z] F) (a a' : Fin (2 * r + k + 1) → ℂ)
    (ι : B.Mat k r) :
    tht k r z z' π π' F F' a a' ι = ∑ q, sandw (P.QrD.ecOp π (ebM k r (SSn.prWv k r z (ι *ᵥ F' q)) (SSn.prWv k r z a)))
      (P.QrD.ecOp π' (ebM k r (SSn.prWv k r z' a') (F' q))) := by
  unfold tht
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← sandw_sum_left, ← ecOp_sum hR _ _ _ (fun p => GW_ebM (frame_inW hF p) (prWv_inW hz hT a)),
    ← ebM_sum_left, proj_frame hz hT hF]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
