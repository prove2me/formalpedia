-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_chainStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:53:40.001141+00:00
-- url     : https://prove2.me/submissions/97351032-68f3-4282-bdce-03cb1dbec102

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_aa.hex_b6.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_rep_ev
import Theorems.hex_70.hex_4c.Thm_Formalism_FourierDecayAlt_P_Qx6_restriction_to_vector_space_eq
import Theorems.hex_c9.hex_cf.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_repQ
import Theorems.hex_0b.hex_9e.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_repTL
import Theorems.hex_b2.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_repTLs
import Theorems.hex_d5.hex_b1.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_rep_oMul
import Theorems.hex_cb.hex_54.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_keys
import Theorems.hex_d3.hex_20.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_fin
import Theorems.hex_71.hex_6c.Thm_Formalism_FourierDecayAlt_P_Qx6_tL_zero_zero_w1_mul_eq_capelliDet
import Theorems.hex_eb.hex_45.Thm_Formalism_FourierDecayAlt_P_Qx6_tL_zero_one_w1_mul_eq_neg_borderedMinor
import Theorems.hex_04.hex_a4.Thm_Formalism_FourierDecayAlt_P_Qx6_tL_one_zero_w1_mul_eq_neg_bE1
import Theorems.hex_b9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Qx6_tL_one_one_w1_mul_eq_mB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (R : Rules) (hE : BorderE) (hS : BorderS) (hB : BorderFull) : ChainStep := by
  intro Wp Wq _ _ _ _ k r z z' π π' l D Y a b hz hz' hD J hJ c hc g hg hgD
  obtain ⟨hs, hl, hr, -⟩ := hJ
  have hgD' : g ∈ Dc1 l D c := hgD
  have rR := stp_rep_oMul (stp_repTLs (E := Wq →L[ℂ] Wp) (l := l) hD.1 Y)
    (stp_rep_oMul (stp_repQ (z := z) (z' := z') hD.1 Y) (stp_repTL hD.1 Y)) a b
  rw [stp_rep_ev (ho1 l hD.1) rR (restriction_to_next_level_smooth R.w hs) hc hg hgD', restriction_to_vector_space_eq R.w hD.1 hs]
  obtain ⟨k00, k01, k10, k11⟩ := stp_keys (E := Wq →L[ℂ] Wp) (l := l) hD.1 z z' Y
  fin_cases a <;> fin_cases b
  · exact stp_fin hD.1 k00 _ hc hg hgD' (tL_zero_zero_w1_mul_eq_capelliDet R hz hz' hD hs hl hr Y hc hg hgD' hB)
  · exact stp_fin hD.1 k01 _ hc hg hgD' (tL_zero_one_w1_mul_eq_neg_borderedMinor R hz hz' hD hs hl hr Y hc hg hgD' hS)
  · exact stp_fin hD.1 k10 _ hc hg hgD' (tL_one_zero_w1_mul_eq_neg_bE1 R hz hz' hD hs hl hr Y hc hg hgD' hE)
  · exact stp_fin hD.1 k11 _ hc hg hgD' (tL_one_one_w1_mul_eq_mB R hD hs hl Y hc hg hgD')
end Formalism.FourierDecayAlt.P.Qx6
