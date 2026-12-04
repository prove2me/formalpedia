-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.theta_facts_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:27:51.093033+00:00
-- url     : https://prove2.me/submissions/7bbeaa4d-7734-440b-8e72-7625aa80f424

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_be.hex_c7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_tht_eqv
import Theorems.hex_d3.hex_6d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_thtA_eqv
import Theorems.hex_ed.hex_54.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_tht_phase
import Theorems.hex_89.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_tht_smooth
import Theorems.hex_66.hex_93.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_thtA_smooth
import Theorems.hex_52.hex_3c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_tht_adj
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
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
theorem _root_.solution : ThtFacts := by
  intro Wp Wq _ _ _ _ _ _ P Bs hPl Bw Bw' hBw hBw'
  obtain ⟨hOK, hz, hz', hTe, hTe', hty, hty'⟩ := hPl
  have hT : 0 < Tz P.k P.r Bs.z := hTe ▸ hOK.T_pos
  have hT' : 0 < Tz P.k P.r Bs.z' := hTe' ▸ hOK.T'_pos
  have hR : Qr.IsRepW P.k P.r Bs.z Bs.π := ⟨hty.2.1, hty.2.2.1⟩
  have hR' : Qr.IsRepW P.k P.r Bs.z' Bs.π' := ⟨hty'.2.1, hty'.2.2.1⟩
  refine ⟨tht_smooth hz hT hR hz' hT' hR' hBw hBw', thtA_smooth hz hT hR hz' hT' hR' hBw hBw',
    fun a a' ι A B' => tht_adj hz hT hR hty.2.2.2.1 hz' hT' hR' hty'.2.2.2.1 hBw hBw' a a' ι A B',
    fun h hh h' hh' a a' ι X => ⟨tht_eqv hz hT hR hz' hT' hR' hBw hBw' hh hh' a a' ι X,
      thtA_eqv hz hT hR hz' hT' hR' hBw hBw' hh hh' a a' ι X⟩,
    fun c a a' ι => tht_phase hz hT hR hz' hT' hR' hBw hBw' c a a' ι⟩
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
