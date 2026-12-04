-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nfPolFormAllS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:29:11.962519+00:00
-- url     : https://prove2.me/submissions/2228d205-fd6b-4336-9073-263ef1016614

import Definitions.hex_c4.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHypS
import Definitions.hex_1b.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolAll
import Definitions.hex_09.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPairPtw
import Definitions.hex_98.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdBetaLim
import Definitions.hex_b6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormDone
import Definitions.hex_f4.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFFormIdS
import Theorems.hex_39.hex_4e.Thm_Formalism_FourierDecayAlt_P_CutBP_nfHypS_mono
import Theorems.hex_59.hex_96.Thm_Formalism_FourierDecayAlt_P_CutBP_isCut0_midCut
import Theorems.hex_f6.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutBP_nfHyp_mono
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_31.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (s1 : NFPolQuadAllS) (s2 : NFPairMidAll) (s3 : NFTopMidAll) : NFPolFormAllS := by
  intro hA Cb
  obtain ⟨C1, H1⟩ := s1 hA Cb
  obtain ⟨C2, H2⟩ := s2 Cb
  obtain ⟨C3, H3⟩ := s3 Cb
  refine ⟨max C1 (max C2 C3), ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p f A₀ p₀ χ Y N hH χ' hχ' w hw hN ε hε
  have m1 : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
  have m2 : C2 ≤ max C1 (max C2 C3) := le_max_of_le_right (le_max_left _ _)
  have m3 : C3 ≤ max C1 (max C2 C3) := le_max_of_le_right (le_max_right _ _)
  have hχ : C6.IsCut0 χ := hH.1.1
  have hm := isCut0_midCut hχ' hχ
  set F' := TBBx4.fpm p f (fun _ => ContinuousLinearMap.id ℂ Wq) p₀ with hF'
  obtain ⟨iu, qu⟩ := H1 Wp Wq P p f A₀ p₀ χ' Y N (nfHypS_mono hH m1 hχ') w hw hN ε hε
  obtain ⟨iv, qv⟩ := H1 Wp Wq P p f A₀ p₀ χ Y N (nfHypS_mono hH m1 hχ) w hw hN ε hε
  obtain ⟨im, qm⟩ := H1 Wp Wq P p f A₀ p₀ (midCut χ' χ) Y N (nfHypS_mono hH m1 hm) w hw hN ε hε
  have hpair := H2 Wp Wq P p f A₀ p₀ χ Y N (nfHyp_mono hH.1 m2 hχ) χ' hχ' w hw hN ε hε
  have htop := H3 Wp Wq P p f A₀ p₀ χ Y N (nfHyp_mono hH.1 m3 hχ) χ' hχ' w hw hN ε hε
  have e : topPD p (D.cutF p.T.base χ' F' ε) (D.cutF p.T.base χ F' ε) w = fun c =>
      2 * topD p (D.cutF p.T.base (midCut χ' χ) F' ε) w c - topD p (D.cutF p.T.base χ' F' ε) w c / 2 -
        topD p (D.cutF p.T.base χ F' ε) w c / 2 := by
    funext c
    have := htop c
    linarith
  have hi1 : Integrable (fun c => 2 * topD p (D.cutF p.T.base (midCut χ' χ) F' ε) w c) := im.const_mul 2
  have hi2 : Integrable (fun c => topD p (D.cutF p.T.base χ' F' ε) w c / 2) := iu.div_const 2
  have hi3 : Integrable (fun c => topD p (D.cutF p.T.base χ F' ε) w c / 2) := iv.div_const 2
  refine ⟨?_, ?_⟩
  · rw [e]
    exact (hi1.sub hi2).sub hi3
  · have hi12 : Integrable (fun c => 2 * topD p (D.cutF p.T.base (midCut χ' χ) F' ε) w c -
        topD p (D.cutF p.T.base χ' F' ε) w c / 2) := hi1.sub hi2
    rw [e, integral_sub hi12 hi3, integral_sub hi1 hi2, integral_const_mul, integral_div, integral_div,
      ← qu, ← qv, ← qm, hpair]
    ring
end Formalism.FourierDecayAlt.P.CutBP
