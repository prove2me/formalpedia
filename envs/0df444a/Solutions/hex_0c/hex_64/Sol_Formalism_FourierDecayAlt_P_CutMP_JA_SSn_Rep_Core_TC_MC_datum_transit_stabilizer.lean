-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.datum_transit_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:17:13.135553+00:00
-- url     : https://prove2.me/submissions/be275742-8c8d-495e-8971-907d29894d27

import Definitions.hex_c6.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDatumTransitCut
import Definitions.hex_7c.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSIo
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_29.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSStab
import Theorems.hex_b6.hex_bb.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_DT_core
import Theorems.hex_1f.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_DT_first_vector_normal_form
import Theorems.hex_ac.hex_43.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_DT_nu0__form_2f4d253413a6
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_b1.hex_3a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_DT_ioMulVec
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_4d.hex_c6.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_mul
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_89.hex_ba.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_muZ_uwb
import Theorems.hex_c7.hex_73.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_uwb_glev
import Theorems.hex_2f.hex_0e.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_uw_mul
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_7e.hex_54.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_uw_mul
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_82.hex_f3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_mul
import Theorems.hex_67.hex_81.Thm_P2M_PI_MirrorSection__uw_inv_20d23c57ffe1
import Theorems.hex_7b.hex_73.Thm_P2M_PI_MirrorSection__uw_mul_58b4297bf430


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC
theorem _root_.solution : DTStab := by
  intro k r z z' μsec hk hz hz' hT hT' hsec ζ₁ ζ₂ h₁ h₂ h hh h' hh' e1 e2 e3 p hp
  obtain ⟨ha, hb, hab⟩ := hp
  refine ⟨LieBracketMultiplication.uw_mul (LieBracketMultiplication.uw_mul (LieBracketMultiplication.uw_inv hh) ha) hh, LieBracketMultiplication.uw_mul (LieBracketMultiplication.uw_mul (LieBracketMultiplication.uw_inv hh') hb) hh', ?_⟩
  obtain ⟨s₁, c₁, hs₁, f1⟩ := DT.first_vector_normal_form hz hz' hT hT' hsec h₁
  obtain ⟨s₂, c₂, -, f2⟩ := DT.first_vector_normal_form hz hz' hT hT' hsec h₂
  obtain ⟨s₁', c₁', f1'⟩ := DT.nu0'_form (z' := z') hz hsec h₁
  obtain ⟨s₂', c₂', f2'⟩ := DT.nu0'_form (z' := z') hz hsec h₂
  have e3' : ∀ v, h *ᵥ (NF.muZ k r μsec ζ₁ *ᵥ DT.eP k r z' (SSn.nu0' k r z z' μsec ζ₁) (h'⁻¹ *ᵥ v)) =
      NF.muZ k r μsec ζ₂ *ᵥ DT.eP k r z' (SSn.nu0' k r z z' μsec ζ₂) v := by
    intro v
    have h3 : (h * SSn.io0 k r z z' μsec ζ₁ * h'⁻¹) *ᵥ v = SSn.io0 k r z z' μsec ζ₂ *ᵥ v := by rw [e3]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, DT.ioMulVec, DT.ioMulVec] at h3
    exact h3
  exact DT.core hz' (NFRadRedA.uwb_glev (NFRadRedA.muZ_uwb hsec h₁)) (NFRadRedA.uwb_glev (NFRadRedA.muZ_uwb hsec h₂))
    hh hh' ha hb hab e1 e2 e3' hs₁ f1 f2 f1' f2'
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC
