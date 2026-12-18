-- Prove2me | solution 1 for GlobalTheory.ThK.ExponentNeZero.blocks_initial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:24:43.17986+00:00
-- url     : https://prove2.me/submissions/ecf29cf9-dec0-42ad-961c-7b71cbf2a474

import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_d0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRationalFrameExpansionStatement
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSubquotientPrincipalSeriesStatement
import Definitions.hex_e5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesIrreducibleStatement
import Definitions.hex_9c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameDualSoType
import Theorems.hex_77.hex_a4.Thm_GlobalTheory_ThK_ExponentNeZero_exists_block
import Theorems.hex_9c.hex_f7.Thm_GlobalTheory_ThK_ExponentNeZero_ne_zero_of_isExponent
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_17.hex_1a.Thm_GlobalTheory_PairOrbit_exists_block
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ed.hex_46.Thm_GlobalTheory_T_generic_subquotient_principal_series
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_T_theta_integral_rational_frame_expansion
import Theorems.hex_35.hex_e0.Thm_GlobalTheory_T_unramified_principal_series_irreducible
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_ToricDistribution_Corr_unr
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open IsDedekindDomain
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ExponentNeZero
namespace GlobalTheory.ThK.ExponentNeZero
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ (c : E) (hc : c ≠ 0), σ c = -c → ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁,
      ∀ (r : ℕ) (Xf Yf : Matrix (Fin (a + a')) (Fin r) E), IsWittFrame σ (c • G.W.J.map σ) Xf Yf →
        ∀ K, IsMaxCpt σ (c • G.W.J.map σ) K →
          IsAut σ (c • G.W.J.map σ) K (fun x => G.M'.I om' Φ ((toGAd hσ G.W.J hc).symm x)) →
          ∀ S s, GlobalTheory.StdPar.IsCuspExp σ (c • G.W.J.map σ) Xf Yf S K (fun x => G.M'.I om' Φ ((toGAd hσ G.W.J hc).symm x)) s →
            ∀ k ∈ S, ∀ i ≤ k, i ∈ S := by
  intro F E _ _ _ _ _ σ hσ B a a' G X om om' hKP hT c hc hcs Φ hΦ r Xf Yf hW K hK hA S s hS
  haveI : IsTotallyComplex E := hT.base.cm.2.1
  by_contra hno
  obtain ⟨k, hk, i, hik, hgap⟩ := exists_block hno
  obtain ⟨φc, hφc, hexp⟩ := hS
  obtain ⟨w, x, x', τ, χ₁, χ₂, s₁, s₂, h2, hu₁, hu₂, hn₁, hn₂, hs, V, _, _, Q, hQ, f, hf⟩ :=
    GlobalTheory.T.theta_integral_rational_frame_expansion F E σ hσ B a a' G X om om' hKP hT c hc hcs Φ hΦ r Xf Yf hW K hK hA S φc hφc
      (ne_zero_of_isExponent hexp) k hk i hik hgap
  have unr : ∀ {χ : (w.adicCompletion E)ˣ →* ℂˣ} (t : ℝ), GlobalTheory.SplitWeil.IsUnram χ →
      GlobalTheory.SmGL.IsSmoothChar (χ * GlobalTheory.SmGL.absPow (w.adicCompletion E) (t : ℂ)) := fun t h =>
    GlobalTheory.SmGL.isSmoothChar_of_isUnram fun u hu => by
      rw [MonoidHom.mul_apply, h u hu, GlobalTheory.SmGL.isUnram_absPow _ _ u hu, mul_one]
  obtain ⟨hx, hx'⟩ := GlobalTheory.T.generic_subquotient_principal_series E x x' τ w _ _ hKP.genericityGL (unr s₁ hu₁) (unr s₂ hu₂) V Q hQ f hf
  obtain rfl : x = 1 := by omega
  obtain rfl : x' = 1 := by omega
  exact GlobalTheory.T.unramified_principal_series_irreducible E τ w χ₁ χ₂ s₁ s₂ hKP.jacquetShalika.2 hu₁ hu₂ hn₁ hn₂ (hs rfl rfl) V Q hQ f hf
end GlobalTheory.ThK.ExponentNeZero
