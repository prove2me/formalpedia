-- Prove2me | solution 1 for GlobalTheory.OrbitDecomp.exists_orbit_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:29:50.863154+00:00
-- url     : https://prove2.me/submissions/a0681e89-a424-4714-89b1-1d0e5f123f4e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_53.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteDecompositionStable
import Theorems.hex_96.hex_0f.Thm_GlobalTheory_OrbitDecomp_exists_decomp_continuous
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_39.hex_12.Thm_GlobalTheory_StabHaar_stabEx
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbitDecomp
open GlobalTheory.HeisSchA GlobalTheory.DiffDecay GlobalTheory.XTermDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.OrbitDecomp
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ K : Subgroup (UA σ G.V.J), IsStab B K →
    ∀ Ψ ∈ schA F (Fin a × Fin (a + a')),
      ∃ (n : ℕ) (g : Fin n → (Fin a × Fin (a + a') → FiniteAdeleRing (𝓞 F) F) → ℂ) (S : Set (SInf F (Fin a × Fin (a + a'))))
        (f : K → Fin n → SInf F (Fin a × Fin (a + a'))), (∀ i, g i ∈ SB (Fin a × Fin (a + a') → FiniteAdeleRing (𝓞 F) F)) ∧
        IsCompact S ∧ (∀ k i, f k i ∈ S) ∧ ∀ k : K, om (k.1, 1) Ψ = ∑ i, pureA F (f k i) (g i) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' hT K hK Ψ hΨ
  obtain ⟨K', -, -, hK', hKc, -⟩ := GlobalTheory.StabHaar.stabEx hKP.base F E σ B a G.V _ _ hT.base hT.geo.hV
  have hKK : K' = K := Subgroup.ext fun g => (hK' g).trans (hK g).symm
  subst hKK
  haveI : CompactSpace K' := isCompact_iff_compactSpace.1 hKc
  have hw : IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F G.V.J) (incM F G.W.J) G.M.co X.β (X.β / X.α) om := hT.weil
  obtain ⟨m, g, f, hg, hdec, hf⟩ := exists_decomp_continuous (fun k : K' => om (k.1, 1) Ψ)
    (fun k => hw.isUSplitting.pres (k.1, 1) Ψ hΨ) fun l hl =>
      (hw.2.2 l hl Ψ hΨ).comp (continuous_subtype_val.prodMk continuous_const)
  exact ⟨m, g, ⋃ j, Set.range (f j), fun k j => f j k, hg, isCompact_iUnion fun j => isCompact_range (hf j),
    fun k j => Set.mem_iUnion.2 ⟨j, k, rfl⟩, hdec⟩
end GlobalTheory.OrbitDecomp
