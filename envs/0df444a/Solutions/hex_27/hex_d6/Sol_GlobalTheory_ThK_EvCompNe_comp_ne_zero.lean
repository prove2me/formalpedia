-- Prove2me | solution 1 for GlobalTheory.ThK.EvCompNe.comp_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:38:18.860602+00:00
-- url     : https://prove2.me/submissions/24792847-3517-41fe-95f7-1fc1336c2891

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtension
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsRhoOfAtInf
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_2d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalZeroStatement
import Definitions.hex_d5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBIntermediateModelEvaluation
import Theorems.hex_fc.hex_d9.Thm_GlobalTheory_ThK_EvCompNe_range_stable
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_44.hex_b2.Thm_GlobalTheory_ArchUniq_Coord_isPairing_trP
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_3c.hex_c4.Thm_GlobalTheory_T_schrodinger_invariant_functional_zero
import Theorems.hex_41.hex_92.Thm_GlobalTheory_ThK_EvNeZero_pure_ne_zero
import Theorems.hex_5a.hex_c4.Thm_GlobalTheory_ThK_EvUniqInf_rest_pure
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open scoped TensorProduct NNReal Matrix SchwartzMap
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open scoped Classical
open GlobalTheory.ThK.EvCompNe
namespace GlobalTheory.ThK.EvCompNe
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b)
    (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (Mm : Model σ G₁.V' G.W), Mm.IsGood B.ψ →
    ∀ e₁, IsEv B G.M' Mm H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e₁ →
    ∀ e₂, IsEv B Mm G₁.M' 1 H'.ι (iso0 b H') e₂ →
      ∃ Φ ∈ schA F (Fin (b + 2) × Fin (a + (b + 2))), e₂ (e₁ Φ) ≠ 0 := by
  intro _ F E _ _ _ _ _ σ B a b G G₁ H H' _ X om om' om₁ om₁' hT hT₁ Mm hMm e₁ he₁ e₂ he₂
  have hB := hT.base
  have hG' := hT.geo.hM'
  have hG₁' := hT₁.geo.hM'
  obtain ⟨ei₁, ev₁, hne₁, hv₁, hl₁⟩ := he₁.loc
  obtain ⟨ei₂, ev₂, hne₂, hv₂, hl₂⟩ := he₂.loc
  have key : ∃ f, ei₂ (ei₁ f) ≠ 0 := by
    by_contra! hall
    obtain ⟨f₀, hf₀⟩ : ∃ f, ei₁ f ≠ 0 := by
      by_contra! h
      exact hne₁ (ContinuousLinearMap.ext h)
    obtain ⟨h, hh⟩ : ∃ h, ei₂ h ≠ 0 := by
      by_contra! h'
      exact hne₂ (ContinuousLinearMap.ext h')
    obtain ⟨y, hy⟩ : ∃ y, ei₂ h y ≠ 0 := by
      by_contra! h'
      exact hh (SchwartzMap.ext h')
    let T : SInf F (Fin b × Fin (a + (b + 2))) →L[ℂ] ℂ :=
      (BoundedContinuousFunction.evalCLM ℂ y).comp ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ _ ℂ).comp ei₂)
    have hTap : ∀ g, T g = ei₂ g y := fun g => rfl
    have hT0 : T = 0 := GlobalTheory.T.schrodinger_invariant_functional_zero (GlobalTheory.ArchUniq.trP F _) (GlobalTheory.ArchUniq.Coord.isPairing_trP _) T (ei₁ f₀) hf₀
      (fun w g₁ hg₁ => by
        obtain ⟨f₁, hf₁⟩ := range_stable hB hG' hMm he₁ ei₁ ev₁ hv₁ hl₁ f₀ w g₁ hg₁
        rw [hTap, ← hf₁, hall f₁]
        rfl)
    exact hy (by rw [← hTap, hT0]; rfl)
  obtain ⟨f, hf⟩ := key
  have hR := GlobalTheory.ThK.EvUniqInf.rest_pure f G.M'.vac (fun v => (hG'.vac v).1) hG'.std
  refine ⟨GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f G.M'.vac, hR.2, ?_⟩
  have hvac₁ : (fun v => ev₁ v (G.M'.vac v)) = Mm.vac := funext fun v => (hv₁ v).1
  have hvac₂ : (fun v => ev₂ v (Mm.vac v)) = G₁.M'.vac := funext fun v => (hv₂ v).1
  rw [hl₁ f G.M'.vac (fun v => (hG'.vac v).1) (Eventually.of_forall fun _ => rfl), hvac₁,
    hl₂ (ei₁ f) Mm.vac (fun v => (hMm.vac v).1) (Eventually.of_forall fun _ => rfl), hvac₂]
  exact GlobalTheory.ThK.EvNeZero.pure_ne_zero _ hf G₁.M'.vac (fun v => (hG₁'.vac v).2.1) hG₁'.std
end GlobalTheory.ThK.EvCompNe
