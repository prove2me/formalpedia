-- Prove2me | solution 1 for LevelTowerAlt.int_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:05:29.85504+00:00
-- url     : https://prove2.me/submissions/4e110a0b-4aea-49ef-864b-82bfdd76f54e

import Definitions.hex_be.hex_34.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FinrankOfLieMult
import Definitions.hex_b3.hex_f5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsGram
import Definitions.hex_c8.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUniqueStatement
import Definitions.hex_d3.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRingStatement
import Definitions.hex_70.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExtendedArcUAdicUniformisationOfArcData
import Definitions.hex_e8.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegree
import Definitions.hex_7a.hex_eb.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemSpan
import Theorems.hex_da.hex_0b.Thm_LevelTowerAlt_exists_push
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_5a.Thm_GlobalTheory_T_lie_model_eigenvectors_action
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_dc.hex_9e.Thm_GlobalTheory_UnitSec_exists_push
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_bf.hex_e8.Thm_LevelTowerAlt_exists_model
import Theorems.hex_66.hex_ee.Thm_LevelTowerAlt_left_eq_of_cart
import Theorems.hex_31.hex_4d.Thm_LevelTowerAlt_spDual_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_71.hex_30.Thm_PositivityTheory_Xgf_lie_model_eigenvectors_action
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GroundTheory.Heights₂.Heights TensorProduct
set_option linter.unusedSectionVars false
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {L : Type} [Field L] [NumberField L] {t' : SAB H (Sp (𝓞 L))} {B : HermitianBundle.{0} L}
  (MB : LieModel t'.G (𝟙 _) B.carrier) {ρM : 𝓞 E →+* Module.End (𝓞 L) B.carrier}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {F : Type} [Field F] [NumberField F]
  {β : c.F →+* F} {e : L →+* F} {tK : SAB H (Sp F)} {y : Sp F ⟶ Xo.XF c} {U : Set (Xo.XF c)} {τ : E →+* ℂ}
  {φ : FrameFn Xo c} {s₁ s₂ : 𝓞 E →+* 𝓞 L}
namespace LevelTowerAlt
theorem _root_.solution (hρ : MB.IsActOf t'.act.act ρM) (n : SABMap tK t' (spMap (e.comp (algebraMap (𝓞 L) L))))
    (mf : SABMap tK Xo.univ.t (under y)) {V : Type} [CommRing V] [IsDomain V] [Algebra V F] (gV : 𝓞 L →+* V)
    (hgV : (algebraMap V F).comp gV = e.comp (algebraMap (𝓞 L) L)) {T : SAB H (Sp V)} (mT : SABMap T t' (spMap gV))
    (m'' : SABMap tK T (spMap (algebraMap V F))) (hm : n.φ = m''.φ ≫ mT.φ)
    {vK : B.carrier → (epsAt (𝟙 (Sp F)) ⟶ tK.G)} {vec : B.carrier → (epsAt (under y) ⟶ Xo.univ.t.G)}
    (h1 : ∀ z, (vK z).left ≫ n.φ = spMap (dualMap (e.comp (algebraMap (𝓞 L) L))) ≫ (MB.pt z).left)
    (h2 : ∀ z, (vK z).left ≫ mf.φ = (vec z).left) (s : 𝓞 E →+* 𝓞 L) {r : ℕ} (x : Fin r → B.carrier)
    (hx : ∀ k, x k ∈ eigSp ρM s) (hli : LinearIndependent (𝓞 L) x)
    (hsp : ∀ z ∈ eigSp ρM s, ∃ u, IsUnit (gV u) ∧ u • z ∈ Submodule.span (𝓞 L) (Set.range x)) :
    IsIntFrame mf m'' ((e.comp (algebraMap (𝓞 L) L)).comp s) fun k => vec (x k) := by
  have hg : Function.Injective gV := by
    have h : Function.Injective ((algebraMap V F).comp gV) := by
      rw [hgV]
      exact e.injective.comp (IsFractionRing.injective _ _)
    exact Function.Injective.of_comp (f := algebraMap V F) h
  obtain ⟨W, _, _, MW, ρW, j, k1, k2, -, k4⟩ := exists_model MB hρ mT gV hg (𝟙 _) (Category.id_comp _)
  refine ⟨gV.comp s, fun k => MW.pt (j (x k)), ?_, ?_, fun k => ⟨(vK (x k)).left, h2 _, ?_⟩⟩
  · rw [← RingHom.comp_assoc, hgV]
  · exact (((GlobalTheory.T.lie_model_eigenvectors_action _ V T.G _ W MW).2 _ T.act ρW _ k1).2 r fun k => j (x k)).2 (k4 s r x hx hli hsp)
  · obtain ⟨v, hv⟩ := exists_push m'' (x := spMap (algebraMap V F) ≫ 𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (vK (x k))
    rw [hv]
    refine left_eq_of_cart mT (algebraMap V F) rfl _ v ?_
    rw [← hv, Category.assoc, ← hm, h1, k2, ← Category.assoc, ← spDual_comp, hgV]
end LevelTowerAlt
