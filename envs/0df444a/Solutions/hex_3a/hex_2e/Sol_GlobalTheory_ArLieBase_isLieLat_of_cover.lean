-- Prove2me | solution 1 for GlobalTheory.ArLieBase.isLieLat_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:49:32.160233+00:00
-- url     : https://prove2.me/submissions/13c6d799-aef2-4d04-86c4-50d89c0d9d52

import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_28.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightFourth
import Theorems.hex_aa.hex_5d.Thm_GlobalTheory_ArLieBase_intComb_of_intMatrix
import Theorems.hex_54.hex_e2.Thm_GlobalTheory_ArLieBase_top_le_preimage_of_closedPoint
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ce.hex_e7.Thm_GlobalTheory_ShFam_Pad_ioOf_le_one_iff
import Theorems.hex_05.hex_8b.Thm_GlobalTheory_ShFam_Pad_residueCharacteristic_mem
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_83.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_F_evalPt
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArLieBase
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ArLieBase
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l) (c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l) (Oz : Type) [CommRing Oz] (β : Oz →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (F : Type) [Field F] [NumberField F] (e : F ≃+* c.F) (X W : Scheme.{0}) (jB : W ⟶ X) (πB : W ⟶ gen Z) (M : X.Modules) (r : ℕ) (τ : E →+* ℂ) (dual : Bool) (kind : ℕ → Bool) (ι : Type) (U : ι → X.Opens) (f : ∀ i, Fin r → Γ(M, U i)) (hf : ∀ i, VB.IsFrame (f i)) (uu : FrAssign Z M r jB), (∀ x : X, ∃ i, x ∈ U i) → IsLieFrames Z e jB πB M r τ dual uu → (∀ i, IsLocLat Z e jB πB r τ kind (U i) (uu (U i) (f i) (hf i))) → IsLieLat Z e jB πB M r τ kind (fun _ => True) uu := by
  intro E _ _ _ H Dw l Xo c Oz _ β Z F _ _ e X W jB πB M r τ dual kind ι U f hf uu hcov hLF hLL
  have key : ∀ (U₀ : X.Opens) (f₀ : Fin r → Γ(M, U₀)) (hf₀ : VB.IsFrame f₀),
      IsLocLat Z e jB πB r τ kind U₀ (uu U₀ f₀ hf₀) := by
    intro U₀ f₀ hf₀ v hp ε xg xt hgen hxt hxtU hx
    obtain ⟨i, hi⟩ := hcov (xt.base (IsLocalRing.closedPoint ε.O))
    have hxti : ⊤ ≤ xt ⁻¹ᵁ U i := top_le_preimage_of_closedPoint xt _ hi
    have hcomp : ∀ V : X.Opens, ⊤ ≤ xt ⁻¹ᵁ V → ⊤ ≤ (xg ≫ jB) ⁻¹ᵁ V := fun V hV => by
      rw [← hxt, Scheme.Hom.comp_preimage]; exact fun z _ => hV trivial
    have hxgi := hcomp _ hxti
    obtain ⟨δ, hδ, hiff⟩ := hLL i v hp ε xg xt hgen hxt hxti hxgi
    refine ⟨δ, hδ, fun w hw => Iff.trans ?_ (hiff w hw)⟩
    haveI : Fact (resP v).Prime := ⟨hp⟩
    have hint : ∀ (V : X.Opens), ⊤ ≤ xt ⁻¹ᵁ V → ∀ (hV : ⊤ ≤ (xg ≫ jB) ⁻¹ᵁ V) (s : Γ(X, V)),
        ‖ioOf (resP v) ε (TangentOrigin.evalPt (xg ≫ jB) V hV s)‖ ≤ 1 := by
      intro V hV hV' s
      have key : ∀ (y : Sp (AlgebraicClosure F) ⟶ X) (hy : spMap ε.O.subtype ≫ xt = y) (h : ⊤ ≤ y ⁻¹ᵁ V),
          TangentOrigin.evalPt y V h s ∈ ε.O := by
        rintro _ rfl h
        rw [TangentOrigin.evalPt_spMap_comp ε.O.subtype xt V hV h s]
        exact (TangentOrigin.evalPt xt V hV s).2
      exact (ioOf_le_one_iff (resP v) (residueCharacteristic_mem v) ε _).2 (key _ hxt hV')
    have hinf : ∀ V V' : X.Opens, ⊤ ≤ xt ⁻¹ᵁ V → ⊤ ≤ xt ⁻¹ᵁ V' → ⊤ ≤ xt ⁻¹ᵁ (V ⊓ V') :=
      fun V V' h h' z hz => ⟨h hz, h' hz⟩
    have htan : ∀ (V : X.Opens) (g : Fin r → Γ(M, V)) (hg : VB.IsFrame g) (h : ⊤ ≤ (xg ≫ jB) ⁻¹ᵁ V) b,
        IsTanAtG Z.t (xg ≫ πB ≫ genι Z) (uu V g hg _ xg h b) :=
      fun V g hg h b => ((hLF.1 V g hg _ xg h _ hgen).1 b).1
    obtain ⟨A, hA, hAn⟩ : ∃ A : Matrix (Fin r) (Fin r) (AlgebraicClosure F),
        (∀ j, IsCombAtG Z.t (xg ≫ πB ≫ genι Z) (uu U₀ f₀ hf₀ _ xg hx) (fun b => A b j)
          (uu (U i) (f i) (hf i) _ xg hxgi j)) ∧ ∀ b j, ‖ioOf (resP v) ε (A b j)‖ ≤ 1 := by
      cases dual
      · exact ⟨fun b j => TangentOrigin.evalPt (xg ≫ jB) (U₀ ⊓ U i) (hcomp _ (hinf _ _ hxtU hxti)) (trCo hf₀ (f i) b j),
          fun j => hLF.2.1 U₀ (U i) f₀ (f i) hf₀ (hf i) _ xg hx hxgi _ j, fun b j => hint _ (hinf _ _ hxtU hxti) _ _⟩
      · exact ⟨fun b j => TangentOrigin.evalPt (xg ≫ jB) (U i ⊓ U₀) (hcomp _ (hinf _ _ hxti hxtU)) (trCo (hf i) f₀ j b),
          fun j => hLF.2.1 (U i) U₀ (f i) f₀ (hf i) hf₀ _ xg hxgi hx _ j, fun b j => hint _ (hinf _ _ hxti hxtU) _ _⟩
    obtain ⟨B, hB, hBn⟩ : ∃ B : Matrix (Fin r) (Fin r) (AlgebraicClosure F),
        (∀ j, IsCombAtG Z.t (xg ≫ πB ≫ genι Z) (uu (U i) (f i) (hf i) _ xg hxgi) (fun b => B b j)
          (uu U₀ f₀ hf₀ _ xg hx j)) ∧ ∀ b j, ‖ioOf (resP v) ε (B b j)‖ ≤ 1 := by
      cases dual
      · exact ⟨fun b j => TangentOrigin.evalPt (xg ≫ jB) (U i ⊓ U₀) (hcomp _ (hinf _ _ hxti hxtU)) (trCo (hf i) f₀ b j),
          fun j => hLF.2.1 (U i) U₀ (f i) f₀ (hf i) hf₀ _ xg hxgi hx _ j, fun b j => hint _ (hinf _ _ hxti hxtU) _ _⟩
      · exact ⟨fun b j => TangentOrigin.evalPt (xg ≫ jB) (U₀ ⊓ U i) (hcomp _ (hinf _ _ hxtU hxti)) (trCo hf₀ (f i) j b),
          fun j => hLF.2.1 U₀ (U i) f₀ (f i) hf₀ (hf i) _ xg hx hxgi _ j, fun b j => hint _ (hinf _ _ hxtU hxti) _ _⟩
    exact ⟨intComb_of_intMatrix Z.t _ (htan _ _ _ _) B hB hBn w, intComb_of_intMatrix Z.t _ (htan _ _ _ _) A hA hAn w⟩
  exact fun v _ hp ε xg xt h1 h2 U₀ f₀ hf₀ h3 hx => key U₀ f₀ hf₀ v hp ε xg xt h1 h2 h3 hx
end GlobalTheory.ArLieBase
