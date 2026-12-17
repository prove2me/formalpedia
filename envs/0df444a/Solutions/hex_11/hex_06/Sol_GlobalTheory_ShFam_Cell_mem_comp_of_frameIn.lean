-- Prove2me | solution 1 for GlobalTheory.ShFam.Cell.mem_comp_of_frameIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:46:58.666745+00:00
-- url     : https://prove2.me/submissions/3721af9f-2196-48bd-832d-36b7ab9931cd

import Mathlib
import Definitions.hex_25.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerGeoHom
import Definitions.hex_88.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameSectionStatement
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameUniqueStatement
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricPointExtendsCharacterStatement
import Definitions.hex_77.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusEigenFrameCompatStatement
import Definitions.hex_ba.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameTransitionStatement
import Definitions.hex_55.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameComponentStatement
import Definitions.hex_cb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenframeOnAffineOpen
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_da.hex_95.Thm_GlobalTheory_SectionRing_isDomain
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_b5.hex_85.Thm_GlobalTheory_T_exists_cell_lands_of_eigFrame
import Theorems.hex_36.hex_54.Thm_GlobalTheory_T_flag_torus_eigen_frame_compat
import Theorems.hex_71.hex_eb.Thm_GlobalTheory_T_flag_torus_frame_component
import Theorems.hex_1a.hex_d2.Thm_GlobalTheory_T_flag_torus_frame_transition
import Theorems.hex_99.hex_e8.Thm_GlobalTheory_T_flag_torus_frame_unique
import Theorems.hex_9f.hex_b2.Thm_GlobalTheory_T_geometric_point_extends_character
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4f.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_isDomain
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell
namespace GlobalTheory.ShFam.Cell
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F}, ∀ {σ : c.F →+* ℂ} {N : ℕ} {U : Formalism.L2.PjFree.Unf Xo c σ N} (Φ : FlagTor Z e U) (k : U.Comp) {V : (gen Z).Opens} (hV : IsAffineOpen V) {φV : c.F →+* Γ(gen Z, V)} (f₀ : EigFrame Z φV (hV.fromSpec ≫ genι Z)), hV.fromSpec ≫ genStr Z = spMap φV → IsIntegral V.toScheme → ∀ (w : ∀ τ : E →+* ℂ, Equiv.Perm (Fin (Dw.mult τ))) (y : (Φ.C k).Y.X), y ∈ Cell.cellOpen (Φ.C k) hV f₀ w → ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ψ : Γ(gen Z, V) →+* Ω) (x : Sp Ω ⟶ gen Z) (hx : spMap ψ ≫ hV.fromSpec = x) (g : EigFrame Z (ψ.comp φV) (x ≫ genι Z)) (a : Cell.Coord Dw → Ω), Cell.FrameIn hV f₀ w ψ hx g a → ∀ (i : U.Comp) (p : Sp Ω ⟶ (Φ.C i).Y.X), p ≫ (Φ.C i).π = x → (Φ.C i).Carries p g → i = k := by
  intro E _ _ _ H Dw l Xo c O _ β Z F _ e σ N U Φ k V hV φV f₀ hstr hint w y hy Ω _ _ ψ x hx g a hg i p hp hc

  haveI : Nonempty V.toScheme := inferInstance
  haveI : IsDomain Γ(V.toScheme, ⊤) := inferInstance
  haveI : IsDomain Γ(gen Z, V) := (V.topIso.commRingCatIsoToRingEquiv).symm.toMulEquiv.isDomain
  let t₀ : PrimeSpectrum (MvPolynomial (Coord Dw) Γ(gen Z, V)) := ⟨⊥, Ideal.bot_prime⟩
  obtain ⟨i₀, h₀⟩ := GlobalTheory.T.exists_cell_lands_of_eigFrame Φ hV f₀ hstr w (GeoF t₀) ((geoHom t₀).comp MvPolynomial.C)
    (fun j => geoHom t₀ (MvPolynomial.X j))
  have hall : ∀ t, InComp Φ hV f₀ w i₀ t := fun t => GlobalTheory.T.flag_torus_frame_unique Φ hV f₀ hstr w i₀ t₀ t bot_le h₀

  have key : ∀ (K : Type) [Field K] [IsAlgClosed K] (ψ' : Γ(gen Z, V) →+* K) (a' : Coord Dw → K)
      (x' : Sp K ⟶ gen Z) (hx' : spMap ψ' ≫ hV.fromSpec = x') (g' : EigFrame Z (ψ'.comp φV) (x' ≫ genι Z)),
      FrameIn hV f₀ w ψ' hx' g' a' → ∀ (j : U.Comp) (p' : Sp K ⟶ (Φ.C j).Y.X), p' ≫ (Φ.C j).π = x' →
      (Φ.C j).Carries p' g' → j = i₀ := by
    intro K _ _ ψ' a' x' hx' g' hg' j p' hp' hc'
    let χ : MvPolynomial (Coord Dw) Γ(gen Z, V) →+* K := MvPolynomial.eval₂Hom ψ' a'
    let t : PrimeSpectrum (MvPolynomial (Coord Dw) Γ(gen Z, V)) := ⟨RingHom.ker χ, RingHom.ker_isPrime χ⟩
    obtain ⟨em, hem⟩ := GlobalTheory.T.geometric_point_extends_character t K χ rfl
    have h1 := GlobalTheory.T.flag_torus_eigen_frame_compat Φ hV f₀ w i₀ em _ _ (hall t)
    have e1 : em.comp ((geoHom t).comp MvPolynomial.C) = ψ' := by
      rw [← RingHom.comp_assoc, hem]; exact MvPolynomial.eval₂Hom_comp_C ψ' a'
    have e2 : (em ∘ fun j => geoHom t (MvPolynomial.X j)) = a' := by
      funext j; show (em.comp (geoHom t)) (MvPolynomial.X j) = a' j
      rw [hem]; exact MvPolynomial.eval₂Hom_X' ψ' a' j
    rw [e1, e2] at h1
    exact GlobalTheory.T.flag_torus_frame_transition Φ hV f₀ hstr w i₀ K ψ' a' h1 x' hx' g' hg' j p' hp' hc'
  obtain ⟨Ω₁, _, _, ψ₁, a₁, g₁, hg₁, p₁, hp₁, hc₁⟩ := GlobalTheory.T.flag_torus_frame_component Φ k hV f₀ hstr w y hy
  have hk := key Ω₁ ψ₁ a₁ _ rfl g₁ hg₁ k p₁ hp₁ hc₁
  have hi := key Ω ψ a x hx g hg i p hp hc
  rw [hi, hk]
end GlobalTheory.ShFam.Cell
