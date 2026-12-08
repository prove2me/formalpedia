-- Prove2me | solution 1 for GlobalTheory.EqCovol.fib_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:06:02.982781+00:00
-- url     : https://prove2.me/submissions/9b7c0cc5-ddca-4f7e-94e5-9a7940b398c7

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockTriangularOfMulEqOne
import Definitions.hex_12.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PerFrLact
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_d8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFlagDomainModelsOfFamilyUniformisation
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsUnf
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinrankEqOfInjectiveOfSpan
import Definitions.hex_c4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelGroupFiniteIndexUnitaryStabiliserStatement
import Definitions.hex_6d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalGroupActsFreelyOnFlagsStatement
import Definitions.hex_8a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TransvectionMemPrincipalCongruenceGroupStatement
import Definitions.hex_39.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtensionStatement
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
import Definitions.hex_0b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnfFamily
import Definitions.hex_cb.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFullLevelGroupDataSameCovolume
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_92.hex_05.Thm_Formalism_L2_Pj_dom_lact
import Theorems.hex_6c.hex_02.Thm_Formalism_L2_Pj_dom_rmul
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a4.hex_47.Thm_GlobalTheory_FibreFlag_fibTri
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_ea.hex_bb.Thm_GlobalTheory_IsUnfEx_exists_xi
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6e.hex_ce.Thm_GlobalTheory_ModelsExist_exists_modelsOf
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
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_f1.hex_8b.Thm_GlobalTheory_T_hasse_norm_theorem_quadratic_extension
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_c8.hex_57.Thm_GlobalTheory_exists_herm_coord_of_datum
import Theorems.hex_8b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_lact
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif
open ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up MeasureTheory
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.EqCovol
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ}
namespace GlobalTheory.EqCovol
theorem _root_.solution {g : ℕ} (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ))
    (F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1))
    (hσ : GoodEmb c σ) (hr : r = Dw.p + Dw.q) (k : Fin F.n) (Y : Data E r) (φ : (F.Di k).La ≃ₗ[𝓞 E] Y.Λ)
    (hty : Y.p0 = Dw.q ∧ ∀ τ : E →+* ℂ, τ ∈ Y.Ψ ↔ τ (H.rt : E) = H.rt0)
    (hchi : ∀ la γ, Y.χ la γ = 1)
    (hef : ∀ a b, (((F.Di k).EF a b : ℤ) : ℚ) =
      Algebra.trace ℚ E (-Y.ξ0 * herm Y.Gm (φ a : Fin r → E) (φ b)))
    (hgam : ∀ γ : GL (Fin r) E, γ ∈ Y.Γ ↔ IsUStab Y.Gm Y.Λ γ ∧
      (∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) (F.Di k).La), ∃ b : (F.Di k).La,
        (γ : Matrix (Fin r) (Fin r) E).mulVec (φ a : Fin r → E) =
          (φ a : Fin r → E) + (l.M : ℕ) • (φ b : Fin r → E)) ∧
      ∀ a : (F.Di k).La, ∃ b : (F.Di k).La,
        (γ : Matrix (Fin r) (Fin r) E).mulVec (φ a : Fin r → E) = (φ a : Fin r → E) + (l.A : ℕ) • (φ b : Fin r → E))
    (hneg : ∀ τ ∈ Y.Ψ, (τ Y.ξ0).im < 0) :
    ∀ (x x' : Y.dom) (Pm Pm' : (F.Di k).La →+ (Fin g → ℂ))
      (v v' : ∀ τ, Fin (Dw.mult τ) → (Sp (DualNumber (CAt σ)) ⟶ Xo.univ.t.G.left)),
      (∀ a j, Pm a j = perFr Y x.1 (φ a : Fin r → E) (relab c σ (e j).1) (e j).2) →
      (∀ a j, Pm' a j = perFr Y x'.1 (φ a : Fin r → E) (relab c σ (e j).1) (e j).2) →
      F.u k Pm = F.u k Pm' →
      (∀ τ (i : Fin (Dw.mult τ)), IsDerivAt0 (fun z => (F.ex k Pm z).left) (Pi.single (e.symm ⟨τ, i⟩) 1) (v τ i)) →
      (∀ τ (i : Fin (Dw.mult τ)), IsDerivAt0 (fun z => (F.ex k Pm' z).left) (Pi.single (e.symm ⟨τ, i⟩) 1)
        (v' τ i)) →
      (∀ τ (i : Fin (Dw.mult τ)), ∃ cf : Fin (Dw.mult τ) → CAt σ, IsUnit (cf i) ∧ (∀ j, i < j → cf j = 0) ∧
        IsCombAt (F.u k Pm) (v τ) cf (v' τ i)) →
      ∃ γ ∈ Y.Γ, ∃ b ∈ Bor Y.Ψ r, x'.1 = rmul (lact γ x.1) b := by
  classical
  obtain ⟨ξ₀, hcc, hne, him⟩ := GlobalTheory.IsUnfEx.exists_xi H
  have hcc' : cc (-ξ₀) = -(-ξ₀) := by
    unfold cc at hcc ⊢
    rw [map_neg, hcc]
  obtain ⟨Gm, φ0, hφ0⟩ := GlobalTheory.exists_herm_coord_of_datum E H Dw (-ξ₀) hcc' (neg_ne_zero.2 hne) r hr
  obtain ⟨M0, hM0, hN0, -⟩ := GlobalTheory.ModelsExist.exists_modelsOf GlobalTheory.T.hasse_norm_theorem_quadratic_extension E H Dw l Xo _ _ _ F r ξ₀ Gm φ0 hcc him hφ0
  let Good : ∀ i : Fin F.n, (Σ X : Data E r, (F.Di i).La ≃ₗ[𝓞 E] X.Λ) → Prop := fun i p =>
    (p.1.p0 = Dw.q ∧ ∀ τ : E →+* ℂ, τ ∈ p.1.Ψ ↔ τ (H.rt : E) = H.rt0) ∧ (∀ la γ, p.1.χ la γ = 1) ∧
    (∀ a b, (((F.Di i).EF a b : ℤ) : ℚ) =
      Algebra.trace ℚ E (-p.1.ξ0 * herm p.1.Gm (p.2 a : Fin r → E) (p.2 b))) ∧
    (∀ γ : GL (Fin r) E, γ ∈ p.1.Γ ↔ IsUStab p.1.Gm p.1.Λ γ ∧
      (∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) (F.Di i).La), ∃ b : (F.Di i).La,
        (γ : Matrix (Fin r) (Fin r) E).mulVec (p.2 a : Fin r → E) =
          (p.2 a : Fin r → E) + (l.M : ℕ) • (p.2 b : Fin r → E)) ∧
      ∀ a : (F.Di i).La, ∃ b : (F.Di i).La,
        (γ : Matrix (Fin r) (Fin r) E).mulVec (p.2 a : Fin r → E) =
          (p.2 a : Fin r → E) + (l.A : ℕ) • (p.2 b : Fin r → E)) ∧
    ∀ τ ∈ p.1.Ψ, (τ p.1.ξ0).im < 0
  obtain ⟨f, hf, hk⟩ : ∃ f : ∀ i : Fin F.n, (Σ X : Data E r, (F.Di i).La ≃ₗ[𝓞 E] X.Λ),
      (∀ i, Good i (f i)) ∧ f k = ⟨Y, φ⟩ := by
    refine ⟨Function.update (fun i => ⟨M0.X i, M0.φ i⟩) k ⟨Y, φ⟩, ?_, Function.update_self ..⟩
    rw [Function.forall_update_iff _ Good]
    exact ⟨⟨hty, hchi, hef, hgam, hneg⟩, fun i _ => ⟨hM0.type i, hM0.chi i, hM0.ef i, hM0.gam i, hN0 i⟩⟩
  let M : ModelsOf F r := ⟨fun i => (f i).1, fun i => (f i).2⟩
  have hM : ModelBase M :=
    { rank := hr
      type := fun i => (hf i).1
      chi := fun i => (hf i).2.1
      ef := fun i => (hf i).2.2.1
      gam := fun i => (hf i).2.2.2.1
      domStab := fun i x hx => ⟨fun b hb => Formalism.L2.Pj.dom_rmul _ hx hb,
        fun γ hγ => Formalism.L2.Pj.dom_lact _ hx ((M.X i).Γ_stab γ hγ)⟩ }
  have hT := GlobalTheory.FibreFlag.fibTri E H Dw l Xo c σ g e F r M hσ hM fun i => (hf i).2.2.2.2
  have key : ∀ (x x' : (f k).1.dom) (Pm Pm' : (F.Di k).La →+ (Fin g → ℂ))
      (v v' : ∀ τ, Fin (Dw.mult τ) → (Sp (DualNumber (CAt σ)) ⟶ Xo.univ.t.G.left)),
      (∀ a j, Pm a j = perFr (f k).1 x.1 ((f k).2 a : Fin r → E) (relab c σ (e j).1) (e j).2) →
      (∀ a j, Pm' a j = perFr (f k).1 x'.1 ((f k).2 a : Fin r → E) (relab c σ (e j).1) (e j).2) →
      F.u k Pm = F.u k Pm' →
      (∀ τ (i : Fin (Dw.mult τ)), IsDerivAt0 (fun z => (F.ex k Pm z).left) (Pi.single (e.symm ⟨τ, i⟩) 1) (v τ i)) →
      (∀ τ (i : Fin (Dw.mult τ)), IsDerivAt0 (fun z => (F.ex k Pm' z).left) (Pi.single (e.symm ⟨τ, i⟩) 1)
        (v' τ i)) →
      (∀ τ (i : Fin (Dw.mult τ)), ∃ cf : Fin (Dw.mult τ) → CAt σ, IsUnit (cf i) ∧ (∀ j, i < j → cf j = 0) ∧
        IsCombAt (F.u k Pm) (v τ) cf (v' τ i)) →
      ∃ γ ∈ (f k).1.Γ, ∃ b ∈ Bor (f k).1.Ψ r, x'.1 = rmul (lact γ x.1) b := by
    intro x x' Pm Pm' v v' h1 h2 h3 h4 h5 h6
    obtain ⟨γ, hγ, b, hb, h⟩ := hT k k x x' Pm Pm' v v' h1 h2 h3 h4 h5 h6
    exact ⟨γ, hγ, b, hb, eq_of_heq (Sigma.mk.inj_iff.1 h).2⟩
  generalize f k = p at key hk
  subst hk
  exact key
end GlobalTheory.EqCovol
