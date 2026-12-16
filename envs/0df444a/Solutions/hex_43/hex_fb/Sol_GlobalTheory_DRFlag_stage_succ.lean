-- Prove2me | solution 1 for GlobalTheory.DRFlag.stage_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:26:44.889005+00:00
-- url     : https://prove2.me/submissions/a6e1006d-d79a-4886-a659-94aae869c8a0

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntStepZeroStatement
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAtlasRefiningCocycleStatement
import Definitions.hex_fe.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyAdaptedOfIntStepStatement
import Definitions.hex_f8.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedNextStepTypeStatement
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedSubstepClosureStatement
import Definitions.hex_dc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedLinearPullbackStatement
import Definitions.hex_b8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasPullbackPreservesStepStatement
import Definitions.hex_00.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedClosureLocalSystemStatement
import Definitions.hex_f8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfFullIntStepStatement
import Definitions.hex_c0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyClosureOfEmbeddingStatement
import Definitions.hex_de.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedEmbeddingStatement
import Definitions.hex_24.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasModelComparisonStatement
import Definitions.hex_4c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelOfAtlasStatement
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDeRhamFlag
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_44.hex_24.Thm_GlobalTheory_CoverGlue_mem_range
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_de.hex_42.Thm_GlobalTheory_DRFlag_Atlas_FlagAt_exists_up
import Theorems.hex_68.hex_2b.Thm_GlobalTheory_DRFlag_exists_up
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_e1.hex_ce.Thm_GlobalTheory_FieldPull_exists_up
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a4.hex_e6.Thm_GlobalTheory_GaloisDescent_exists_up
import Theorems.hex_91.hex_8c.Thm_GlobalTheory_GeneratorPull_exists_up
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_8d.Thm_GlobalTheory_KS_PtDual_ev_res
import Theorems.hex_e9.hex_75.Thm_GlobalTheory_KeyBasis_exists_up
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_78.hex_89.Thm_GlobalTheory_LocM_isDiscreteValuationRing_V
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_PsiAbelian_ev_res
import Theorems.hex_d1.hex_89.Thm_GlobalTheory_QuotientDescent_Equivariant_exists_up
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_0b.hex_fe.Thm_GlobalTheory_SS_WeakNeronEx_spMap_ev
import Theorems.hex_c6.hex_14.Thm_GlobalTheory_SS_WtRat_ev_res
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_SS_WtRat_ev_spMap
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d7.hex_d4.Thm_GlobalTheory_T_adapted_closure_local_system
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_T_adapted_linear_pullback
import Theorems.hex_67.hex_9c.Thm_GlobalTheory_T_adapted_next_step_type
import Theorems.hex_26.hex_52.Thm_GlobalTheory_T_adapted_substep_closure
import Theorems.hex_fa.hex_e9.Thm_GlobalTheory_T_atlas_model_comparison
import Theorems.hex_5c.hex_04.Thm_GlobalTheory_T_atlas_pullback_preserves_step
import Theorems.hex_b7.hex_1b.Thm_GlobalTheory_T_exists_adapted_embedding
import Theorems.hex_4d.hex_83.Thm_GlobalTheory_T_exists_atlas_refining_cocycle
import Theorems.hex_31.hex_b0.Thm_GlobalTheory_T_nonempty_adapted_of_intStep
import Theorems.hex_c6.hex_84.Thm_GlobalTheory_T_nonempty_closure_of_embedding
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_ZH_TestVal_charZero
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_ZH_TorsFrame_le_preimage_inf
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_59.hex_4c.Thm_GlobalTheory_ZJ_Core_Test_charZero
import Theorems.hex_2d.hex_d6.Thm_GlobalTheory_ZM_OpenFamily_Covered_dense
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tau tau_le spMap_ev ev_res ev_spMap le_preimage_inf le_preimage_map le_preimage_mono le_preimage_comp tanPull initSpan mem_initSpan)
open GlobalTheory GlobalTheory.DRFlag
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.DRFlag
theorem _root_.solution (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (Z : Mdl Y i₀) {k k' : (E →+* ℂ) → ℕ} (σ : E →+* ℂ)
    (hk : k σ < Dw.mult σ) (h₁ : k' σ = k σ + 1) (h₂ : ∀ σ', σ' ≠ σ → k' σ' = k σ') (h : PiLocalization₂ Z k) : PiLocalization₂ Z k' := by
  classical
  have := isDiscreteValuationRing_V Z.i.c W hp hW
  have : CharZero Z.i.c.F := RingHom.charZero Z.i.c.F.val.toRingHom
  obtain ⟨X, π, ty, A₀, f, geo, hf, s₁, s₂, s₃, int, fl, mn⟩ := h
  obtain ⟨D₀, N, hEm⟩ := GlobalTheory.T.exists_adapted_embedding E H Dw _ _ _ _ _ _ _ _ A₀ σ (k σ) geo
    (GlobalTheory.T.nonempty_adapted_of_intStep E H Dw _ _ _ _ _ _ _ _ A₀ σ (k σ) geo (int σ))
  obtain ⟨A, hA, α, hα⟩ := GlobalTheory.T.exists_atlas_refining_cocycle E H Dw _ _ _ _ _ _ _ _ A₀ D₀.C
  let D : Adapted A σ (k σ) :=
    ⟨D₀.C, D₀.b, fun a K _ w hw u hu => D₀.int a K w hw u ((hA K w _).1 hu), D₀.coord⟩
  have ex : ∃ r, k σ + r + 1 ∈ ty σ ∨ k σ + r + 1 = Dw.mult σ := ⟨Dw.mult σ - k σ - 1, Or.inr (by omega)⟩
  let r := Nat.find ex
  have hr : k σ + r + 1 ∈ ty σ ∨ k σ + r + 1 = Dw.mult σ := Nat.find_spec ex
  have hj : k σ + r + 1 ≤ Dw.mult σ := by
    rcases hr with h | h
    · exact Nat.lt_succ_iff.1 (Finset.mem_range.1 (s₂ σ h))
    · exact h.le
  have gap : ∀ e ∈ ty σ, e ≤ k σ ∨ k σ + r + 1 ≤ e := fun e he => by
    by_cases h : e ≤ k σ
    · exact Or.inl h
    · have : r ≤ e - k σ - 1 := Nat.find_min' ex (Or.inl (by rwa [show k σ + (e - k σ - 1) + 1 = e by omega]))
      exact Or.inr (by omega)
  obtain ⟨Sb, hSb⟩ := GlobalTheory.T.adapted_next_step_type E H Dw _ _ _ _ _ _ _ _ A σ (k σ) r D hj hr α hα
  obtain ⟨Cl⟩ := GlobalTheory.T.nonempty_closure_of_embedding _ X (π ≫ (Y Z.i).s) geo.proj geo.normal geo.flat D.C N hEm A.ch r Sb
  let ty' := Function.update ty σ (insert (k σ + 1) (ty σ))
  have t₁ : ty' σ = insert (k σ + 1) (ty σ) := Function.update_self _ _ _
  have t₂ : ∀ σ', σ' ≠ σ → ty' σ' = ty σ' := fun σ' h => Function.update_of_ne h _ _
  obtain ⟨A', rel⟩ := GlobalTheory.T.adapted_substep_closure E H Dw _ _ _ _ _ _ _ _ A σ (k σ) r D hj hk Sb Cl ty' hSb hr gap t₁ t₂
  have down : ∀ (K : Type) [Field K] (w : Sp K ⟶ Cl.Z') (u : Vecs Dw (Y Z.i).t K), A'.FlagAt w u →
      A₀.FlagAt (w ≫ Cl.f) u := fun K _ w u hu => by
    obtain ⟨a, φ, -, hfr, -⟩ := id hu
    rw [← Category.assoc] at hfr
    obtain ⟨U, rfl⟩ := exists_up fun σ i => (hfr.1 σ i).1
    exact (hA K _ _).1 ((rel K w U).1 hu).1
  have geo' : Geo (Y Z.i) (Cl.f ≫ π) :=
    ⟨by rw [Category.assoc]; exact Cl.proj, Cl.normal, by rw [Category.assoc]; exact Cl.flat, A'.cover ▸ by
      rw [A'.cover, Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp, ← A.cover, ← Cl.carrier_eq]
      exact Cl.dense⟩
  have s₂' : ∀ σ', ty' σ' ⊆ Finset.range (Dw.mult σ' + 1) := fun σ' => by
    by_cases e : σ' = σ
    · subst e
      rw [t₁]
      exact Finset.insert_subset (Finset.mem_range.2 (by omega)) (s₂ _)
    · rw [t₂ σ' e]; exact s₂ σ'
  refine ⟨Cl.Z', Cl.f ≫ π, ty', A', Cl.f ≫ f, geo', by rw [Category.assoc, hf], fun σ' => ?_, s₂', fun σ' => ?_,
    fun σ' => ?_, fun K _ w u hu => ?_, fun Z'' hd hg => ?_⟩
  · by_cases e : σ' = σ
    · subst e
      rw [t₁]
      exact (s₁ _).trans (Finset.subset_insert _ _)
    · rw [t₂ σ' e]; exact s₁ σ'
  · by_cases e : σ' = σ
    · subst e
      rw [t₁, h₁, Finset.range_add_one]
      exact Finset.insert_subset_insert _ (s₃ _)
    · rw [t₂ σ' e, h₂ σ' e]; exact s₃ σ'
  · by_cases e : σ' = σ
    · subst e
      rw [h₁]
      exact GlobalTheory.T.adapted_linear_pullback E H Dw _ _ _ _ _ _ _ _ A σ' (k σ') D hk _ Cl.f Cl.L ty' A' rel
    · rw [h₂ σ' e]
      exact GlobalTheory.T.atlas_pullback_preserves_step E H Dw _ _ _ _ _ _ _ _ A₀ σ' (k σ') _ Cl.f ty' A' down (int σ')
  · rw [← Category.assoc]
    exact fl K _ u (down K w u hu)
  · obtain ⟨g, hg'⟩ := mn Z'' hd hg
    obtain ⟨g₀, hc, -⟩ := hg
    have hg'' : MapsTo Z'' A g := fun K _ w hw => by
      obtain ⟨τ, mu, u, h1, h2, h3, h4⟩ := hg' K w hw
      exact ⟨τ, mu, u, h1, h2, h3, (hA K _ _).2 h4⟩
    exact GlobalTheory.T.atlas_model_comparison E H Dw Xo p W Y i₀ Z.i _ _ ty' A' Z'' hp hW geo' hc.2.1 (fun σ' => hd.1 σ' ▸ s₂' σ')
      (GlobalTheory.T.adapted_closure_local_system E H Dw Xo p W Y i₀ Z.i X π ty A σ (k σ) r D hk Sb Cl ty' A' Z'' g rel hd hg'')
end GlobalTheory.DRFlag
