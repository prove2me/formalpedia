-- Prove2me | solution 1 for GlobalTheory.ConstLat.CramerFrame.exists_rows_max_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:34:42.432401+00:00
-- url     : https://prove2.me/submissions/4bc9d276-2801-44c1-b266-31604701d685

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColMinorEqSupMinors
import Definitions.hex_36.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariant
import Definitions.hex_53.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtPointsOverPrimeBound
import Definitions.hex_be.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFiniteIndex
import Definitions.hex_8c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionRegularFunctionsGoodPrimesStatement
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorBoundsOnChartOpen
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_62.hex_9c.Thm_GlobalTheory_ConstLat_CramerFrame_minorAt_triChange
import Theorems.hex_92.hex_d5.Thm_GlobalTheory_ConstLat_CramerFrame_prod_diag_ne_zero
import Theorems.hex_7e.hex_8b.Thm_GlobalTheory_ConstLat_RelFlag_ne_zero
import Theorems.hex_c0.hex_f9.Thm_GlobalTheory_ConstLat_colMinor_filter_lt_eq_iSup_minorAt
import Theorems.hex_44.hex_24.Thm_GlobalTheory_CoverGlue_mem_range
import Theorems.hex_75.hex_38.Thm_GlobalTheory_CoverNorm_Isom_j_gen_specializes
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_d1.hex_0a.Thm_GlobalTheory_Ex_ThetaDescent_finite_range
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_30.hex_85.Thm_GlobalTheory_HtGen_SplitCover_j_gen_specializes
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_56.hex_96.Thm_GlobalTheory_Mean4O_RootLine_j_gen_specializes
import Theorems.hex_dd.hex_27.Thm_GlobalTheory_NormExt_w_valAt_eq_one
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_06.hex_3f.Thm_GlobalTheory_ProjVar_Var_RegC_exists_nhds
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_84.hex_28.Thm_GlobalTheory_SS_Smoothening_Cov_empty
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_af.hex_4f.Thm_GlobalTheory_T_reduction_regular_functions_good_primes
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_85.hex_8e.Thm_GlobalTheory_TrueGeo_InducedPull_inf_le
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes
import Theorems.hex_bd.hex_14.Thm_GlobalTheory_TwistGen_exists_nhds
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame
namespace GlobalTheory.ConstLat.CramerFrame
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y) (W : Y.X.Opens) (p : ℕ), p.Prime → genericPoint Y.X ∈ W → ∀ {g : ℕ}, 0 < g → ∀ (H : Matrix (Fin (g + g)) (Fin g) V.G.functionField) (d : Y.X → Fin g → Y.Fnˣ) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn), (∀ y, (T y).BlockTriangular id ∧ ∀ i, T y i i = (d y i : Y.Fn)) → ∀ (U₁ : V.X.Opens) (m : ℕ) (f : ∀ k : ℕ, (Fin k → Fin (g + g)) → V.X.functionField), 0 < m → (∀ (k : ℕ) (hk : k ≤ g) (τ : Fin k → Fin (g + g)) (z : V.G), V.j z ∈ U₁ → RegAt (V.j z) (f k τ) ∧ (UnitAt (V.j z) (f k τ) ↔ UnitAt z (minorAt (H * ((T (V.π z)).map V.φ)⁻¹) k hk τ))) → (AtTest V W p fun _ e y z yt => ⊤ ≤ yt ⁻¹ᵁ U₁ → ∀ (k : ℕ) (hk : k ≤ g), 0 < colMinor e.w (valMat V H (T (below y.1)) z) (Finset.univ.filter fun l : Fin g => (l : ℕ) < k) ∧ ∀ τ : Fin k → Fin (g + g), e.w (valAt (z ≫ V.j) (f k τ)) = (e.w (minorAt (valMat V H (T (below y.1)) z) k hk τ) / colMinor e.w (valMat V H (T (below y.1)) z) (Finset.univ.filter fun l : Fin g => (l : ℕ) < k)) ^ m) → ∀ x ∈ U₁, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ (U' : V.X.Opens) (σ : ∀ k : ℕ, Fin k → Fin (g + g)), U' ≤ U₁ ∧ x ∈ U' ∧ (∀ (k : ℕ) (hk : k ≤ g), minorAt H k hk (σ k) ≠ 0) ∧ (∀ z : V.G, V.j z ∈ U' → ∀ (k : ℕ) (hk : k ≤ g), UnitAt z (minorAt (H * ((T (V.π z)).map V.φ)⁻¹) k hk (σ k))) ∧ (AtTest V W p fun _ e y z yt => ⊤ ≤ yt ⁻¹ᵁ U' → ∀ (k : ℕ) (hk : k ≤ g) (τ : Fin k → Fin (g + g)), e.w (minorAt (valMat V H (T (below y.1)) z) k hk τ) ≤ e.w (minorAt (valMat V H (T (below y.1)) z) k hk (σ k))) := by
  intro F _ _ Y V W p hp hW g hg H d T hT U₁ m f hm hreg hval x hx hxp
  have : Nonempty (Fin (g + g)) := ⟨⟨0, by omega⟩⟩
  have key : ∀ k : ℕ, ∃ (s : Fin k → Fin (g + g)) (N : V.X.Opens), x ∈ N ∧ (k ≤ g → ∀ y ∈ N, UnitAt y (f k s)) := by
    intro k
    by_cases hk : k ≤ g
    · obtain ⟨s, hs⟩ := GlobalTheory.T.reduction_regular_functions_good_primes F Y V p hp W hW U₁ (f k) (fun s z hz => (hreg k hk s z hz).1)
        (fun v hv e y hy z yt h1 h2 h3 => by
          obtain ⟨hpos, hw⟩ := hval v hv e y hy z yt h1 h2 h3 k hk
          have hc := colMinor_filter_lt_eq_iSup_minorAt e.w (valMat V H (T (below y.1)) z) k hk
          refine ⟨fun s => ?_, ?_⟩
          · rw [hw]
            refine pow_le_one₀ (div_nonneg (e.w.nonneg _) hpos.le) ((div_le_one hpos).2 ?_)
            rw [hc]
            exact le_ciSup (f := fun τ : Fin k → Fin (g + g) =>
              e.w (minorAt (valMat V H (T (below y.1)) z) k hk τ)) (Set.finite_range _).bddAbove s
          · obtain ⟨s, hs⟩ := exists_eq_ciSup_of_finite (f := fun τ : Fin k → Fin (g + g) =>
              e.w (minorAt (valMat V H (T (below y.1)) z) k hk τ))
            refine ⟨s, ?_⟩
            rw [hw, hs, ← hc, div_self hpos.ne', one_pow]) x hx hxp
      obtain ⟨N, hN, hN'⟩ := hs.exists_nhds
      exact ⟨s, N, hN, fun _ => hN'⟩
    · exact ⟨fun _ => ⟨0, by omega⟩, ⊤, trivial, fun h => absurd h hk⟩
  choose σ N hxN hN using key
  let U' : V.X.Opens := U₁ ⊓ (Finset.range (g + 1)).inf N
  have hle : U' ≤ U₁ := inf_le_left
  have hleN : ∀ k, k ≤ g → U' ≤ N k := fun k hk =>
    inf_le_right.trans (Finset.inf_le (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
  have hxU : x ∈ U' := by
    refine ⟨hx, ?_⟩
    have : ∀ s : Finset ℕ, x ∈ s.inf N := fun s => by
      induction s using Finset.induction_on with
      | empty => trivial
      | insert a s _ ih => rw [Finset.inf_insert]; exact ⟨hxN a, ih⟩
    exact this _
  have ha : ∀ z : V.G, V.j z ∈ U' → ∀ (k : ℕ) (hk : k ≤ g),
      UnitAt z (minorAt (H * ((T (V.π z)).map V.φ)⁻¹) k hk (σ k)) := fun z hz k hk =>
    (hreg k hk (σ k) z (hle hz)).2.1 (hN k hk _ (hleN k hk hz))
  refine ⟨U', σ, hle, hxU, fun k hk => ?_, ha, ?_⟩
  · have hgen : V.j (genericPoint V.G) ∈ U' :=
      ((HtGen.SplitCover.j_gen_specializes V).trans (genericPoint_specializes x)).mem_open U'.isOpen hxU
    have hne := (ha _ hgen k hk).ne_zero
    have hd : ∀ i, ((T (V.π (genericPoint V.G))).map V.φ) i i ≠ 0 := fun i => by
      rw [Matrix.map_apply, (hT _).2 i]
      exact (map_ne_zero V.φ).2 (Units.ne_zero _)
    have htri : ((T (V.π (genericPoint V.G))).map V.φ).BlockTriangular id := fun i j hij => by
      rw [Matrix.map_apply, (hT _).1 hij, map_zero]
    rw [minorAt_triChange H _ htri hd k hk]
    exact mul_ne_zero hne (prod_diag_ne_zero _ hd k hk)
  · intro v hv e y hy z yt h1 h2 h3 k hk τ
    have h3' : ⊤ ≤ yt ⁻¹ᵁ U₁ := fun q hq => hle (h3 hq)
    obtain ⟨hpos, hw⟩ := hval v hv e y hy z yt h1 h2 h3' k hk
    have hc := colMinor_filter_lt_eq_iSup_minorAt e.w (valMat V H (T (below y.1)) z) k hk
    have hcl : yt (IsLocalRing.closedPoint e.O) ∈ U' := h3 trivial
    have h1' := NormExt.w_valAt_eq_one e yt (hN k hk _ (hleN k hk hcl))
    rw [h2, hw, pow_eq_one_iff_of_nonneg (div_nonneg (e.w.nonneg _) hpos.le) hm.ne', div_eq_one_iff_eq hpos.ne'] at h1'
    rw [h1', hc]
    exact le_ciSup (f := fun τ : Fin k → Fin (g + g) =>
      e.w (minorAt (valMat V H (T (below y.1)) z) k hk τ)) (Set.finite_range _).bddAbove τ
end GlobalTheory.ConstLat.CramerFrame
