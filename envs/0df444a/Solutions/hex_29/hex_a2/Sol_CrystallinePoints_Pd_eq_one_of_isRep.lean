-- Prove2me | solution 1 for CrystallinePoints.Pd.eq_one_of_isRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:45:49.18347+00:00
-- url     : https://prove2.me/submissions/a0ab1354-2c41-4711-aaab-e7baec19bf8b

import Mathlib
import Definitions.hex_35.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineClassMemHodgeFiltrationOfCechRepZero
import Definitions.hex_27.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogChernCocycleContractionInvariantFieldTriviali
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_4e.hex_40.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_EqOneOfIsRep
import Theorems.hex_c8.hex_fd.Thm_CrystallinePoints_Pd_triv_translDiff
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_CechDR_Hyp1_mk_eq_mk
import Theorems.hex_03.hex_88.Thm_GlobalTheory_CechDR_Hyp2_mk_eq_mk
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_bf.hex_d1.Thm_GlobalTheory_Cris_hodgeFiltration_eq_range
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_dd.hex_81.Thm_GlobalTheory_SharpAdjoint_isLB_linComb
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_0b.hex_61.Thm_GlobalTheory_T_exists_section_of_natural_on_algebraPoints_of_cover
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_cf.hex_6b.Thm_GlobalTheory_powGr_mk_eq_mk
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open CrystallinePoints CrystallinePoints.Pd
open GlobalTheory.Points GlobalTheory.CechKS.PrismDlog
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A]
namespace CrystallinePoints.Pd
theorem _root_.solution [IsCommMonObj A] {L : LB A.left} (hL : L.IsLB) (hK : Out.KTriv A L) {v : epsR K ⟶ A}
    (hv : IsTangent v) {J : Type} (V : J → A.left.Opens) (hV : ⨆ j, V j = ⊤) (τ : J → L.ι)
    (hτ : ∀ j, V j ≤ L.U (τ j)) (c : Z1 (O (dp0 K) (A.hom ≫ 𝟙 (Sp K))))
    (hc : IsRep V c fun j j' ↦ dlog L v (τ j) (τ j')) (hF : H1.mk _ c ∈ F1 (A.hom ≫ 𝟙 (Sp K))) : v = 1 := by
  rw [hodgeFiltration_eq_range] at hF
  obtain ⟨ω, hω⟩ := hF
  obtain ⟨g, hg⟩ := H1.mk_eq_mk.1 hω.symm
  obtain ⟨G, h1, h2⟩ := hc
  have hg' : ∀ (P Q : GPt A) (φ : P.Hom Q), GlobalTheory.Cris.ev c φ.triv = g Q.triv - φ.ρ (g P.triv) := fun P Q φ ↦ by
    have e := congrFun (congrFun (congrFun hg P.triv) Q.triv) φ.triv
    have z : ω.1.1 P.triv Q.triv φ.triv = 0 := ω.2 φ.triv rfl rfl
    have key : ∀ x y t : Q.B, x = y - t → t = 0 → y = x := fun x y t a b ↦ by rw [a, b, sub_zero]
    exact key _ _ _ e z
  have ex : ∀ j, ∃ n : Γ(A.left, V j), ∀ P : GPt A, P.In (V j) → G j P - g P.triv = valR P.x _ n := fun j ↦ by
    obtain ⟨n, hn⟩ := GlobalTheory.T.exists_section_of_natural_on_algebraPoints_of_cover K _ (A.hom ≫ 𝟙 (Sp K)) Unit (fun _ ↦ V j) (V j) (fun _ ↦ le_rfl)
      (le_iSup (fun _ : Unit ↦ V j) ()) (fun P ↦ G j P - g P.triv) fun _ P Q φ hP ↦ by
        have a := h1 j P Q φ hP
        rw [hg'] at a
        have key : ∀ x y z t : Q.B, x - y = z - t → z - x = t - y := fun x y z t h ↦ by linear_combination -h
        exact (key _ _ _ _ a).trans (map_sub φ.ρ _ _).symm
    exact ⟨n, hn ()⟩
  choose n hn using ex
  have ht := triv_translDiff hL hv V hV τ hτ n fun j j' P hj hj' ↦ by
    rw [← hn j P hj, ← hn j' P hj', sub_sub_sub_cancel_right]
    exact h2 j j' P hj hj'
  have hD : (Out.translDiff A L v).IsLB := LB.isLB_linComb hL _ _
  refine hK (DualNumber K) _ v fun p ↦ ⟨⊤, trivial, (cls_eq_zero_iff (pull_isLB hD _)).1 ?_⟩
  rw [cls_pull hD, (cls_eq_zero_iff hD).2 ht, map_zero]
end CrystallinePoints.Pd
