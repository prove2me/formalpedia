-- Prove2me | solution 1 for GlobalTheory.Heat.DlogIndep.eq_one_of_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:01:21.220487+00:00
-- url     : https://prove2.me/submissions/4c1b1331-94bf-4d33-aab4-671b0d1ed0dd

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_72.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AwayToAwayRightEqOfComp
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_a1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CommGroupCoboundaryRelationIdentity
import Definitions.hex_e2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveSpMapFst
import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_93.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDerivativesCoboundaryCoeffsMemMaximalIdeal
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d0.hex_72.Thm_GlobalTheory_AlgTower_exists_alg
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_0b.hex_eb.Thm_GlobalTheory_FormalValue_valR_spMap
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_66.hex_51.Thm_GlobalTheory_Specialise_Specializes_valR_eq
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_fb.hex_7a.Thm_GlobalTheory_TangentCob_exists_alg
import Theorems.hex_01.hex_11.Thm_GlobalTheory_TangentCob_exists_isGen
import Theorems.hex_ef.hex_27.Thm_GlobalTheory_TangentCob_top_le_stalk_iff
import Theorems.hex_f8.hex_02.Thm_GlobalTheory_TangentCob_valR_stalk
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_TowerAlg_exists_alg
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_17.hex_f5.Thm_GlobalTheory_WtTower_exists_alg
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_bc.hex_ff.Thm_GlobalTheory_ZH_CrdCalc_valR_spMap
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_21.hex_4a.Thm_GlobalTheory_ZH_SeriesAtPoint_exists_isGen
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Heat GlobalTheory.Heat.DlogIndep
open GlobalTheory.ZH.CrdCalc (valR_res valR_spMap valR_eq valHom)
open ReciprocityTheory.ChartRestriction.G.Chart (sp)
open TrivSqZeroExt (inl inr)
open GlobalTheory.TangentCob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib GlobalTheory.AddCurve
namespace GlobalTheory.Heat.DlogIndep
theorem _root_.solution {k : Type} [CommRing k] {B : Over (Sp k)} [GrpObj B] {L : LB B.left}
    (hL : L.IsLB) (hK : KTriv B L) {D : Type} [CommRing D] [Algebra k D] (e : D) (he : e * e = 0)
    (x0 : algOver k D ⟶ B) (H : ∀ j, Γ(B.left, L.U j))
    (hx : ∀ (S : Type) [CommRing S] [Algebra k S] (φ : D →ₐ[k] S) (y : algOver k S ⟶ B) (U : B.left.Opens),
      ⊤ ≤ y.left ⁻¹ᵁ U → ⊤ ≤ ((algOverHom φ ≫ x0) * y).left ⁻¹ᵁ U)
    (h : ∀ (S : Type) [CommRing S] [Algebra k S] (φ : D →ₐ[k] S) (y : algOver k S ⟶ B) (j j' : L.ι),
      ⊤ ≤ y.left ⁻¹ᵁ L.U j → ⊤ ≤ y.left ⁻¹ᵁ L.U j' →
        valR (A := S) ((algOverHom φ ≫ x0) * y).left (L.U j ⊓ L.U j') (L.g j j').val =
          valR (A := S) y.left (L.U j ⊓ L.U j') (L.g j j').val *
            (1 + φ e * (valR (A := S) y.left (L.U j) (H j) - valR (A := S) y.left (L.U j') (H j')))) : x0 = 1 := by
  let T : Over (Sp k) := algOver k D
  let m : T ⊗ B ⟶ B := (fst T B ≫ x0) * snd T B
  let e0 : Γ(Sp D, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom e
  have he0 : e0 * e0 = 0 := (map_mul _ _ _).symm.trans ((congrArg _ he).trans (map_zero _))
  have pt : ∀ z : (T ⊗ B).left, ∃ (_ : Algebra k ((T ⊗ B).left.presheaf.stalk z))
      (φ : D →ₐ[k] (T ⊗ B).left.presheaf.stalk z) (y : algOver k ((T ⊗ B).left.presheaf.stalk z) ⟶ B),
      y.left = (T ⊗ B).left.fromSpecStalk z ≫ (snd T B).left ∧
      ((algOverHom φ ≫ x0) * y).left = (T ⊗ B).left.fromSpecStalk z ≫ m.left ∧
      φ e = gs (𝟙 _) z ⊤ (((fst T B).left.app ⊤).hom e0) := by
    intro z
    obtain ⟨i, φ, r, hr, hφ, hd⟩ := exists_alg (B := B) D (S := (T ⊗ B).left.presheaf.stalk z)
      ((T ⊗ B).left.fromSpecStalk z)
    refine ⟨i, φ, r ≫ snd T B, congrArg (· ≫ (snd T B).left) hr, ?_, ?_⟩
    · have : (algOverHom φ ≫ x0) * (r ≫ snd T B) = r ≫ m := by
        rw [← hφ, Category.assoc]
        exact (MonObj.comp_mul _ _ _).symm
      exact (congrArg (·.left) this).trans (congrArg (· ≫ m.left) hr)
    · exact (hd _).trans ((valR_stalk (fst T B).left z ⊤ trivial e0).trans
        (gs_pull (𝟙 _) (fst T B).left z ⊤ trivial e0).symm)
  have hmp : ∀ (z : (T ⊗ B).left) (U : B.left.Opens), (snd T B).left z ∈ U → m.left z ∈ U := by
    intro z U hz
    obtain ⟨_, φ, y, h1, h2, -⟩ := pt z
    have := hx _ φ y U (by rw [h1]; exact (top_le_stalk_iff _ z U).2 hz)
    rw [h2] at this
    exact (top_le_stalk_iff _ z U).1 this
  obtain ⟨c, hc⟩ := exists_isGen L hL m.left (snd T B).left (((fst T B).left.app ⊤).hom e0)
    ((map_mul _ _ _).symm.trans ((congrArg _ he0).trans (map_zero _))) H hmp (fun z j j' hj hj' => by
      obtain ⟨_, φ, y, h1, h2, h3⟩ := pt z
      have := h _ φ y j j' (by rw [h1]; exact (top_le_stalk_iff _ z _).2 hj)
        (by rw [h1]; exact (top_le_stalk_iff _ z _).2 hj')
      rw [h1, h2, h3] at this
      rw [← valR_stalk _ z _ hj, ← valR_stalk _ z _ hj', ← valR_stalk _ z (L.U j ⊓ L.U j') ⟨hj, hj'⟩,
        ← valR_stalk _ z (L.U j ⊓ L.U j') ⟨hmp z _ hj, hmp z _ hj'⟩]
      exact this)
  exact hK D _ x0 fun _ => ⟨⊤, trivial,
    gen_chartPull (ReciprocityTheory.ChartRestriction.G.Geo.Tor.chartPullPull (translDiff B L x0) _ _ rfl) c hc⟩
end GlobalTheory.Heat.DlogIndep
