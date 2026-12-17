-- Prove2me | solution 1 for GlobalTheory.UPoinc.TwCompare.exists_generic_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:25:24.23964+00:00
-- url     : https://prove2.me/submissions/921569ff-e259-4e70-b18d-27d8c7cf7df1

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_01.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsFrameTwoLevels
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionValuesCoordsOperatorPermute
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_b4.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaValueEqRootMulThetaOperatorValue
import Theorems.hex_63.hex_22.Thm_GlobalTheory_UPoinc_TwCompare_exists_frames
import Theorems.hex_fc.hex_4c.Thm_GlobalTheory_UPoinc_TwCompare_isValueAt_act
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_75.hex_6f.Thm_GlobalTheory_FrameFinite_exists_frames
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_9e.hex_c7.Thm_GlobalTheory_FrameMove_val_powFrame
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_93.hex_f8.Thm_GlobalTheory_PeriodOnto_exists_frames
import Theorems.hex_d5.hex_d5.Thm_GlobalTheory_PreUnifLocal_IsQuotIso_isGen
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_SymLiftOdd_symLift_unique
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_f1.hex_0b.Thm_GlobalTheory_ThetaCompare_pt_mulT
import Theorems.hex_f1.hex_d8.Thm_GlobalTheory_ThetaCompare_pt_translT
import Theorems.hex_37.hex_ba.Thm_GlobalTheory_ThetaCoord_sv_of_isValueAt
import Theorems.hex_88.hex_b9.Thm_GlobalTheory_ThetaGeom_genThrough_pow
import Theorems.hex_76.hex_c6.Thm_GlobalTheory_ThetaGeom_norm_move
import Theorems.hex_73.hex_ab.Thm_GlobalTheory_ThetaGeom_val_powFrame
import Theorems.hex_e5.hex_04.Thm_GlobalTheory_ThetaPtExist_exists_isTwistPull
import Theorems.hex_f4.hex_29.Thm_GlobalTheory_ThetaPtMove_exists_secRel
import Theorems.hex_ba.hex_91.Thm_GlobalTheory_ThetaPtMove_isTwistPull_move
import Theorems.hex_28.hex_85.Thm_GlobalTheory_ThetaPtMove_isValueAt_move
import Theorems.hex_38.hex_39.Thm_GlobalTheory_ThetaPtMove_psi_pow
import Theorems.hex_bd.hex_b8.Thm_GlobalTheory_ThetaPtMove_sv_of_isValueAt
import Theorems.hex_d9.hex_b7.Thm_GlobalTheory_ThetaPtMove_symLift_move
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_00.hex_f2.Thm_GlobalTheory_UT_CoefBasic_pt_eq
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_24.hex_b2.Thm_GlobalTheory_UT_NonVan_val_powFrame
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_00.hex_fd.Thm_GlobalTheory_UT_PullMul_val_powFrame
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_UU_Transl_exists_frames
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_VVRank_exists_isTwistPull
import Theorems.hex_17.hex_e7.Thm_GlobalTheory_VVRank_sv_of_isTwistPull
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_a9.hex_ad.Thm_GlobalTheory_WeightGen_pt_eq
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_01.hex_e2.Thm_GlobalTheory_ZH_spMap_appTop_fn
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_66.hex_5b.Thm_P2M_GlobalTheory_ThetaPtMove_exists_genThrough__63f4702df31d
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.TwCompare
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam
namespace GlobalTheory.UPoinc.TwCompare
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} (ρ : S.Real)
    {P₀ : PolAV (Sp Ω)} {a : P₀.A.left ⟶ ρ.P.A.left} (hp : IsGrpPullback P₀.A ρ.P.A (spMap S.R.val.toRingHom) a)
    (lb : LBIso P₀.L (ρ.P.L.pull a)) {X : S.Gam → (baseOver (Sp Ω) ⟶ P₀.A)}
    (hX : ∀ b, (X b).left ≫ a = spMap S.R.val.toRingHom ≫ (ρ.pt b).left) (hpow : ∀ (n : ℕ) b, X (n • b) = X b ^ n) :
    ∃ (rig : LB.Gen (P₀.L.pull (eSec P₀.A)))
      (τ : ∀ b, LB.Gen (LB.LinComb P₀.L (Y := (baseOver (Sp Ω)).left) (K := Fin 1) (fun _ => (X b).left) (fun _ => 1)))
      (θ : LB.Sec (LPow P₀.A P₀.L 1 (baseOver (Sp Ω))))
      (α : LB.Gen (LB.LinComb P₀.L (K := Fin 2)
        ![(snd (baseOver (Sp Ω)) P₀.A).left, (snd (baseOver (Sp Ω)) P₀.A ^ (ρ.n ^ ρ.k)).left] ![(S.N : ℤ), -1])),
      α.IsGen ∧ (∀ b, IsTorsFrame P₀ rig (S.r * S.N) (X b) (τ b)) ∧
      (∀ b, IsValueAt P₀.A P₀.L 1 θ (X b) (τ b) (fn (S.th b))) ∧
      LB.Gen.Corr P₀.L _ _ _ _ (LB.pullGen P₀.L _ _ α (ptSecT P₀.A 1).left)
        (rigT P₀.A P₀.L rig (baseOver (Sp Ω)) ((S.N : ℤ) - 1)) ∧
      ∀ (t : S.Gam) (U : ThetaGrp P₀.A P₀.L S.N (baseOver (Sp Ω))), SymLift P₀.A P₀.L S.N S.N (X (S.r • t)) U →
        ∀ (h : S.Gam) (z : (baseOver (Sp Ω)).left) J, Good P₀.L z J →
          (tval U (ptSecT P₀.A (X h)).left z J).val * ((val α (ptSecT P₀.A (X (S.r • t) * X h)).left z J).val *
            VVRank.sv P₀.A θ (ptSecT P₀.A ((X (S.r • t) * X h) ^ (ρ.n ^ ρ.k))).left z J) =
          gs (𝟙 _) z ⊤ (fn (∑ j, algebraMap o Ω (S.ρ t j ρ.i₀) * S.ev h j)) * (val (τ h) (𝟙 _) z J ^ S.N).val := by
  obtain ⟨w, hw⟩ := lb
  have hL₀ := ρ.P.isLB
  have hL₁ := P₀.isLB
  have := P₀.isAb.comm
  let g : (baseOver (Sp Ω)).left ⟶ (baseOver (Sp S.R)).left := spMap S.R.val.toRingHom
  have hg : g ≫ (baseOver (Sp S.R)).hom = (baseOver (Sp Ω)).hom ≫ spMap S.R.val.toRingHom :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  obtain ⟨rig, τ, vrig, hτ, vτ⟩ := exists_frames hp hw (T := baseOver (Sp S.R)) (g := g) ρ.rig_gen hX ρ.fr_tors
  obtain ⟨θ, hθ⟩ := exists_secRel hp g hg hw hL₀ hL₁ ρ.th₁
  obtain ⟨s, hs⟩ := exists_secRel hp g hg hw hL₀ hL₁ (ρ.s ρ.i₀)
  obtain ⟨α, hα, vα⟩ := exists_genThrough₂ hp g hg hw hL₀ hL₁ (psi_pow hp g hg (ρ.n ^ ρ.k)) ρ.α ρ.α_gen
  have h₁ : IsTwistPull P₀.A P₀.L (mulT P₀.A _ (ρ.n ^ ρ.k)) (snd _ P₀.A ^ (ρ.n ^ ρ.k)) (lift_snd _ _) S.N 1 α θ s :=
    isTwistPull_move hp g hg hL₀ hL₁ (psi_pow hp g hg (ρ.n ^ ρ.k)) hα vα hθ hs ρ.s_zero
  refine ⟨rig, τ, θ, α, hα, hτ, fun b => ?_, ThetaGeom.norm_move hp g hg hL₀ hL₁ vrig vα ρ.α_norm,
    fun t U hU h z J hJ => ?_⟩
  · have q := isValueAt_move hp g hg hL₀ hL₁ (hX b).symm (vτ b) hθ (ρ.th_val b)
    rw [spMap_appTop_fn] at q
    exact q
  · have hN : X (S.r • t) ^ S.N = 1 := by
      rw [hpow, ← pow_mul]
      exact (hτ t).1
    have hodd : Odd S.N := by rw [ρ.N_eq]; exact ρ.n_odd.pow.pow
    obtain ⟨U₂, hU₂, hU'⟩ := symLift_move hp g hg hw hL₀ hL₁ (hX (S.r • t)).symm hN (ρ.U_sym t)
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ, IsActOf ρ.P.A ρ.P.L (S.N : ℤ) (ρ.U t) (ρ.s ρ.i₀) σ :=
      VVRank.exists_isTwistPull ρ.P.A hL₀ (ρ.U t).isGen _
    obtain ⟨σ, hσ⟩ := exists_secRel hp g hg hw hL₀ hL₁ σ₀
    have q := isValueAt_move hp g hg hL₀ hL₁ (hX h).symm (ThetaGeom.genThrough_pow g (vτ h) S.N) hσ
      (isValueAt_act ρ t h hσ₀)
    rw [spMap_appTop_fn, map_sum] at q
    have q' := sv_of_isValueAt q (𝟙 _) z hJ
    have b₀ := VVRank.sv_of_isTwistPull P₀.A (hU' _ _ _ _ hs hσ hσ₀) (ptSecT P₀.A (X h)).left z hJ
    have b₁ := VVRank.sv_of_isTwistPull P₀.A h₁ (ptSecT P₀.A (X (S.r • t) * X h)).left z hJ
    rw [ThetaCompare.pt_mulT] at b₁
    rw [ThetaCompare.pt_translT, congrArg (fun q => ptSecT P₀.A (q * X h)) hU₂.pt_eq, b₁] at b₀
    rw [Category.id_comp, ThetaGeom.val_powFrame, zpow_natCast, b₀] at q'
    have u : tval U (ptSecT P₀.A (X h)).left z J = tval U₂ (ptSecT P₀.A (X h)).left z J :=
      val_corr hJ (SymLiftOdd.symLift_unique GlobalTheory.abelianSchemeLaws_all.1.globalFns P₀.isAb hL₁ hodd U U₂ hU hU₂) _
    rw [u]
    exact q'
end GlobalTheory.UPoinc.TwCompare
