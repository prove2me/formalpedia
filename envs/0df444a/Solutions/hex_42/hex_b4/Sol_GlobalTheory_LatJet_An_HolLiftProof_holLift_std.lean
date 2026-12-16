-- Prove2me | solution 1 for GlobalTheory.LatJet.An.HolLiftProof.holLift_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:42:23.276686+00:00
-- url     : https://prove2.me/submissions/df75a6a3-c9de-4c56-a583-94e7be3b1aec

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_69.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasAlgebraicChartsOfIsStandardSmooth
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOfPiNeZero
import Theorems.hex_4f.hex_91.Thm_GlobalTheory_LatJet_An_HolLiftProof_ker_nil
import Theorems.hex_d5.hex_dd.Thm_GlobalTheory_LatJet_An_HolLiftProof_adjoin_top
import Theorems.hex_d4.hex_0f.Thm_GlobalTheory_LatJet_An_HolLiftProof_analyticAt_eval
import Theorems.hex_40.hex_0c.Thm_GlobalTheory_LatJet_An_HolLiftProof_jet_eval
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_9c.hex_0f.Thm_Formalism_FrobeniusOrbits_Discr_adjoin_top
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_60.hex_a0.Thm_GlobalTheory_AffinePoints_exists_chart_of_etale
import Theorems.hex_0d.hex_9a.Thm_GlobalTheory_AnalyticLineDerivative_analyticAt_eval
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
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
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_5d.hex_11.Thm_GlobalTheory_ThetaRational_analyticAt_eval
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
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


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
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
open scoped Topology
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.LatJet.An.HolLiftProof
open GlobalTheory.AffinePoints
variable {I : Type} [Fintype I] {n : ℕ}
namespace GlobalTheory.LatJet.An.HolLiftProof
theorem _root_.solution (hC : JetCalc) (B : Type) [CommRing B] [Algebra ℂ B] (d : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension d ℂ B] (J : JetRing ℂ I n) (j : B →ₐ[ℂ] J.B) :
    ∃ (U : Set (I → ℂ)) (y : (I → ℂ) → (B →ₐ[ℂ] ℂ)), IsOpen U ∧ 0 ∈ U ∧
      (∀ b, DifferentiableOn ℂ (fun z ↦ y z b) U) ∧ ∀ b, j b = jet J fun z ↦ y z b := by
  classical
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial d ℂ B
  let p : B →ₐ[ℂ] ℂ := (piAlg hC J).comp j
  obtain ⟨e, hp, he, han⟩ := GlobalTheory.AffinePoints.exists_chart_of_etale g hg p
  have hsurj : ∀ c : J.B, ∃ Q : MvPolynomial I ℂ, MvPolynomial.aeval J.t Q = c := fun c ↦ by
    have : c ∈ Algebra.adjoin ℂ (Set.range J.t) := by rw [adjoin_top]; trivial
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose Q hQ using fun k : Fin d ↦ hsurj (j (g (MvPolynomial.X k)))
  let w : (I → ℂ) → Fin d → ℂ := fun z k ↦ MvPolynomial.eval z (Q k)
  have hwan : ∀ x, AnalyticAt ℂ w x := fun x ↦ analyticAt_pi_iff.2 fun k ↦ analyticAt_eval (Q k) x
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun x ↦ (hwan x).continuousAt
  have hw0 : w 0 = e p := by
    funext k
    rw [he, GlobalTheory.AffinePoints.coords_apply]
    show MvPolynomial.eval 0 (Q k) = J.π (j (g (MvPolynomial.X k)))
    rw [← hQ k, ← jet_eval hC J, pi_jet hC J _ (analyticAt_eval _ 0)]
  let U : Set (I → ℂ) := w ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage hwc
  have h0U : (0 : I → ℂ) ∈ U := by
    show w 0 ∈ e.target
    rw [hw0]; exact e.map_source hp
  let y : (I → ℂ) → (B →ₐ[ℂ] ℂ) := fun z ↦ e.symm (w z)
  have hyan : ∀ b, ∀ z ∈ U, AnalyticAt ℂ (fun z ↦ y z b) z := fun b z hz ↦
    (han b (w z) hz).comp (hwan z)
  obtain ⟨-, hmul, hloc, hconst, -⟩ := hC I n J
  let ψ : B →ₐ[ℂ] J.B :=
    { toFun := fun b ↦ jet J fun z ↦ y z b
      map_one' := by
        show (jet J fun z ↦ y z 1) = 1
        rw [show (fun z ↦ y z 1) = fun _ ↦ (1 : ℂ) from funext fun z ↦ map_one _, hconst, map_one]
      map_mul' := fun a b ↦ by
        show (jet J fun z ↦ y z (a * b)) = (jet J fun z ↦ y z a) * jet J fun z ↦ y z b
        rw [show (fun z ↦ y z (a * b)) = (fun z ↦ y z a) * (fun z ↦ y z b) from
          funext fun z ↦ map_mul _ _ _]
        exact (hmul _ _ (hyan a 0 h0U) (hyan b 0 h0U)).1
      map_zero' := by
        show (jet J fun z ↦ y z 0) = 0
        rw [show (fun z ↦ y z 0) = fun _ ↦ (0 : ℂ) from funext fun z ↦ map_zero _, hconst, map_zero]
      map_add' := fun a b ↦ by
        show (jet J fun z ↦ y z (a + b)) = (jet J fun z ↦ y z a) + jet J fun z ↦ y z b
        rw [show (fun z ↦ y z (a + b)) = (fun z ↦ y z a) + (fun z ↦ y z b) from
          funext fun z ↦ map_add _ _ _]
        exact (hmul _ _ (hyan a 0 h0U) (hyan b 0 h0U)).2
      commutes' := fun c ↦ by
        show (jet J fun z ↦ y z (algebraMap ℂ B c)) = algebraMap ℂ J.B c
        rw [show (fun z ↦ y z (algebraMap ℂ B c)) = fun _ ↦ c from
          funext fun z ↦ AlgHom.commutes _ _, hconst] }
  have hψ : ∀ b, ψ b = jet J fun z ↦ y z b := fun b ↦ rfl
  have hcoord : ψ.comp g = j.comp g := by
    apply MvPolynomial.algHom_ext
    intro k
    show (jet J fun z ↦ y z (g (MvPolynomial.X k))) = j (g (MvPolynomial.X k))
    rw [← hQ k, ← jet_eval hC J]
    apply hloc
    filter_upwards [hU.mem_nhds h0U] with z hz
    have := congrFun (e.right_inv hz) k
    rw [he, GlobalTheory.AffinePoints.coords_apply] at this
    exact this
  have hres : ∀ b, J.π (j b) = J.π (ψ b) := fun b ↦ by
    rw [hψ, pi_jet hC J _ (hyan b 0 h0U)]
    show J.π (j b) = e.symm (w 0) b
    rw [hw0, e.left_inv hp]
    rfl
  letI : Algebra (MvPolynomial (Fin d) ℂ) B := g.toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin d) ℂ) B := hg
  letI : Algebra (MvPolynomial (Fin d) ℂ) J.B := (j.comp g).toRingHom.toAlgebra
  let ψ₁ : B →ₐ[MvPolynomial (Fin d) ℂ] J.B := { j.toRingHom with commutes' := fun _ ↦ rfl }
  let ψ₂ : B →ₐ[MvPolynomial (Fin d) ℂ] J.B :=
    { ψ.toRingHom with commutes' := fun q ↦ AlgHom.congr_fun hcoord q }
  have h12 : ψ₁ = ψ₂ := Algebra.FormallyUnramified.ext' J.π (ker_nil I n J) ψ₁ ψ₂ hres
  refine ⟨U, y, hU, h0U, fun b z hz ↦ (hyan b z hz).differentiableAt.differentiableWithinAt, fun b ↦ ?_⟩
  exact AlgHom.congr_fun h12 b
end GlobalTheory.LatJet.An.HolLiftProof
