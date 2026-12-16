-- Prove2me | solution 1 for GlobalTheory.ThetaQuasiFinite.finite_of_hasTh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:54:46.686603+00:00
-- url     : https://prove2.me/submissions/e7bc6fde-32f6-4146-8302-b0a2641eb572

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ad.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteFibrePoints
import Definitions.hex_d4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectPullbackLevelPowerCalculus
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomLift
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIffEighthPowerPullback
import Definitions.hex_ea.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerShapeDependsOnlyOnMatrices
import Definitions.hex_8d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointDeterminesShapeComplex
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BijectiveTensorOmegaStd
import Definitions.hex_1d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsCycAway
import Theorems.hex_03.hex_40.Thm_GlobalTheory_ThetaQuasiFinite_sRel_zero_of_siegPB
import Theorems.hex_0d.hex_99.Thm_GlobalTheory_ThetaQuasiFinite_finite_of_fibre
import Theorems.hex_da.hex_15.Thm_GlobalTheory_ThetaQuasiFinite_exists_shape
import Theorems.hex_d6.hex_1d.Thm_GlobalTheory_ThetaQuasiFinite_tMap_of_hasTh
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_ThetaQuasiFinite_exists_act
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_08.hex_14.Thm_GlobalTheory_EndCalc_exists_act
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_83.hex_02.Thm_GlobalTheory_PELPeriod_exists_act
import Theorems.hex_06.hex_32.Thm_GlobalTheory_PeriodPoint_exists_act
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_b8.hex_a1.Thm_GlobalTheory_SharpPull_sharp_pull
import Theorems.hex_2f.hex_f2.Thm_GlobalTheory_SiegLevCalc_sRel_comp
import Theorems.hex_ab.hex_38.Thm_GlobalTheory_SiegLevCalc_sRel_principal
import Theorems.hex_1b.hex_5b.Thm_GlobalTheory_ThetaAct_exists_act
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_fb.hex_78.Thm_GlobalTheory_ThetaSysOfObj_exists_act
import Theorems.hex_2e.hex_49.Thm_GlobalTheory_ToSplit_exists_act
import Theorems.hex_f4.hex_56.Thm_GlobalTheory_TorsionExt_exists_act
import Theorems.hex_88.hex_40.Thm_GlobalTheory_WtBundle_exists_act
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_97.hex_e4.Thm_GlobalTheory_hasTh_iff_of_tmap
import Theorems.hex_bb.hex_71.Thm_GlobalTheory_tObj_pull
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_51.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_T0_PrimeAvoidanceFibre_finite_of_fibre
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.SiegLev
noncomputable section
open GlobalTheory GlobalTheory.ThetaQuasiFinite
open GlobalTheory.SiegLevCalc
namespace GlobalTheory.ThetaQuasiFinite
theorem _root_.solution (h g ℓ : ℕ) (hℓ : ℓ.Prime) (ho : Odd ℓ) {W : Matrix (Fin 8) (Fin 8) ℤ}
    (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin h ⊕ Fin h → ℤ))) (hW : IsE8 W) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (n : ℕ), 1 ≤ n → ∀ (o o' : Type) [CommRing o] [CommRing o'] (ζ : o) (F : SFam h n ζ)
      (b : TBase o' ((ℓ ^ j) ^ 2)) (S : Scheme.{0}) (s : S ⟶ Sp o') (q : S ⟶ F.X)
      (c : SiegPre h ((ℓ ^ j) ^ 2) (b.ζ : o') s) (J : Type) (a : J → Matrix (Fin 8) (Fin 8) ℤ)
      (t : TObj g ((ℓ ^ j) ^ 2) J b s), SRel c F.univ 0 0 q → IsSharp W a bas t c →
      ∀ (K : Type) [Field K] [IsAlgClosed K] (x₀ : Sp K ⟶ Sp o) (s₀ : Sp K ⟶ Sp o') (v : Ix g ((ℓ ^ j) ^ 2) → K),
        Set.Finite {y : Sp K ⟶ F.X | y ≫ F.s = x₀ ∧ ∃ y' : Sp K ⟶ S, y' ≫ s = s₀ ∧ y' ≫ q = y ∧ t.HasTh y' v} := by
  obtain ⟨hL, hL2⟩ := abelianSchemeLaws_all
  obtain ⟨Mat, κ, hsh⟩ := exists_shape hL hW (fun uv : Fin 8 × Fin 8 => Matrix.single uv.1 uv.2 (1 : ℤ)) bas
  obtain ⟨j₀, hj₀⟩ := tMap_of_hasTh hL hL2 (Fin 8 × Fin 8) Mat κ ℓ hℓ ho
  refine ⟨j₀, fun j hj n hn o o' _ _ ζ F b S s q c J a t₁ hq H₁ K _ _ x₀ s₀ v => ?_⟩
  have hk : (ℓ ^ j) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hℓ.ne_zero)
  have hc : c.Principal := sRel_principal hq F.princ
  obtain ⟨t, H, hth⟩ := exists_act H₁
  have he : ∀ u v : Fin 8, ∃ j : Fin 8 × Fin 8, Matrix.single j.1 j.2 (1 : ℤ) = Matrix.single u v 1 :=
    fun u v => ⟨(u, v), rfl⟩
  have fib : ∀ y' : Sp K ⟶ S, y' ≫ s = s₀ → t₁.HasTh y' v →
      ∃ (c' : SiegPre h ((ℓ ^ j) ^ 2) (b.ζ : o') s₀) (t' : TObj g ((ℓ ^ j) ^ 2) (Fin 8 × Fin 8) b s₀), c'.Principal ∧
        IsSharp W (fun uv => Matrix.single uv.1 uv.2 1) bas t' c' ∧ t'.HasTh (𝟙 _) v ∧
        SRel c' F.univ 0 0 (y' ≫ q) := fun y' hy hv => by
    obtain ⟨t', ht'⟩ := tObj_pull o' g _ _ b _ _ s s₀ y' t hy
    obtain ⟨c', hc', H'⟩ := SharpPull.sharp_pull h g _ W _ _ bas o' b _ _ s s₀ y' t t' c hy ht' hc H
    refine ⟨c', t', hc', H', (hasTh_iff_of_tmap o' g _ _ b _ _ t _ _ t' y' K _ v ht').2 ?_,
      sRel_comp hq (sRel_zero_of_siegPB (PowerPullback.backward hL.globalFns hW hc hc' H H' he ht'))⟩
    rw [Category.id_comp]
    exact hth K y' v hv
  rcases Set.eq_empty_or_nonempty
    {y : Sp K ⟶ F.X | y ≫ F.s = x₀ ∧ ∃ y' : Sp K ⟶ S, y' ≫ s = s₀ ∧ y' ≫ q = y ∧ t₁.HasTh y' v} with h0 | h0
  · rw [h0]
    exact Set.finite_empty
  obtain ⟨_, -, y₀, hy₀, -, hv₀⟩ := h0
  obtain ⟨c₀, t₀, hc₀, H₀, hth₀, -⟩ := fib y₀ hy₀ hv₀
  refine (finite_of_fibre hn F K x₀ c₀).subset ?_
  rintro _ ⟨hx, y', hy', rfl, hv'⟩
  obtain ⟨c', t', hc', H', hth', hr⟩ := fib y' hy' hv'
  have m := hj₀ j hj o' b K s₀ t' t₀ v (hsh _ hk o' b _ _ c' t' hc' H') (hsh _ hk o' b _ _ c₀ t₀ hc₀ H₀) hth' hth₀
  have := sRel_comp hr (sRel_zero_of_siegPB (PowerPullback.backward hL.globalFns hW hc' hc₀ H' H₀ he m))
  exact ⟨hx, by rwa [Category.id_comp] at this⟩
end GlobalTheory.ThetaQuasiFinite
