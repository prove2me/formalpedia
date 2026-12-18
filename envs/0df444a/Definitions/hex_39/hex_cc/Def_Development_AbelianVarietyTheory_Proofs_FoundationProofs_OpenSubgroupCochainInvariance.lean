-- Prove2me | Definitions.hex_39.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OpenSubgroupCochainInvariance
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_OpenSubgroupCochainInvariance
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T11:40:05.080763+00:00
-- url     : https://prove2.me/theorems/39cc07d0-0200-548d-9564-42f1c2ccaf8b
-- title:
--   Open Subgroup Cochain Invariance
-- statement:
--   Definitions and structural lemmas for Open Subgroup Cochain Invariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OpenSubgroupCochainInvariance.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_56.hex_99.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_refl
import Theorems.hex_cc.hex_4d.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_symm
import Theorems.hex_85.hex_19.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_trans
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one
import Theorems.hex_b4.hex_66.Thm_Formalism_L2_SG_Pf_NcVal_TrW_mul_mem
import Theorems.hex_03.hex_e1.Thm_Formalism_L2_SG_Pf_NcVal_TrW_one_mem
import Theorems.hex_41.hex_26.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_mul_mem
import Theorems.hex_c5.hex_be.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_one_mem
import Theorems.hex_c5.hex_01.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_norm_mul
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_c0.hex_00.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_cg_refl
import Theorems.hex_48.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_cg_symm
import Theorems.hex_89.hex_b3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_cg_trans
import Theorems.hex_c7.hex_f3.Thm_Formalism_MainNotions_PairMembershipBlocks_val_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_7f.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_LatDictZ_Z5_inv_mem__9e66ed3d663d
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_02.hex_f7.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_MG_val_mul
import Theorems.hex_fe.hex_c6.Thm_PI_ScRefExists_ApP_inv_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_14.hex_0f.Thm_WlocSk_Grp_inv_mem
import Theorems.hex_ef.hex_df.Thm_WlocSk_Grp_mul_mem
import Theorems.hex_c0.hex_26.Thm_WlocSk_Grp_one_mem
import Theorems.hex_e4.hex_f1.Thm_WlocSk_HM_Grp_val_mul
import Theorems.hex_cd.hex_93.Thm_WlocSk_HM_Grp_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one


set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open Filter Topology
noncomputable section
namespace GlobalTheory.Ord2.OpenInv
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
theorem cg_trans {n : ℕ} {a b c : Qbar l} (h1 : Cg n a b) (h2 : Cg n b c) : Cg n a c := by
  unfold Cg at *
  calc ‖a - c‖ = ‖(a - b) + (b - c)‖ := by rw [sub_add_sub_cancel]
    _ ≤ max ‖a - b‖ ‖b - c‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ _ := max_le h1 h2
theorem cg_symm {n : ℕ} {a b : Qbar l} (h1 : Cg n a b) : Cg n b a := by
  unfold Cg at *
  rwa [norm_sub_rev]
theorem cg_refl {n : ℕ} (a : Qbar l) : Cg n a a := by
  unfold Cg
  rw [sub_self, norm_zero]
  exact norm_nonneg _
theorem eps_eq_algebraMap_cycZ (s : G ℚ Ω) :
    eps l s = algebraMap ℚ_[l] (Qbar l) ((ReciprocityTheory.Gal.cycZ ℚ Ω l s : ℤ_[l]) : ℚ_[l]) := by
  unfold eps cycBar
  rfl
theorem norm_eps_le (s : G ℚ Ω) : ‖eps l s‖ ≤ 1 := by
  rw [eps_eq_algebraMap_cycZ]
  unfold Qbar
  rw [PadicAlgCl.norm_extends]
  exact (ReciprocityTheory.Gal.cycZ ℚ Ω l s : ℤ_[l]).2
theorem cg_mul_eps {n : ℕ} (s : G ℚ Ω) {a b : Qbar l} (h : Cg n a b) : Cg n (eps l s * a) (eps l s * b) := by
  unfold Cg at *
  rw [← mul_sub, norm_mul]
  calc ‖eps l s‖ * ‖a - b‖ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right (norm_eps_le s) (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h
theorem eps_mul (s t : G ℚ Ω) : eps l (s * t) = eps l s * eps l t := by
  unfold eps
  rw [map_mul, Units.val_mul]
theorem eps_one : eps l (1 : G ℚ Ω) = 1 := by
  unfold eps
  rw [map_one, Units.val_one]
def invSub (n : ℕ) (H : Subgroup (G ℚ Ω)) (ξ : G ℚ Ω → G ℚ Ω → Qbar l) : Subgroup (G ℚ Ω) where
  carrier := {k | k ∈ H ∧ Cg n (eps l k) 1 ∧ ∀ s ∈ H, ∀ t ∈ H, Cg n (ξ (s * k) t) (ξ s t) ∧ Cg n (ξ s (t * k)) (ξ s t)}
  one_mem' := ⟨H.one_mem, by rw [eps_one]; exact cg_refl _, fun s _ t _ => by
    rw [mul_one, mul_one]; exact ⟨cg_refl _, cg_refl _⟩⟩
  mul_mem' := by
    rintro a b ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩
    refine ⟨H.mul_mem ha hb, ?_, fun s hs t ht => ⟨?_, ?_⟩⟩
    · rw [eps_mul]
      have := cg_mul_eps a hb1
      rw [mul_one] at this
      exact cg_trans this ha1
    · rw [← mul_assoc]
      exact cg_trans (hb2 _ (H.mul_mem hs ha) t ht).1 (ha2 s hs t ht).1
    · rw [← mul_assoc]
      exact cg_trans (hb2 s hs _ (H.mul_mem ht ha)).2 (ha2 s hs t ht).2
  inv_mem' := by
    rintro a ⟨ha, ha1, ha2⟩
    refine ⟨H.inv_mem ha, ?_, fun s hs t ht => ⟨?_, ?_⟩⟩
    · have := cg_mul_eps a⁻¹ ha1
      rw [mul_one, ← eps_mul, inv_mul_cancel, eps_one] at this
      exact cg_symm this
    · have := (ha2 _ (H.mul_mem hs (H.inv_mem ha)) t ht).1
      rw [inv_mul_cancel_right] at this
      exact cg_symm this
    · have := (ha2 s hs _ (H.mul_mem ht (H.inv_mem ha))).2
      rw [inv_mul_cancel_right] at this
      exact cg_symm this
end GlobalTheory.Ord2.OpenInv
end


