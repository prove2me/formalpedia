-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Cls.kk_of_ct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:40:18.800128+00:00
-- url     : https://prove2.me/submissions/905a53d2-d1ec-4348-b522-ec9ebca4c46c

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Theorems.hex_aa.hex_ff.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_reindex
import Theorems.hex_cd.hex_4c.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_BB_eq
import Theorems.hex_a1.hex_40.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_finite_S
import Theorems.hex_c8.hex_8c.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_toMat_det
import Theorems.hex_cc.hex_99.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_isoSet_nonempty
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_fc.hex_a6.Thm_Formalism_FourierDecayAlt_P_A5x5_det_orbZ
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_eb.hex_bf.Thm_Formalism_FourierDecayAlt_P_A5x6_pt_det_isUnit
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_b2.hex_1f.Thm_Formalism_FourierDecayAlt_P_gram_kernel_identity
import Theorems.hex_c7.hex_75.Thm_Formalism_FourierDecayAlt_P_zero_kernel_all_ones
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_9f.hex_4c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_datum_of_OK
import Theorems.hex_47.hex_0b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_det_eq
import Theorems.hex_bf.hex_f8.Thm_Formalism_MainNotions_LocalModelPeriodLattices_exists_mat_of_BB_ne
import Theorems.hex_87.hex_ef.Thm_Formalism_MainNotions_S_Loc_Model_Kk_succ
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexConjugate
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Cls
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.MainNotions.LocalOrbitGerms.Cls
theorem _root_.solution (hCT : InvariantUnipotentMeasuresExist) : KKAll := by
  intro F _ _ _ E _ _ _ _ M hOK n w w'
  have := top_of_OK M hOK
  have hL := datum_of_OK M hOK
  cases n with
  | zero =>
    have hψ : ∀ r ∈ M.R, M.psiR r = 1 := fun r hr => by
      have := (hL.selfDual 1).2 M.R.one_mem r hr
      simpa using this
    have hI : ∀ v : Pt E 0, A5.InGLR M.R (tr v) := fun v =>
      ⟨fun a => (Fin.cast (tr_sum v) a).elim0, fun a => (Fin.cast (tr_sum v) a).elim0⟩
    exact (Formalism.FourierDecayAlt.P.zero_kernel_all_ones E M.R M.psiR hψ (tr w) (tr w')
      (by rw [tr_sum, tr_sum]) (hI w) (hI w')).symm
  | succ m =>
    obtain ⟨μ₁, μ₂, i1, i2, i3, i4, v1, v2, hint⟩ := hCT F E M hOK (m + 1) w
    obtain ⟨μ₁', μ₂', i1', i2', i3', i4', v1', v2', hint'⟩ := hCT F E M hOK (m + 1) w'
    have hdet : IsUnit w.mat.det := by
      rw [det_eq]; exact Formalism.FourierDecayAlt.P.A5x6.pt_det_isUnit (tr w)
    have hfin := finite_S M hOK m w.mat.det hdet
    have hzero : ∀ c ∉ hfin.toFinset, M.BB w c * conj (M.BB w' c) / (M.nAut c : ℂ) = 0 := by
      intro c hc
      have h0 : M.BB w c = 0 := by
        by_contra hne
        exact hc (hfin.mem_toFinset.2 (exists_mat_of_BB_ne M w c hne))
      rw [h0, zero_mul, zero_div]
    rw [Model.Kk_succ, tsum_eq_sum hzero, ← Finset.sum_coe_sort hfin.toFinset]
    have hne : ∀ a b : {c // c ∈ hfin.toFinset}, a ≠ b →
        ¬ ∃ φ : M.Cok (Quotient.out a.1) ≃ₗ[M.R] M.Cok (Quotient.out b.1),
          φ (M.eCls (Quotient.out a.1)) = M.eCls (Quotient.out b.1) ∧
            ∀ c, lamK M (Quotient.out b.1) (φ c) = lamK M (Quotient.out a.1) c := by
      rintro a b hab ⟨φ, he, hl⟩
      apply hab
      have h1 : Nonempty (M.Iso (Quotient.out a.1) (Quotient.out b.1)) := ⟨⟨φ, he, hl⟩⟩
      have h2 := Quotient.sound (s := M.isoSetoid m) h1
      exact Subtype.ext ((Quotient.out_eq a.1).symm.trans (h2.trans (Quotient.out_eq b.1)))
    have hex : ∀ p, IsInt M.R (A5.orbZ (tr w) p) → ∃ a : {c // c ∈ hfin.toFinset},
        (isoSet M.R (A5.orbZ (tr w) p) (M.Cok (Quotient.out a.1)) (M.eCls (Quotient.out a.1))
          (lamK M (Quotient.out a.1))).Nonempty := by
      intro p hp
      have hi := (reindex (tr_sum w) M.R (A5.orbZ (tr w) p) PUnit 0 0).1.2 hp
      have hc : Quotient.mk (M.isoSetoid m) (toMat M _ hi (isUnit_det_sub w p)) ∈ hfin.toFinset := by
        refine hfin.mem_toFinset.2 ⟨_, ?_, rfl⟩
        refine (toMat_det M _ hi _).trans ?_
        rw [Matrix.det_submatrix_equiv_self, det_orbZ, det_eq]
      refine ⟨⟨_, hc⟩, ?_⟩
      obtain ⟨φ⟩ : Nonempty (M.Iso (toMat M _ hi (isUnit_det_sub w p))
          (Quotient.out (Quotient.mk (M.isoSetoid m) (toMat M _ hi (isUnit_det_sub w p))))) :=
        Quotient.exact (s := M.isoSetoid m) (Quotient.out_eq
          (Quotient.mk (M.isoSetoid m) (toMat M _ hi (isUnit_det_sub w p)))).symm
      exact isoSet_nonempty M w p hi _ φ
    have key := Formalism.FourierDecayAlt.P.gram_kernel_identity E M.R M.psiR hL (tr w) (tr w') μ₁ μ₂ μ₁' μ₂'
      v1 v2 v1' v2' {c // c ∈ hfin.toFinset} (fun a => M.Cok (Quotient.out a.1))
      (fun a => M.eCls (Quotient.out a.1)) (fun a => lamK M (Quotient.out a.1)) hne hex
    rw [← key]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [BB_eq M w μ₁ μ₂ hint, BB_eq M w' μ₁' μ₂' hint']
    rfl
end Formalism.MainNotions.LocalOrbitGerms.Cls
