-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.highestWeight_extraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:27:18.224502+00:00
-- url     : https://prove2.me/submissions/fceaa04d-5c7b-4e4d-9b37-cda49af2bbbd

import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_01.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ConeNorm
import Definitions.hex_fa.hex_78.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARKinv
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_ba.hex_0d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LoweringSpanDiagStable
import Theorems.hex_24.hex_f7.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_highestWeight_smul
import Theorems.hex_8f.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_dot_positiveRootSum
import Theorems.hex_49.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_normSq_nonneg_alt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_cone_norm_dot_nonneg
import Theorems.hex_8e.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_cone_norm_eq_zero
import Theorems.hex_c2.hex_ab.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gc_Ph_empty
import Theorems.hex_72.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gc_isPosNC
import Theorems.hex_c0.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gc_wt_eq
import Theorems.hex_c9.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sIdx_eq
import Theorems.hex_aa.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_signedAction_tensor
import Theorems.hex_a8.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_support_subset_physicalModes
import Theorems.hex_91.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_carU_nsq_add
import Theorems.hex_ca.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_cpT_cmT_isCAR
import Theorems.hex_f6.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_eT_commutesCAR
import Theorems.hex_14.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_eT_isGlRep
import Theorems.hex_ed.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_khw_extract
import Theorems.hex_4b.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_ssh_casimir_eT
import Theorems.hex_c7.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_tcoef_mem
import Theorems.hex_11.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_two_D_sq_khw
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
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hlam : StrictAnti lam)
    {E : Fin n → Fin n → Module.End ℂ M} (hE : IsGlRep E) {V : Submodule ℂ M}
    (hcone : ∀ (μ : Fin n → ℝ) (w : M), w ∈ genSub E V → w ≠ 0 → IsKHWVec ε E μ w →
      Lap.LemK.InRootCone (μ - lowK ε lam))
    (hcas : ∀ v ∈ genSub E V, casimir E v = ((casVal lam : ℝ) : ℂ) • v)
    {y : TensorProduct ℂ M (Fock n)} (hyT : y ∈ tensFock (genSub E V)) (hyP : y ∈ physicalSubspace ε)
    (hyD : (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) y = 0) (hy0 : y ≠ 0) {μ : Fin n → ℝ}
    (hy : IsKHWVec ε (diagE ε (eT E) cpT cmT) μ y) :
    μ = gaW ε lam ∧ tco (sIdx ε) y ≠ 0 ∧ IsKHWVec ε E (lowK ε lam) (tco (sIdx ε) y) := by
  have hfun : (fun a b => TensorProduct.map (E a b) LinearMap.id +
      LinearMap.lTensor M (sgE ε cpFock cmFock a b)) = diagE ε (eT E) cpT cmT := by
    funext a b
    rw [diagE, signedAction_tensor]
    rfl
  have hy' := hy
  rw [← hfun] at hy'
  obtain ⟨s, hs0, hsK⟩ := khw_extract ε hlam hy' hy0
  have hsP : s ⊆ lfPhysModes ε := support_subset_physicalModes hyP hs0
  have hwM : tcoef ((fockBasis n).coord s) y ∈ genSub E V := tcoef_mem hyT _
  have hν := hcone _ _ hwM hs0 hsK
  have hPh : IsPosNC ε (gcPh ε s) := gc_isPosNC ε hsP
  have hwt : fockWt ε s = rhoHol ε - rhoN ε + phSum (gcPh ε s) := gc_wt_eq ε hsP
  have hcasT : casimir (eT (n := n) E) y = ((casVal lam : ℝ) : ℂ) • y := by
    rw [ssh_casimir_eT]
    obtain ⟨x, rfl⟩ := hyT
    have hcomp : casimir E ∘ₗ (genSub E V).subtype = ((casVal lam : ℝ) : ℂ) • (genSub E V).subtype := by
      ext v
      simp [hcas v v.2]
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, hcomp, TensorProduct.map_smul_left,
      LinearMap.smul_apply]
  have hKv : IsKHWVec ε (diagE ε (eT E) cpT cmT) ((μ - rhoHol ε) + rhoHol ε) y := by
    rw [sub_add_cancel]; exact hy
  have h2 := two_D_sq_khw (eT_isGlRep hE) cpT_cmT_isCAR (eT_commutesCAR E) hKv hcasT
  rw [Module.End.mul_apply, hyD, map_zero, smul_zero] at h2
  have hc0 := (smul_eq_zero.mp h2.symm).resolve_right hy0
  have hreal : nsq (μ - rhoHol ε + rhoC ε) = nsq lam := by
    have h3 : nsq (μ - rhoHol ε + rhoC ε) - nsq (rho n) - casVal lam = 0 := by exact_mod_cast hc0
    unfold casVal at h3
    linarith
  have hsplit : μ - rhoHol ε + rhoC ε = lam + ((μ - fockWt ε s - lowK ε lam) + phSum (gcPh ε s)) := by
    rw [hwt]
    funext a
    simp only [lowK, Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsplit, carU_nsq_add, highestWeight_smul, dot_positiveRootSum] at hreal
  have hdb : 0 ≤ dot lam (μ - fockWt ε s - lowK ε lam) := Lap.LemK.cone_norm_dot_nonneg lam _ hlam.antitone hν
  have hdp : 0 ≤ ∑ x ∈ gcPh ε s, (lam x.1 - lam x.2) :=
    sum_nonneg fun x hx => sub_nonneg.2 (hlam.antitone (hPh x hx).1.le)
  have hnn := normSq_nonneg_alt ((μ - fockWt ε s - lowK ε lam) + phSum (gcPh ε s))
  have hPh0 : gcPh ε s = ∅ := by
    by_contra hne
    have : 0 < ∑ x ∈ gcPh ε s, (lam x.1 - lam x.2) :=
      sum_pos (fun x hx => sub_pos.2 (hlam (hPh x hx).1)) (nonempty_iff_ne_empty.2 hne)
    linarith
  have hγ : (μ - fockWt ε s - lowK ε lam) + phSum (gcPh ε s) = 0 :=
    Lap.LemK.cone_norm_eq_zero _ (by linarith)
  have hp0 : phSum (gcPh ε s) = 0 := by rw [hPh0]; simp [phSum]
  rw [hp0, add_zero] at hγ
  rw [hp0, add_zero] at hwt
  have hss : s = sIdx ε := by rw [sIdx_eq]; exact gc_Ph_empty hPh0
  have hμ : μ = gaW ε lam := by
    funext a
    have ha := congrFun hγ a
    have hw := congrFun hwt a
    simp only [gaW, lowK, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at ha hw ⊢
    linarith
  subst hss
  refine ⟨hμ, hs0, ?_⟩
  have hwt2 : μ - fockWt ε (sIdx ε) = lowK ε lam := by
    rw [hwt, hμ]
    funext a
    simp only [gaW, lowK, Pi.add_apply, Pi.sub_apply]
    ring
  rw [← hwt2]
  exact hsK
end ReciprocityTheory.ChartRestriction.DS.TRGap
