-- Prove2me | solution 1 for Formalism.MainNotions.N.K.ShaT.coc_NS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:47:42.396626+00:00
-- url     : https://prove2.me/submissions/ced52e3f-a806-4588-abd7-78166fa74405

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_81.hex_6e.Def_Formalism_AdmissibleDesigns_CocZeroOfUnr
import Theorems.hex_d4.hex_24.Thm_Formalism_MainNotions_N_K_ShaT_coc_one
import Theorems.hex_d9.hex_4e.Thm_Formalism_MainNotions_N_K_ShaT_coc_conj
import Theorems.hex_1b.hex_68.Thm_Formalism_MainNotions_N_K_ShaT_qzE_NS
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_46.hex_e3.Thm_ReciprocityTheory_Gal_conj_mem_Ine_smul
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver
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
attribute [local simp] Formalism.NG.epsMap_apply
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
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN Pointwise
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (e : ℕ)
namespace Formalism.MainNotions.N.K.ShaT
theorem _root_.solution (c : coZ1s (qzE i e)) (hc : IsLocallyConstant (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)))
    (h : ∀ v ∉ SS i, ∀ g ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) g = 0) :
    ∀ n ∈ NS D.nd.Om (SS i), (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) n = 0 := by
  have hNSn : (NS D.nd.Om (SS i)).Normal := inferInstance
  let K : Subgroup (GE D.nd) :=
    { carrier := {n | n ∈ NS D.nd.Om (SS i) ∧ (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) n = 0}
      one_mem' := ⟨(NS D.nd.Om (SS i)).one_mem, coc_one (qzE i e) c⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨(NS D.nd.Om (SS i)).mul_mem ha hb, ?_⟩
        rw [c.2 a b, ha', hb', map_zero, add_zero]
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨(NS D.nd.Om (SS i)).inv_mem ha, ?_⟩
        have h3 := c.2 a a⁻¹
        rw [mul_inv_cancel, coc_one (qzE i e) c, ha', zero_add, qzE_NS i e ha] at h3
        exact h3.symm }
  have hK : K.Normal := ⟨fun n hn σ => ⟨hNSn.conj_mem n hn.1 σ, by
    rw [coc_conj (qzE i e) c σ n (qzE_NS i e hn.1), hn.2, map_zero]⟩⟩
  have hgen : (⋃ v ∈ (SS i)ᶜ, ⋃ A ∈ {A : ValuationSubring D.nd.Om | IsPlaceOver A v}, Inertia (F := D.host.E) A) ⊆
      (K : Set (GE D.nd)) := by
    intro σ hσ
    have hNS : σ ∈ NS D.nd.Om (SS i) := Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hσ)
    refine ⟨hNS, ?_⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hσ
    obtain ⟨v, hv, A, hA, hσA⟩ := hσ
    obtain ⟨τ, hτ⟩ := exists_smul_eq_of_isPlaceOver (D.nd.plOm.2 v) hA
    have h1 : τ⁻¹ * σ * τ⁻¹⁻¹ ∈ Ine (F := D.host.E) (τ⁻¹ • A) := conj_mem_Ine_smul (γ := τ⁻¹) hσA
    rw [← hτ, inv_smul_smul, inv_inv] at h1
    have hn : τ⁻¹ * σ * τ ∈ NS D.nd.Om (SS i) := by
      have := hNSn.conj_mem σ hNS τ⁻¹
      simpa using this
    have e1 : σ = τ * (τ⁻¹ * σ * τ) * τ⁻¹ := by group
    rw [e1, coc_conj (qzE i e) c τ _ (qzE_NS i e hn), h v hv _ h1, map_zero]
  have hcl : IsClosed (K : Set (GE D.nd)) := by
    have e2 : (K : Set (GE D.nd)) = (NS D.nd.Om (SS i) : Set (GE D.nd)) ∩ (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) ⁻¹' {0} := rfl
    rw [e2]
    exact (Subgroup.isClosed_topologicalClosure _).inter (hc.isClosed_fiber 0)
  have hle : NS D.nd.Om (SS i) ≤ K :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal hgen) hcl
  exact fun n hn => (hle hn).2
end Formalism.MainNotions.N.K.ShaT
