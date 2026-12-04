-- Prove2me | solution 1 for GlobalTheory.UnramAdm.ext_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:15:18.502911+00:00
-- url     : https://prove2.me/submissions/443893ff-72a7-4a78-b0ea-109879d5a5a8

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Theorems.hex_1f.hex_f7.Thm_GlobalTheory_UnramAdm_subquot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f7.hex_e2.Thm_GlobalTheory_AdmClasses_ClosedClass_add
import Theorems.hex_0e.hex_6b.Thm_GlobalTheory_AdmLoc_SameSS_congr
import Theorems.hex_f4.hex_25.Thm_GlobalTheory_AdmLoc_SameSS_prod
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
import Theorems.hex_e9.hex_84.Thm_GlobalTheory_AdmLoc_extRep_apply
import Theorems.hex_64.hex_7c.Thm_GlobalTheory_AdmLoc_twistRep_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
open GlobalTheory GlobalTheory.UnramAdm
open GlobalTheory.AdmClasses
variable {O G : Type} [CommRing O] [Group G]
  {Ad : ∀ (M : Type) [AddCommGroup M] [Module O M], Representation O G M → Prop}
namespace GlobalTheory.UnramAdm
theorem _root_.solution [IsDomain O] [TopologicalSpace G] (h : ClosedClass Ad) {M : Type} [AddCommGroup M] [Module O M]
    (π : Representation O G M) (hπ : ∀ g m, π g m = m) {b c : O} (hb : ∀ m : M, b • m = 0) (hbc : b ∣ c) (hc : c ≠ 0)
    (z : ↥(Z1 π ⊤)) (χ μ : G →* Oˣ) (w : G → O) (hw : ∀ g, (μ g : O) = 1 + c * w g) (ξ : M)
    (hz : ∀ g, (z : G → M) g = w g • ξ) (h1 : Ad _ (twistRep π χ))
    (h2 : Ad _ (scalRep (O ⧸ Ideal.span {c ^ 2}) (χ * 1))) (h3 : Ad _ (scalRep (O ⧸ Ideal.span {c ^ 2}) (χ * μ))) :
    Ad _ (twistRep (extRep π hb z) χ) := by
  let f : (M × O × O) →ₗ[O] (M × (O ⧸ Ideal.span {c ^ 2}) × (O ⧸ Ideal.span {c ^ 2})) :=
    LinearMap.id.prodMap ((Submodule.mkQ _ ∘ₗ (c • LinearMap.fst O O O - LinearMap.snd O O O)).prod
      (Submodule.mkQ _ ∘ₗ LinearMap.snd O O O))
  let q : (M × O × O) →ₗ[O] (M × (O ⧸ Ideal.span {b})) :=
    (LinearMap.id.coprod (LinearMap.toSpanSingleton O M ξ ∘ₗ LinearMap.fst O O O)).prod
      (Submodule.mkQ _ ∘ₗ LinearMap.snd O O O ∘ₗ LinearMap.snd O M _)
  have hf : ∀ x s y, f (x, s, y) = (x, Ideal.Quotient.mk _ (c * s - y), Ideal.Quotient.mk _ y) := fun _ _ _ => rfl
  have hq : ∀ x s y, q (x, s, y) = (x + s • ξ, Ideal.Quotient.mk _ y) := fun _ _ _ => rfl
  refine subquot h _ _ f q ?_ ?_ ?_ (h.prod h1 (h.prod h2 h3))
  · rintro g ⟨x, s, y⟩
    refine ⟨((χ g : O) • x, χ g * (s + y * w g), χ g * μ g * y), ?_, ?_⟩
    · rw [hf, hf]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · change (χ g : O) • x = (χ g : O) • π g x
        rw [hπ]
      · change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (((χ * 1) g : O) * (c * s - y))
        congr 1
        rw [mul_one, hw]
        ring
    · rw [hq, hq, twistRep_apply, extRep_apply, hπ, hz]
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, smul_add, smul_smul, mul_add, add_smul, add_assoc]
      · change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ ((χ g : O) * y)
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, hw]
        exact hbc.trans ⟨χ g * w g * y, by ring⟩
  · rintro ⟨x, s, y⟩ h0
    rw [hf] at h0
    have e1 : x = 0 := congrArg Prod.fst h0
    have e2 := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun p => p.2.1) h0))
    have e3 := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun p => p.2.2) h0))
    have e4 : c * c ∣ c * s := by simpa [sq] using e2.add e3
    obtain ⟨d, hd⟩ := hbc.trans ((mul_dvd_mul_iff_left hc).mp e4)
    rw [hq, e1, hd, mul_smul, hb, add_zero]
    refine Prod.ext rfl (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ?_))
    exact (hbc.trans (dvd_pow_self c two_ne_zero)).trans e3
  · rintro ⟨x, y⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨(x, 0, y), by rw [hq, zero_smul, add_zero]⟩
end GlobalTheory.UnramAdm
