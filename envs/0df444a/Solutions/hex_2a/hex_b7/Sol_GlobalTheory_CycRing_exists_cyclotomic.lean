-- Prove2me | solution 1 for GlobalTheory.CycRing.exists_cyclotomic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:48:25.101126+00:00
-- url     : https://prove2.me/submissions/af8d650e-31f6-4c66-8f7c-843d8d6c6545

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_38.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Theorems.hex_40.hex_35.Thm_GlobalTheory_CycRing_sb_apply
import Theorems.hex_c1.hex_fa.Thm_GlobalTheory_CycRing_sb_X
import Theorems.hex_55.hex_50.Thm_GlobalTheory_CycRing_sb_sb
import Theorems.hex_24.hex_24.Thm_GlobalTheory_CycRing_act_eq
import Theorems.hex_bd.hex_9a.Thm_GlobalTheory_CycRing_emb_X
import Theorems.hex_75.hex_d2.Thm_GlobalTheory_CycRing_emb_X_ne
import Theorems.hex_d5.hex_c6.Thm_GlobalTheory_CycRing_inv_iff
import Theorems.hex_f7.hex_62.Thm_GlobalTheory_CycRing_emb_fr
import Theorems.hex_94.hex_2c.Thm_GlobalTheory_CycRing_fr_ga
import Theorems.hex_2f.hex_36.Thm_GlobalTheory_CycRing_ga_trace
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_16.hex_f0.Thm_GlobalTheory_PsiLemmaCompare_hom_ext
import Theorems.hex_e2.hex_83.Thm_GlobalTheory_PsiLemmaCompare_substHom_coe
import Theorems.hex_08.hex_fb.Thm_GlobalTheory_PsiShiftProof_phi_eq_subst
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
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
open GlobalTheory GlobalTheory.CycRing
open scoped LaurentSeries PowerSeries
open PowerSeries GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare GlobalTheory.PsiShiftProof
namespace GlobalTheory.CycRing
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l], 5 ≤ l →
    ∃ (R : RingPG k l) (ι : k⸨X⸩ →ₐ[k] k⸨X⸩), GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι ∧
      ι (vv k) = ((1 + ∑ᶠ z : {z : ℤ_[l] // z ^ (l - 1) = 1}, GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.onePlusPow k l z.1 : k⟦X⟧) :
        k⸨X⸩) := by
  intro l hl k _ _ _
  obtain ⟨κ, hκ0, hκ⟩ := ga_trace (k := k) (l := l)
  obtain ⟨c, hc⟩ := trace_one (k := k) (l := l)
  let ι := extend (emb k l) emb_X_ne
  have hι : ∀ a : k⟦X⟧, ι (a : k⸨X⸩) = ((emb k l a : k⟦X⟧) : k⸨X⸩) := extend_coe _ _
  have inj : Function.Injective (emb k l) := fun a b h =>
    HahnSeries.ofPowerSeries_injective (ι.toRingHom.injective ((hι a).trans (h ▸ (hι b).symm)))
  let g : k⟦X⟧ →ₐ[k] k⟦X⟧ := sb (X * (1 - κ * X)) (dvd_mul_right _ _)
  have gX : g X = X * (1 - κ * X) := sb_X _ _
  have gne : g X ≠ 0 := by
    rw [gX]
    refine mul_ne_zero X_ne_zero fun h => ?_
    simpa using congrArg constantCoeff h
  have fX : fr k l X = X ^ l := sb_X _ _
  have fne : fr k l X ≠ 0 := fX ▸ pow_ne_zero _ X_ne_zero
  have hg : ∀ a, emb k l (g a) = ga k l (emb k l a) := sb_sb hκ.symm
  have hv : ι (vv k) = ((trace k l 1 : k⟦X⟧) : k⸨X⸩) := by rw [vv_eq_coe_X, hι, emb_X]
  refine ⟨⟨extend (fr k l) fne, extend g gne, fun a => ⟨_, extend_coe _ _ a⟩, fun a => ⟨_, extend_coe _ _ a⟩,
    ⟨1, ?_⟩, ⟨κ, hκ0, ?_⟩, fun x => ?_⟩, ι, ⟨?_, fun a => ⟨_, hι a⟩, fun b => ?_, fun x => ?_,
    fun a b hab => ?_⟩, ?_⟩
  · rw [vv_eq_coe_X, extend_coe, fX]; simp
  · rw [vv_eq_coe_X, extend_coe, gX]; simp
  · refine Inh.algHom_ext (f := (extend (fr k l) fne).comp (extend g gne))
      (g := (extend g gne).comp (extend (fr k l) fne)) (fun a => ?_) x
    simp only [AlgHom.comp_apply, extend_coe]
    congr 1
    apply inj
    rw [emb_fr, hg, hg, emb_fr, fr_ga]
  · obtain ⟨u, hu⟩ : IsUnit (1 + X * c) := by rw [isUnit_iff_constantCoeff]; simp
    exact ⟨u, by rw [hv, hc, hu, map_mul, map_pow, ← vv_eq_coe_X, mul_comm]⟩
  · simp only [act_eq, hι]
    exact (inv_iff b).trans (exists_congr fun a => HahnSeries.ofPowerSeries_injective.eq_iff.symm)
  · have : ι.toRingHom.comp (extend (fr k l) fne).toRingHom = (phiPi k l).comp ι.toRingHom := by
      refine hom_ext fun a => ?_
      change ι (extend (fr k l) fne a) = phiPi k l (ι a)
      rw [extend_coe, hι, hι, phi_eq_subst, substHom_coe, frob_eq, emb_fr, fr, sb_apply]
    exact RingHom.congr_fun this x
  · rw [hι] at hab
    change ι (extend g gne a) = _
    rw [extend_coe, hι, hg, HahnSeries.ofPowerSeries_injective hab, ga, sb_apply, gammaPi]
  · rw [hv, trace, finsum_subtype_eq_finsum_cond (f := fun z => onePlusPow k l z) (fun z => z ^ (l - 1) = 1),
      finsum_cond_eq_sum_of_cond_iff _ (t := mu l) fun _ => mem_mu.symm]
    simp only [one_mul]
end GlobalTheory.CycRing
