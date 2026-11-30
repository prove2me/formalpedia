-- Prove2me | solution 1 for Formalism.IndefR.Fin.emb_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:03:23.089187+00:00
-- url     : https://prove2.me/submissions/f60ca6a6-fa0a-487b-860c-fdf299198acc

import Definitions.hex_f2.hex_e0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemLoc
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option synthInstance.maxHeartbeats 200000
namespace Formalism.IndefR.Fin
theorem _root_.solution (v : HeightOneSpectrum (𝓞 D.host.F)) (b : D.host.E) (t N : D.host.F)
    (ht : algebraMap D.host.F D.host.E t = b + star b) (hN : algebraMap D.host.F D.host.E N = b * star b)
    (hb : star b ≠ b) (r₁ : v.adicCompletion D.host.F)
    (hr : r₁ ^ 2 - (t : v.adicCompletion D.host.F) * r₁ + (N : v.adicCompletion D.host.F) = 0) :
    ∃ ι : D.host.E →ₐ[D.host.F] v.adicCompletion D.host.F, ι b = r₁ ∧ Algebra.adjoin D.host.F {b} = ⊤ := by
  classical
  haveI : NumberField.IsCMField D.host.E := D.host.isCMField_hostE
  have hfix : ∀ x : D.host.E, star x = x → ∃ f : D.host.F, algebraMap D.host.F D.host.E f = x := by
    intro x hx
    have hmem : x ∈ NumberField.maximalRealSubfield D.host.E := by
      rw [NumberField.mem_maximalRealSubfield_iff]
      intro φ
      have h := NumberField.IsCMField.complexEmbedding_complexConj D.host.E φ x
      have hs : (NumberField.IsCMField.complexConj D.host.E) x = x := hx
      rw [hs] at h
      exact h.symm
    exact ⟨⟨x, hmem⟩, rfl⟩
  have hbb : b - star b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  let P : Polynomial D.host.F := X ^ 2 - C t * X + C N
  have hPm : P.Monic := by simp only [P]; monicity!
  have hPd : P.natDegree = 2 := by simp only [P]; compute_degree!
  have hPb : Polynomial.aeval b P = 0 := by
    simp only [P, map_add, map_sub, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, ht, hN]
    ring
  have hint : IsIntegral D.host.F b := ⟨P, hPm, hPb⟩
  have hsb : star b = algebraMap D.host.F D.host.E t - b := by rw [ht]; ring
  have htop : IntermediateField.adjoin D.host.F {b} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨f1, hf1⟩ := hfix (x + star x) (by rw [star_add, star_star, add_comm])
    obtain ⟨f2, hf2⟩ := hfix ((x - star x) / (b - star b)) (by
      rw [star_div₀, star_sub, star_sub, star_star, star_star, ← neg_sub x, ← neg_sub b, neg_div_neg_eq])
    have hxe : x = (algebraMap D.host.F D.host.E f1 + algebraMap D.host.F D.host.E f2 * (b - star b)) / 2 := by
      rw [hf1, hf2]
      field_simp
      ring
    have hbm : b ∈ IntermediateField.adjoin D.host.F {b} := IntermediateField.mem_adjoin_simple_self _ b
    have hsbm : star b ∈ IntermediateField.adjoin D.host.F {b} := by
      rw [hsb]
      exact sub_mem (IntermediateField.algebraMap_mem _ t) hbm
    have h2 : (2 : D.host.E) ∈ IntermediateField.adjoin D.host.F {b} := by
      rw [show (2 : D.host.E) = 1 + 1 by norm_num]
      exact add_mem (one_mem _) (one_mem _)
    rw [hxe]
    exact div_mem (add_mem (IntermediateField.algebraMap_mem _ f1)
      (mul_mem (IntermediateField.algebraMap_mem _ f2) (sub_mem hbm hsbm))) h2
  have hnotF : b ∉ (algebraMap D.host.F D.host.E).range := by
    rintro ⟨f, hf⟩
    obtain ⟨φ⟩ : Nonempty (D.host.E →+* ℂ) := inferInstance
    apply hb
    apply φ.injective
    have h := NumberField.IsCMField.complexEmbedding_complexConj D.host.E φ b
    have h2 := (NumberField.mem_maximalRealSubfield_iff _).mp f.2 φ
    have hs : star b = (NumberField.IsCMField.complexConj D.host.E) b := rfl
    rw [hs, h, ← hf]
    exact h2
  have hmin : minpoly D.host.F b = P := by
    have hdvd : minpoly D.host.F b ∣ P := minpoly.dvd D.host.F b hPb
    have hdeg : 2 ≤ (minpoly D.host.F b).natDegree := by
      have h0 := minpoly.natDegree_pos hint
      have h1 : (minpoly D.host.F b).natDegree ≠ 1 := fun h => hnotF (minpoly.natDegree_eq_one_iff.mp h)
      omega
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hPm hdvd (by omega)).symm
  let pb := IntermediateField.adjoin.powerBasis hint
  have hr' : Polynomial.aeval r₁ (minpoly D.host.F pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, hmin]
    simp only [P, map_add, map_sub, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact hr
  let ι0 := pb.lift r₁ hr'
  refine ⟨ι0.comp ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
    (IntermediateField.topEquiv (F := D.host.F) (E := D.host.E)).symm.toAlgHom), ?_, ?_⟩
  · have hg : ((IntermediateField.equivOfEq htop).symm
        ((IntermediateField.topEquiv (F := D.host.F) (E := D.host.E)).symm b)) = pb.gen := by
      rw [IntermediateField.adjoin.powerBasis_gen]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    erw [hg]
    exact pb.lift_gen r₁ hr'
  · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop, IntermediateField.top_toSubalgebra]
end Formalism.IndefR.Fin
