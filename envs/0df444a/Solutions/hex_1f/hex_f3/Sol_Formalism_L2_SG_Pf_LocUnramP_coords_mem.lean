-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramP.coords_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:32:01.967156+00:00
-- url     : https://prove2.me/submissions/e5d213aa-3c64-41ba-bafd-32083617c47a

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Theorems.hex_f7.hex_32.Thm_Formalism_L2_SG_Pf_LocUnramP_star_eq_conjF
import Theorems.hex_16.hex_fe.Thm_Formalism_L2_SG_Pf_LocUnramP_iotaF_mem
import Theorems.hex_c2.hex_4f.Thm_Formalism_L2_SG_Pf_LocUnramP_iotaF_inv_mem
import Theorems.hex_07.hex_cd.Thm_Formalism_L2_SG_Pf_LocUnramP_iotaF_ne
import Theorems.hex_96.hex_3a.Thm_Formalism_L2_SG_Pf_LocUnramP_iotaE_mem
import Theorems.hex_1d.hex_eb.Thm_Formalism_L2_SG_Pf_LocUnramP_trace_mem
import Theorems.hex_bc.hex_3d.Thm_Formalism_L2_SG_Pf_LocUnramP_om_tr
import Theorems.hex_86.hex_09.Thm_Formalism_L2_SG_Pf_LocUnramP_om_c
import Theorems.hex_7c.hex_3f.Thm_Formalism_L2_SG_Pf_LocUnramP_cj_ne
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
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
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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


section
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
end Formalism.L2.SG.Pf.LocUnramP
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
private theorem isScalarTower_integers_Fp_Ep : IsScalarTower 𝒪[(D.s.atP p).Fp] (D.s.atP p).Fp (D.s.atP p).Ep := by
  first
  | infer_instance
  | exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)
private theorem algebraMap_Fp_Ep_injective : Function.Injective (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep) := by
  haveI : Nontrivial (D.s.atP p).Ep := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    haveI := hn
    have h := (D.s.atP p).rank
    rw [Module.finrank_zero_of_subsingleton] at h
    exact absurd h (by norm_num)
  exact (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep).injective
private theorem mem_integers_of_isIntegral_algebraMap (s : (D.s.atP p).Fp) (hs : IsIntegral 𝒪[(D.s.atP p).Fp] (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep s)) :
    s ∈ 𝒪[(D.s.atP p).Fp] := by
  haveI := isScalarTower_integers_Fp_Ep p
  have h1 : IsIntegral 𝒪[(D.s.atP p).Fp] s := (isIntegral_algebraMap_iff (algebraMap_Fp_Ep_injective p)).1 hs
  first
  | exact (Valuation.integer.integers _).mem_of_integral h1
  | (obtain ⟨t, ht⟩ := (Valuation.integer.integers _).mem_of_integral h1; rw [← ht]; exact t.2)
private theorem algebraMap_mem_O_of_mem_integers (a : (D.s.atP p).Fp) (ha : a ∈ 𝒪[(D.s.atP p).Fp]) :
    algebraMap (D.s.atP p).Fp (D.s.atP p).Ep a ∈ (D.s.atP p).O := by
  haveI := isScalarTower_integers_Fp_Ep p
  rw [(D.s.atP p).O_def]
  have h := isIntegral_algebraMap (R := 𝒪[(D.s.atP p).Fp]) (A := (D.s.atP p).Ep) (x := (⟨a, ha⟩ : 𝒪[(D.s.atP p).Fp]))
  first
  | exact h
  | (rw [IsScalarTower.algebraMap_apply 𝒪[(D.s.atP p).Fp] (D.s.atP p).Fp (D.s.atP p).Ep] at h; exact h)
end Formalism.L2.SG.Pf.LocUnramP
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
section Om
variable (θ : D.host.E) (c tr nm : 𝓞 D.host.F)
end Om
end Formalism.L2.SG.Pf.LocUnramP
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
end Formalism.L2.SG.Pf.LocUnramP
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
end Formalism.L2.SG.Pf.LocUnramP
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
namespace Formalism.L2.SG.Pf.LocUnramP
theorem _root_.solution (θ : D.host.E) (c tr nm : 𝓞 D.host.F) (hθ : IsIntegral ℤ θ)
    (hc : ((c : D.host.F) : D.host.E) = (θ - D.conjF θ) ^ 2) (hcp : c ∉ p.asIdeal)
    (htr : ((tr : D.host.F) : D.host.E) = θ + D.conjF θ) (hnm : ((nm : D.host.F) : D.host.E) = θ * D.conjF θ)
    (y : (D.s.atP p).Ep) (hy : y ∈ (D.s.atP p).O) (a b : (D.s.atP p).Fp)
    (hab : y = algebraMap (D.s.atP p).Fp (D.s.atP p).Ep a +
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b * (D.s.atP p).ιE θ) :
    a ∈ 𝒪[(D.s.atP p).Fp] ∧ b ∈ 𝒪[(D.s.atP p).Fp] := by
  have hne := cj_ne p θ c hc hcp
  have hω : (D.s.atP p).ιE θ ∈ (D.s.atP p).O := iotaE_mem p θ hθ
  have hT := om_tr p θ tr htr
  have hcc : (D.s.atP p).cj ((D.s.atP p).cj ((D.s.atP p).ιE θ)) = (D.s.atP p).ιE θ := by
    rw [(D.s.atP p).cj_ιE, (D.s.atP p).cj_ιE, ← star_eq_conjF, ← star_eq_conjF, star_star]
  have hTO : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (tr : D.host.F)) ∈ (D.s.atP p).O :=
    algebraMap_mem_O_of_mem_integers p _ (iotaF_mem p tr)
  have hδ : (D.s.atP p).ιE θ - (D.s.atP p).cj ((D.s.atP p).ιE θ) ∈ (D.s.atP p).O := by
    have e : (D.s.atP p).ιE θ - (D.s.atP p).cj ((D.s.atP p).ιE θ) = (D.s.atP p).ιE θ +
        (D.s.atP p).ιE θ - algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (tr : D.host.F)) := by
      linear_combination (-1 : (D.s.atP p).Ep) * hT
    rw [e]
    exact Subring.sub_mem _ (Subring.add_mem _ hω hω) hTO
  obtain ⟨s, hs, hs'⟩ := trace_mem p (y * ((D.s.atP p).ιE θ - (D.s.atP p).cj ((D.s.atP p).ιE θ)))
    (Subring.mul_mem _ hy hδ)
  have key : y * ((D.s.atP p).ιE θ - (D.s.atP p).cj ((D.s.atP p).ιE θ)) +
      (D.s.atP p).cj (y * ((D.s.atP p).ιE θ - (D.s.atP p).cj ((D.s.atP p).ιE θ))) =
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b * ((D.s.atP p).ιE θ - (D.s.atP p).cj ((D.s.atP p).ιE θ)) ^ 2 := by
    simp only [map_mul, map_sub, hcc]
    rw [hab]
    simp only [map_add, map_mul, AlgEquiv.commutes]
    ring
  have hsb : s = b * (D.s.atP p).ιF (c : D.host.F) := by
    apply algebraMap_Fp_Ep_injective p
    rw [← hs', key, om_c p θ c hc, map_mul]
  have hb : b ∈ 𝒪[(D.s.atP p).Fp] := by
    have hne0 := iotaF_ne p c hcp
    have e : b = s * ((D.s.atP p).ιF (c : D.host.F))⁻¹ := by
      rw [hsb, mul_assoc, mul_inv_cancel₀ hne0, mul_one]
    rw [e]
    exact Subring.mul_mem _ hs (iotaF_inv_mem p c hcp)
  refine ⟨?_, hb⟩
  apply mem_integers_of_isIntegral_algebraMap p
  have e : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep a = y - algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b * (D.s.atP p).ιE θ := by
    rw [hab]; ring
  rw [e, ← (D.s.atP p).O_def]
  exact Subring.sub_mem _ hy (Subring.mul_mem _ (algebraMap_mem_O_of_mem_integers p b hb) hω)
end Formalism.L2.SG.Pf.LocUnramP
