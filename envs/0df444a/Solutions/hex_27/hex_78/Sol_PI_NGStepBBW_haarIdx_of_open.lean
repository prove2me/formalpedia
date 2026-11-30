-- Prove2me | solution 1 for PI.NGStepBBW.haarIdx_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:00:31.631307+00:00
-- url     : https://prove2.me/submissions/8e99396b-e5b5-406c-8acd-977d41b9392b

import Definitions.hex_d5.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_IsOpenLocO
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
import Theorems.hex_3d.hex_d2.Thm_PI_NGStepBBW_measure_mul_relIndex_le
import Theorems.hex_16.hex_14.Thm_PI_NGStepBBW_R_eq_O_of_none
import Theorems.hex_0d.hex_82.Thm_PI_NGStepBBW_memO_of_memR_split
import Theorems.hex_e0.hex_7f.Thm_PI_NGStepBBW_qmul_memR
import Theorems.hex_c1.hex_67.Thm_PI_NGStepBBW_isOpen_R_split
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_e0.hex_da.Thm_PI_NGStepBBW_lattice_index_modulus_le
import Theorems.hex_cd.hex_f5.Thm_PI_NGStepBBW_lattice_membership_ring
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open scoped Classical
open ValuativeRel MeasureTheory
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
namespace PI.NGStepBBW
theorem _root_.solution (hO : LocOOpen) : HaarIdx := by
  intro F _ _ _ E _ _ _ _ M hOK δ hδ
  have := hOK.loc
  have := hOK.borel
  have := hOK.haar.haar
  haveI := M.L.top
  haveI : ContinuousAdd E := IsModuleTopology.toContinuousAdd F E
  set n := Nat.card (M.L.O ⧸ Ideal.span {toO M δ}) with hn
  have hδF : (δ : F) ≠ 0 := fun h0 => hδ (Subtype.ext h0)
  set d : E := algebraMap F E (δ : F) with hd
  set d' : E := algebraMap F E (δ : F)⁻¹ with hd'
  have hdd' : d * d' = 1 := by rw [hd, hd', ← map_mul, mul_inv_cancel₀ hδF, map_one]
  have hd'd : d' * d = 1 := by rw [mul_comm, hdd']
  have hdR : d ∈ M.R := lattice_membership_ring F E M hOK δ
  have hdO : d ∈ M.L.O := (toO M δ).2
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp
  by_cases hu : IsUnit δ
  · have hI : Ideal.span {toO M δ} = ⊤ := Ideal.span_singleton_eq_top.2 (hu.map (toO M))
    have h1 : n = 1 := by
      rw [hn, hI]
      exact Nat.card_eq_one_iff_unique.2 ⟨Submodule.Quotient.subsingleton_iff.2 rfl, ⟨0⟩⟩
    rw [h1, Nat.cast_one, mul_one]
    exact lattice_index_modulus_le F E M hOK d hdR
  let Oa : AddSubgroup E := M.L.O.toAddSubgroup
  let Ra : AddSubgroup E := M.R.toAddSubgroup
  let ψ : E →+ E := AddMonoidHom.mulLeft d
  have hψ : Function.Injective ψ := fun x y hxy => by
    have : d' * (d * x) = d' * (d * y) := congrArg (d' * ·) hxy
    rwa [← mul_assoc, ← mul_assoc, hd'd, one_mul, one_mul] at this
  have hRO : Ra ≤ Oa := by
    intro x hx
    cases h : M.split with
    | none =>
      have hx' : x ∈ M.R := hx
      rw [R_eq_O_of_none h] at hx'
      exact hx'
    | some g => exact memO_of_memR_split h hx
  have hRR : Ra.map ψ ≤ Ra := by
    rintro _ ⟨y, hy, rfl⟩
    exact M.R.mul_mem hdR hy
  have hOO : Oa.map ψ ≤ Oa := by
    rintro _ ⟨y, hy, rfl⟩
    exact M.L.O.mul_mem hdO hy
  have hRmO : Ra.map ψ ≤ Oa.map ψ := AddSubgroup.map_mono hRO
  have e1 := AddSubgroup.relIndex_mul_relIndex _ _ _ hRmO hOO
  have e2 := AddSubgroup.relIndex_mul_relIndex _ _ _ hRR hRO
  have e3 := AddSubgroup.relIndex_map_map_of_injective Ra Oa hψ
  let ι : M.L.O →+ E := M.L.O.subtype.toAddMonoidHom
  have hIeq : (Ideal.span {toO M δ}).toAddSubgroup = (Oa.map ψ).comap ι := by
    ext x
    simp only [Submodule.mem_toAddSubgroup, AddSubgroup.mem_comap, AddSubgroup.mem_map]
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, by simp [ψ, ι, d, mul_comm]⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨⟨y, hy⟩, Subtype.ext (by simpa [ψ, ι, d, mul_comm] using hyx)⟩
  have htop : (⊤ : AddSubgroup M.L.O).map ι = Oa := by
    ext x
    simp [ι, Oa]
  have hn' : n = (Oa.map ψ).relIndex Oa := by
    have : n = ((Ideal.span {toO M δ}).toAddSubgroup).index := rfl
    rw [this, hIeq, ← AddSubgroup.relIndex_top_right, AddSubgroup.relIndex_comap, htop]
  have ha : Ra.relIndex Oa ≠ 0 := by
    cases h : M.split with
    | none =>
      have : Ra = Oa := by
        ext x
        show x ∈ M.R ↔ x ∈ M.L.O
        rw [R_eq_O_of_none h]
      rw [this, AddSubgroup.relIndex_self]
      exact one_ne_zero
    | some g =>
      have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer g.q).1 g.q_irr
      have hmem : δ ∈ IsLocalRing.maximalIdeal 𝒪[F] :=
        (IsLocalRing.mem_maximalIdeal δ).2 (mem_nonunits_iff.2 hu)
      rw [hmax, Ideal.mem_span_singleton'] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hle : Oa.map ψ ≤ Ra := by
        rintro _ ⟨y, hy, rfl⟩
        have : ψ y = algebraMap F E (g.q : F) * (algebraMap F E (c : F) * y) := by
          simp only [ψ, AddMonoidHom.coe_mulLeft, d, ← hc, MulMemClass.coe_mul, map_mul]
          ring
        rw [this]
        exact qmul_memR h (M.L.O.mul_mem (toO M c).2 hy)
      have hdvd := AddSubgroup.relIndex_dvd_of_le_left Oa hle
      rw [← hn'] at hdvd
      intro h0
      rw [h0, zero_dvd_iff] at hdvd
      omega
  have hm : (Ra.map ψ).relIndex Ra = n := by
    have hpos' : 0 < Ra.relIndex Oa := Nat.pos_of_ne_zero ha
    rw [e3] at e1
    rw [hn']
    have : Ra.relIndex Oa * (Oa.map ψ).relIndex Oa = Ra.relIndex Oa * (Ra.map ψ).relIndex Ra := by
      rw [e1, ← e2, mul_comm]
    exact (Nat.eq_of_mul_eq_mul_left hpos' this).symm
  have hset : ((Ra.map ψ : AddSubgroup E) : Set E) = (fun y => d' * y) ⁻¹' (M.R : Set E) := by
    ext x
    simp only [AddSubgroup.coe_map, Set.mem_image, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : d' * ψ y = y := by simp [ψ, ← mul_assoc, hd'd]
      rw [this]; exact hy
    · intro hx
      exact ⟨d' * x, hx, by simp [ψ, ← mul_assoc, hdd']⟩
  have hRopen : IsOpen (M.R : Set E) := by
    cases h : M.split with
    | none => rw [R_eq_O_of_none h]; exact hO F E M.L
    | some g => exact isOpen_R_split h
  have hcont : Continuous (fun y : E => d' * y) := by
    have : (fun y : E => d' * y) = fun y => ((δ : F)⁻¹) • y := by
      funext y; rw [Algebra.smul_def]
    rw [this]
    exact continuous_const_smul _
  have hmeasS : MeasurableSet ((Ra.map ψ : AddSubgroup E) : Set E) := by
    rw [hset]; exact (hRopen.preimage hcont).measurableSet
  have key := measure_mul_relIndex_le M.mu hRR hmeasS
  rw [hm] at key
  have hvol : M.mu (Ra : Set E) = 1 := hOK.haar.volR
  rw [hvol] at key
  have himg : (fun y => d * y) '' (M.R : Set E) = ((Ra.map ψ : AddSubgroup E) : Set E) := by
    simp [ψ, Ra]
  unfold Model.modK
  rw [himg]
  have := ENNReal.toReal_mono ENNReal.one_ne_top key
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at this
end PI.NGStepBBW
