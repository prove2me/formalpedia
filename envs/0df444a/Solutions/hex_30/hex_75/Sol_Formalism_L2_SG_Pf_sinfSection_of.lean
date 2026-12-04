-- Prove2me | solution 1 for Formalism.L2.SG.Pf.sinfSection_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:06:46.403097+00:00
-- url     : https://prove2.me/submissions/96c1d33f-3f2b-4db3-b33c-f825f4cc8633

import Mathlib
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_a0.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsMulRightInvariantOfLattice
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_b6.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPfSteps
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Theorems.hex_a7.hex_f9.Thm_Formalism_L2_SG_Pf_Sinf_isClosed_ninfU
import Theorems.hex_17.hex_2d.Thm_Formalism_L2_SG_Pf_Sinf_conj_ninf
import Theorems.hex_42.hex_c8.Thm_Formalism_L2_SG_Pf_Sinf_levi
import Theorems.hex_8b.hex_75.Thm_Formalism_L2_SG_Pf_Sinf_muN_compact
import Theorems.hex_67.hex_8b.Thm_Formalism_L2_SG_Pf_Sinf_muN_right
import Theorems.hex_13.hex_2c.Thm_P2M_Formalism_L2_SG_Pf_Sinf_sinf_mul__0e5938b36417
import Theorems.hex_27.hex_02.Thm_P2M_Formalism_L2_SG_Pf_Sinf_sinf_inv__c708ce5b059d
import Theorems.hex_b5.hex_81.Thm_P2M_Formalism_L2_SG_Pf_Sinf_sinf_one__8c74b034dd2d
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_19.hex_49.Thm_Formalism_L2_SG_Pf_ae_NH
import Theorems.hex_55.hex_c0.Thm_Formalism_L2_SG_Pf_hFinite_holds
import Theorems.hex_8f.hex_39.Thm_Formalism_L2_SG_Pf_hinf_compact
import Theorems.hex_bc.hex_b0.Thm_Formalism_L2_SG_Pf_ninf_sinf
import Theorems.hex_54.hex_99.Thm_Formalism_L2_SG_WuDecayPf_isClosed_sinfU
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_41.hex_66.Thm_Formalism_MainNotions_BridgeLemma_LocGen_inv
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
open MeasureTheory Measure NumberField Topology Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped ENNReal Pointwise
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Sinf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hNO : NOCocompact X u) : SinfSection X u := by
  intro C hC
  classical
  have : SigmaFinite (X.muN u) := (X.muN_haar u).1
  have : SigmaFinite (X.muH u) := (X.muH_haar u).1
  have hSc : IsClosed (X.SinfU u) := WuDecayPf.isClosed_sinfU X u
  set C' := C ∩ X.SinfU u with hC'def
  have hC' : IsCompact C' := hC.inter_right hSc
  obtain ⟨V, hVc, hV1⟩ := exists_compact_mem_nhds (1 : X.B.I.Ginf)
  have hUo : IsOpen (interior V) := isOpen_interior
  have hU1 : (1 : X.B.I.Ginf) ∈ interior V := mem_interior_iff_mem_nhds.2 hV1
  have hUV : interior V ⊆ V := interior_subset

  obtain ⟨T, hTc, hTcov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun g : X.B.I.Ginf => {y | y * g⁻¹ ∈ interior V}) (fun g => hUo.preimage (continuous_mul_const g⁻¹))
  have hall : ∀ x : X.B.I.Ginf, x ∈ ⋃ g ∈ T, {y : X.B.I.Ginf | y * g⁻¹ ∈ interior V} := by
    intro x
    rw [hTcov]
    exact Set.mem_iUnion.2 ⟨x, by simpa using hU1⟩
  have hTne : T.Nonempty := by
    obtain ⟨g, hg, -⟩ := Set.mem_iUnion₂.1 (hall 1)
    exact ⟨g, hg⟩
  obtain ⟨g, hg⟩ := hTc.exists_eq_range hTne
  have hcov : ∀ x : X.B.I.Ginf, ∃ i, x * (g i)⁻¹ ∈ interior V := by
    intro x
    obtain ⟨y, hyT, hy⟩ := Set.mem_iUnion₂.1 (hall x)
    rw [hg] at hyT
    obtain ⟨i, rfl⟩ := hyT
    exact ⟨i, hy⟩

  set W : ℕ → Set X.B.I.Ginf := fun i => {y | y * (g i)⁻¹ ∈ interior V} with hWdef
  set O : ℕ → Set X.B.I.Ginf := fun i => {y | ∃ s ∈ X.SinfU u, s * y ∈ W i} with hOdef
  set P : ℕ → Set X.B.I.Ginf := fun i => {y | ∃ c ∈ C', c⁻¹ * y ∈ W i} with hPdef
  set A : Set X.B.I.Ginf := ⋃ i, (P i \ ⋃ j, ⋃ (_ : j < i), O j) with hAdef
  have hWo : ∀ i, IsOpen (W i) := fun i => hUo.preimage (continuous_mul_const _)
  have hOo : ∀ i, IsOpen (O i) := by
    intro i
    have e : O i = ⋃ s ∈ X.SinfU u, (fun y => s * y) ⁻¹' W i := by
      ext y; simp [hOdef]
    rw [e]; exact isOpen_biUnion fun s _ => (hWo i).preimage (continuous_const_mul s)
  have hPo : ∀ i, IsOpen (P i) := by
    intro i
    have e : P i = ⋃ c ∈ C', (fun y => c⁻¹ * y) ⁻¹' W i := by
      ext y; simp [hPdef]
    rw [e]; exact isOpen_biUnion fun c _ => (hWo i).preimage (continuous_const_mul c⁻¹)
  have hAm : MeasurableSet A :=
    MeasurableSet.iUnion fun i => (hPo i).measurableSet.diff
      (isOpen_iUnion fun j => isOpen_iUnion fun _ => hOo j).measurableSet

  have hOinv : ∀ j (y s : X.B.I.Ginf), s ∈ X.SinfU u → s * y ∈ O j → y ∈ O j := by
    rintro j y s hs ⟨s', hs', h⟩
    exact ⟨s' * s, sinf_mul' X u hs' hs, by simpa [mul_assoc] using h⟩

  have hkey : ∀ x, ∃ i, ∃ t ∈ X.SinfU u, t * x ∈ W i ∧ ∀ j < i, x ∉ O j := by
    intro x
    have hex : ∃ i, x ∈ O i := by
      obtain ⟨i, hi⟩ := hcov x
      exact ⟨i, 1, sinf_one' X u, by simpa [hWdef] using hi⟩
    obtain ⟨t, ht, htx⟩ := Nat.find_spec hex
    exact ⟨Nat.find hex, t, ht, htx, fun j hj => Nat.find_min hex hj⟩

  set KN : Set X.B.I.Ginf := (C' * V * V⁻¹ * (Hinf X u : Set X.B.I.Ginf)) ∩ X.NinfU u with hKNdef
  have hKN : IsCompact KN :=
    (((hC'.mul hVc).mul hVc.inv).mul (hinf_compact X u)).inter_right (isClosed_ninfU X u)
  have hKNm : MeasurableSet KN := hKN.isClosed.measurableSet
  have hHae : ∀ᵐ h ∂(X.muH u), h ∈ (Hinf X u : Set X.B.I.Ginf) :=
    ae_iff.2 (show (X.muH u) ((Hinf X u : Set X.B.I.Ginf))ᶜ = 0 from (X.muH_haar u).2.2.1)
  refine ⟨A.indicator 1, X.muN u KN * X.muH u Set.univ, measurable_one.indicator hAm, fun x => ?_,
    ENNReal.mul_lt_top (muN_compact X u hKN) (hFinite_holds X u), fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  ·
    obtain ⟨i, t, ht, htx, hmin⟩ := hkey x
    obtain ⟨ht', hht, nt, hnt, rfl⟩ := levi X u ht
    have hpt : ∀ n ∈ X.NinfU u, ∀ h ∈ (Hinf X u : Set X.B.I.Ginf),
        A.indicator 1 (n * h * x) ≤ KN.indicator (1 : X.B.I.Ginf → ℝ≥0∞) (n * (h * nt⁻¹ * h⁻¹)) := by
      intro n hn h hh
      by_cases hA : n * h * x ∈ A
      · obtain ⟨j, ⟨c, ⟨hcC, hcS⟩, hcw⟩, hnot⟩ := Set.mem_iUnion.1 hA
        have hnhS : n * h ∈ X.SinfU u := sinf_mul' X u (ninf_sinf X u hn) (hinf_le_sinf X u h hh)
        have hxj : x ∈ O j := ⟨c⁻¹ * (n * h), sinf_mul' X u (sinf_inv' X u hcS) hnhS, by
          simpa [mul_assoc] using hcw⟩
        have hij : i ≤ j := by
          by_contra hlt
          exact hmin j (not_le.1 hlt) hxj
        have hji : j = i := by
          by_contra hne
          have hlt : i < j := lt_of_le_of_ne hij (Ne.symm hne)
          apply hnot
          refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hlt, ?_⟩⟩
          refine ⟨ht' * nt * (n * h)⁻¹, sinf_mul' X u ht (sinf_inv' X u hnhS), ?_⟩
          have e : ht' * nt * (n * h)⁻¹ * (n * h * x) = ht' * nt * x := by group
          rw [e]; exact htx
        subst hji
        have hu1 : c⁻¹ * (n * h * x) * (g j)⁻¹ ∈ interior V := hcw
        have hu2 : ht' * nt * x * (g j)⁻¹ ∈ interior V := htx
        have hmem : n * (h * nt⁻¹ * h⁻¹) ∈ KN := by
          refine ⟨?_, ?_⟩
          · have e : n * (h * nt⁻¹ * h⁻¹) = c * (c⁻¹ * (n * h * x) * (g j)⁻¹) *
                (ht' * nt * x * (g j)⁻¹)⁻¹ * (ht' * h⁻¹) := by group
            rw [e]
            exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul ⟨hcC, hcS⟩ (hUV hu1))
              (Set.inv_mem_inv.2 (hUV hu2))) ((Hinf X u).mul_mem hht ((Hinf X u).inv_mem hh))
          · exact (NinfSub X.eR (X.zR u)).mul_mem hn
              (conj_ninf X u hh ((NinfSub X.eR (X.zR u)).inv_mem hnt))
        simp [Set.indicator, hA, hmem]
      · simp [Set.indicator, hA]
    have hFm : Measurable fun p : X.B.I.Ginf × X.B.I.Ginf =>
        KN.indicator (1 : X.B.I.Ginf → ℝ≥0∞) (p.1 * (p.2 * nt⁻¹ * p.2⁻¹)) :=
      (measurable_one.indicator hKNm).comp
        (measurable_fst.mul ((measurable_snd.mul_const _).mul measurable_snd.inv))
    calc ∫⁻ p, A.indicator 1 (p.1 * p.2 * x) ∂((X.muN u).prod (X.muH u))
        ≤ ∫⁻ p, KN.indicator (1 : X.B.I.Ginf → ℝ≥0∞) (p.1 * (p.2 * nt⁻¹ * p.2⁻¹))
            ∂((X.muN u).prod (X.muH u)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_NH X u] with p hp
          exact hpt p.1 hp.1 p.2 hp.2
      _ = ∫⁻ h, ∫⁻ n, KN.indicator (1 : X.B.I.Ginf → ℝ≥0∞) (n * (h * nt⁻¹ * h⁻¹)) ∂(X.muN u) ∂(X.muH u) :=
          lintegral_prod_symm _ hFm.aemeasurable
      _ ≤ ∫⁻ _h, X.muN u KN ∂(X.muH u) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hHae] with h hh
          have hm : h * nt⁻¹ * h⁻¹ ∈ X.NinfU u :=
            conj_ninf X u hh ((NinfSub X.eR (X.zR u)).inv_mem hnt)
          rw [← lintegral_map (measurable_one.indicator hKNm) (measurable_mul_const _),
            muN_right X u hNO _ hm, lintegral_indicator_one hKNm]
      _ = X.muN u KN * X.muH u Set.univ := lintegral_const _
  ·
    obtain ⟨i, t, ht, htx, hmin⟩ := hkey x
    refine ⟨t, ht, fun c hcC hcS => ?_⟩
    have hmem : c * t * x ∈ A := by
      refine Set.mem_iUnion.2 ⟨i, ⟨c, ⟨hcC, hcS⟩, ?_⟩, ?_⟩
      · have e : c⁻¹ * (c * t * x) = t * x := by group
        rw [e]; exact htx
      · simp only [Set.mem_iUnion, not_exists]
        intro j hj hO
        exact hmin j hj (hOinv j x (c * t) (sinf_mul' X u hcS ht) (by simpa [mul_assoc] using hO))
    simp [Set.indicator, hmem]
end Formalism.L2.SG.Pf
