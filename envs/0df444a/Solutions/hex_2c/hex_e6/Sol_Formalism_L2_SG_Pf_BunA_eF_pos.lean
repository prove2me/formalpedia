-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunA.eF_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:43:39.889152+00:00
-- url     : https://prove2.me/submissions/a43ec48c-8e32-4730-be5d-e405a65b02ab

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_da.hex_2b.Thm_Formalism_L2_SG_Pf_BunA_level_subgroup_one_mem
import Theorems.hex_98.hex_c3.Thm_Formalism_L2_SG_Pf_BunA_level_subgroup_mul_mem
import Theorems.hex_dc.hex_88.Thm_Formalism_L2_SG_Pf_BunA_level_subgroup_inv_mem
import Theorems.hex_5d.hex_b9.Thm_Formalism_L2_SG_Pf_BunA_chi_mul
import Theorems.hex_0c.hex_98.Thm_Formalism_L2_SG_Pf_BunA_chi_inv
import Theorems.hex_69.hex_ca.Thm_Formalism_L2_SG_Pf_BunA_fib_sum_nonneg
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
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
open MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence
open scoped ComplexOrder TensorProduct Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunA
variable (I : AutInst) (g : ℕ) {ψ : I.E ⊗[I.F] Af I.F → ℂ} {r k : ℕ}
  (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
variable {I g e0 f0 z0 bw bwd}
variable (μf : Measure I.Gf)
local notation "𝔢" => eF I g e0 f0 z0 bw bwd μf ψ
variable (h : FrameOK I g e0 f0 z0 bw bwd ψ)
include h
namespace Formalism.L2.SG.Pf.BunA
theorem _root_.solution (hpos : 0 < μf (K2set I g e0 z0 bw)) (hfin : μf (K2set I g e0 z0 bw) < ⊤) :
    I.IsPosType 𝔢 := by
  intro m x c
  let rel : Fin m → Fin m → Prop := fun i j => (x i)⁻¹ * x j ∈ K2set I g e0 z0 bw
  have hrefl : ∀ i, rel i i := fun i => by
    show (x i)⁻¹ * x i ∈ _
    rw [inv_mul_cancel]; exact level_subgroup_one_mem h
  have hsymm : ∀ i j, rel i j → rel j i := fun i j hij => by
    have := level_subgroup_inv_mem h hij
    simpa [rel, mul_inv_rev] using this
  have htrans : ∀ i j l, rel i j → rel j l → rel i l := fun i j l a b => by
    have := level_subgroup_mul_mem h a b
    simpa [rel, mul_assoc] using this
  let ρ : Fin m → Fin m := fun i =>
    (Finset.univ.filter fun j => rel j i).min' ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hrefl i⟩⟩
  have hρ : ∀ i, rel (ρ i) i := fun i => by
    have := Finset.min'_mem (Finset.univ.filter fun j => rel j i) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hrefl i⟩⟩
    exact (Finset.mem_filter.1 this).2
  have hρeq : ∀ i j, rel i j → ρ i = ρ j := by
    intro i j hij
    have hs : (Finset.univ.filter fun l => rel l i) = Finset.univ.filter fun l => rel l j := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun a => htrans _ _ _ a hij, fun a => htrans _ _ _ a (hsymm _ _ hij)⟩
    show Finset.min' _ _ = Finset.min' _ _
    congr 1
  have hrel : ∀ i j, rel i j ↔ ρ i = ρ j := fun i j =>
    ⟨hρeq i j, fun e => htrans _ _ _ (hsymm _ _ (hρ i)) (e ▸ hρ j)⟩
  let kk : Fin m → I.Gf := fun i => (x (ρ i))⁻¹ * x i
  have hkk : ∀ i, kk i ∈ K2set I g e0 z0 bw := hρ
  have hxx : ∀ i j, ρ i = ρ j → (x i)⁻¹ * x j = (kk i)⁻¹ * kk j := by
    intro i j e
    simp only [kk, e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  set V : ℝ := (μf (K2set I g e0 z0 bw)).toReal with hVdef
  let a : Fin m → ℂ := fun i => c i * star (chi2f I ψ g e0 f0 z0 bw bwd (kk i))
  have hterm : ∀ i j, star (c i) * c j * 𝔢 ((x i)⁻¹ * x j) =
      (if ρ i = ρ j then star (a i) * a j else 0) * ((V⁻¹ : ℝ) : ℂ) := by
    intro i j
    by_cases e : ρ i = ρ j
    · have hin : (x i)⁻¹ * x j ∈ K2set I g e0 z0 bw := (hrel i j).2 e
      rw [if_pos e]
      simp only [eF, if_pos hin]
      rw [hxx i j e, chi_mul h (level_subgroup_inv_mem h (hkk i)) (hkk j), chi_inv h (hkk i), ← hVdef]
      simp only [a, star_mul', star_star]
      push_cast
      ring
    · have hin : (x i)⁻¹ * x j ∉ K2set I g e0 z0 bw := fun h' => e ((hrel i j).1 h')
      rw [if_neg e]
      simp only [eF, if_neg hin]
      ring
  simp_rw [hterm, ← Finset.sum_mul]
  refine mul_nonneg (fib_sum_nonneg h ρ a) ?_
  exact Complex.zero_le_real.2 (inv_nonneg.2 ENNReal.toReal_nonneg)
end Formalism.L2.SG.Pf.BunA
