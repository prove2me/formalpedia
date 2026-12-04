-- Prove2me | Definitions.hex_20.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviAlg
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviAlg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T13:06:21.715666+00:00
-- url     : https://prove2.me/theorems/208f03e2-b836-5c66-a740-3761216b9283
-- title:
--   Slab Count Pf Levi Alg
-- statement:
--   Definitions and structural lemmas for Slab Count Pf Levi Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SlabCountPfLeviAlg.lean

import Definitions.hex_b5.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviSteps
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
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
open scoped Classical
namespace Formalism.L2.SG.Pf.SlabCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Full
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace LeviAlg
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u' : D.what₂.Word)
abbrev XS : Submodule D.host.E (VS D).V := Submodule.span D.host.E (Set.range X.eX)
theorem mem_orth' {U : Submodule D.host.E (VS D).V} {v : (VS D).V} :
    v ∈ orth (VS D) U ↔ ∀ y ∈ U, (VS D).hT y v = 0 := by
  simp [orth, Submodule.mem_iInf, LinearMap.mem_ker]
theorem orth_span_iff {T : Set (VS D).V} {v : (VS D).V} :
    v ∈ orth (VS D) (Submodule.span D.host.E T) ↔ ∀ y ∈ T, (VS D).hT y v = 0 := by
  rw [mem_orth']
  refine ⟨fun h y hy => h y (Submodule.subset_span hy), fun h y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, ha, smul_zero]
variable {X} in
theorem hconj (x y : (VS D).V) : (VS D).hT y x = starRingEnd D.host.E ((VS D).hT x y) :=
  ((VS D).herm.eq x y).symm
theorem fe (a b : Fin D.R.rS) : (VS D).hT (X.fY a) (X.eX b) = if a = b then 1 else 0 := by
  rw [hconj, X.ef]
  by_cases h : b = a
  · subst h; simp
  · have h' : ¬ a = b := fun e => h e.symm
    simp [h, h']
theorem ze (a : Fin D.R.rS) : (VS D).hT (X.zu u') (X.eX a) = 0 := by
  rw [hconj, (X.zu_orth u' a).1, map_zero]
theorem zf (a : Fin D.R.rS) : (VS D).hT (X.zu u') (X.fY a) = 0 := by
  rw [hconj, (X.zu_orth u' a).2, map_zero]
theorem zz_ne : (VS D).hT (X.zu u') (X.zu u') ≠ 0 := by
  rw [X.zu_norm]
  exact neg_ne_zero.2 (Nat.cast_ne_zero.2 (D.mem u').A.T_prime.ne_zero)
theorem piW_apply (x : (VS D).V) : piWL X u' x = x - ∑ a, (VS D).hT (X.fY a) x • X.eX a -
    ∑ a, (VS D).hT (X.eX a) x • X.fY a -
      (VS D).hT (X.zu u') x • (((VS D).hT (X.zu u') (X.zu u'))⁻¹ • X.zu u') := by
  simp [piWL, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
theorem mem_W_iff {w : (VS D).V} : w ∈ Wsp X u' ↔ (∀ a, (VS D).hT (X.eX a) w = 0) ∧
    (∀ a, (VS D).hT (X.fY a) w = 0) ∧ (VS D).hT (X.zu u') w = 0 := by
  unfold Wsp Usp
  rw [orth_span_iff]
  constructor
  · intro h
    exact ⟨fun a => h _ (Or.inl (Or.inl ⟨a, rfl⟩)), fun a => h _ (Or.inl (Or.inr ⟨a, rfl⟩)), h _ (Or.inr rfl)⟩
  · rintro ⟨h1, h2, h3⟩ y hy
    rcases hy with (⟨a, rfl⟩ | ⟨a, rfl⟩) | hy
    · exact h1 a
    · exact h2 a
    · rw [Set.mem_singleton_iff.1 hy]; exact h3
theorem piW_mem (x : (VS D).V) : piWL X u' x ∈ Wsp X u' := by
  rw [mem_W_iff, piW_apply]
  have hz := zz_ne X u'
  refine ⟨fun b => ?_, fun b => ?_, ?_⟩
  · simp [map_sub, map_sum, X.ee, X.ef, (X.zu_orth u' b).1, mul_ite, Finset.sum_ite_eq]
  · simp [map_sub, map_sum, fe, X.ff, (X.zu_orth u' b).2, mul_ite, Finset.sum_ite_eq]
  · simp [map_sub, map_sum, ze, zf, hz]
theorem levi_projection_of_mem {w : (VS D).V} (hw : w ∈ Wsp X u') : piWL X u' w = w := by
  obtain ⟨h1, h2, h3⟩ := (mem_W_iff X u').1 hw
  rw [piW_apply]
  simp [h1, h2, h3]
theorem piW_e (b : Fin D.R.rS) : piWL X u' (X.eX b) = 0 := by
  rw [piW_apply]
  simp [fe, X.ee, ze, ite_smul]
theorem levi_projection_z_eq_zero : piWL X u' (X.zu u') = 0 := by
  have hz := zz_ne X u'
  rw [piW_apply]
  simp [(X.zu_orth u' _).1, (X.zu_orth u' _).2, smul_smul, hz]
abbrev XZ : Submodule D.host.E (VS D).V := XS X ⊔ Submodule.span D.host.E {X.zu u'}
theorem piW_XZ {x : (VS D).V} (hx : x ∈ XZ X u') : piWL X u' x = 0 := by
  have : XZ X u' ≤ LinearMap.ker (piWL X u') := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨b, rfl⟩; exact piW_e X u' b
    · intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact levi_projection_z_eq_zero X u'
  exact this hx
theorem xs_le_usp : XS X ≤ Usp X u' :=
  Submodule.span_mono (fun _ h => Or.inl (Or.inl h))
theorem W_le_orth : Wsp X u' ≤ orth (VS D) (XS X) := by
  intro w hw
  rw [mem_orth']
  intro y hy
  exact (mem_orth'.1 hw) y (xs_le_usp X u' hy)
theorem sub_piW {x : (VS D).V} (hx : x ∈ orth (VS D) (XS X)) : x - piWL X u' x ∈ XZ X u' := by
  have he : ∀ a, (VS D).hT (X.eX a) x = 0 := fun a => (mem_orth'.1 hx) _ (Submodule.subset_span ⟨a, rfl⟩)
  rw [piW_apply]
  simp only [he, zero_smul, Finset.sum_const_zero, sub_zero]
  have e : x - (x - ∑ a, (VS D).hT (X.fY a) x • X.eX a -
      (VS D).hT (X.zu u') x • (((VS D).hT (X.zu u') (X.zu u'))⁻¹ • X.zu u')) =
      ∑ a, (VS D).hT (X.fY a) x • X.eX a +
        ((VS D).hT (X.zu u') x * ((VS D).hT (X.zu u') (X.zu u'))⁻¹) • X.zu u' := by
    rw [mul_smul]; abel
  rw [e]
  refine add_mem (Submodule.mem_sup_left (Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))) (Submodule.mem_sup_right
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
end LeviAlg
namespace LeviAlg
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u' : D.what₂.Word)
def Gd (σ : (VS D).V ≃ₗ[D.host.E] (VS D).V) : Prop :=
  σ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧ (∀ a, σ (X.eX a) - X.eX a ∈ XS X) ∧ σ (X.zu u') - X.zu u' ∈ XS X
variable {X u'}
theorem gd_xz_sub {σ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hσ : Gd X u' σ) {x : (VS D).V} (hx : x ∈ XZ X u') :
    σ x - x ∈ XS X := by
  have : XZ X u' ≤ (XS X).comap (σ.toLinearMap - LinearMap.id) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨b, rfl⟩; exact hσ.2.1 b
    · intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact hσ.2.2
  exact this hx
theorem gd_xs {σ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hσ : Gd X u' σ) {x : (VS D).V} (hx : x ∈ XS X) :
    σ x ∈ XS X := by
  have h := gd_xz_sub hσ (Submodule.mem_sup_left hx : x ∈ XZ X u')
  have e : σ x = (σ x - x) + x := by abel
  rw [e]; exact add_mem h hx
theorem gd_xz {σ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hσ : Gd X u' σ) {x : (VS D).V} (hx : x ∈ XZ X u') :
    σ x ∈ XZ X u' := by
  have h := gd_xz_sub hσ hx
  have e : σ x = (σ x - x) + x := by abel
  rw [e]; exact add_mem (Submodule.mem_sup_left h) hx
theorem gd_orth {σ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hσ : Gd X u' σ) (hσ' : Gd X u' σ⁻¹) {x : (VS D).V}
    (hx : x ∈ orth (VS D) (XS X)) : σ x ∈ orth (VS D) (XS X) := by
  rw [mem_orth']
  intro y hy
  have e : y = σ (σ⁻¹ y) := by rw [Formalism.L2.SG.Pf.le_inv_app, LinearEquiv.apply_symm_apply]
  rw [e, hσ.1]
  exact (mem_orth'.1 hx) _ (gd_xs hσ' hy)
theorem gd_piW {σ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hσ : Gd X u' σ) {x : (VS D).V}
    (hx : x ∈ orth (VS D) (XS X)) : piWL X u' (σ x) = piWL X u' (σ (piWL X u' x)) := by
  have hr := sub_piW X u' hx
  have e : σ x = σ (piWL X u' x) + σ (x - piWL X u' x) := by rw [← map_add]; congr 1; abel
  rw [e, map_add, piW_XZ X u' (gd_xz hσ hr), add_zero]
def psiL (σ : (VS D).V ≃ₗ[D.host.E] (VS D).V) : Wsp X u' →ₗ[D.host.E] Wsp X u' :=
  LinearMap.codRestrict (Wsp X u') ((piWL X u').comp (σ.toLinearMap.comp (Wsp X u').subtype))
    (fun w => piW_mem X u' _)
theorem psiL_coe (σ : (VS D).V ≃ₗ[D.host.E] (VS D).V) (w : Wsp X u') :
    ((psiL σ w : Wsp X u') : (VS D).V) = piWL X u' (σ w) := rfl
theorem psiL_comp {σ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hσ : Gd X u' σ) (hσ' : Gd X u' σ⁻¹) (w : Wsp X u') :
    psiL σ⁻¹ (psiL σ w) = w := by
  apply Subtype.ext
  rw [psiL_coe, psiL_coe, ← gd_piW hσ' (gd_orth hσ hσ' (W_le_orth X u' w.2)), Formalism.L2.SG.Pf.le_inv_app,
    LinearEquiv.symm_apply_apply, levi_projection_of_mem X u' w.2]
def psiE (σ : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hσ : Gd X u' σ) (hσ' : Gd X u' σ⁻¹) :
    Wsp X u' ≃ₗ[D.host.E] Wsp X u' :=
  LinearEquiv.ofLinear (psiL σ) (psiL σ⁻¹)
    (LinearMap.ext fun w => by
      have h := psiL_comp (σ := σ⁻¹) hσ' (by rwa [inv_inv]) w
      simp only [inv_inv] at h
      exact h)
    (LinearMap.ext fun w => psiL_comp hσ hσ' w)
end LeviAlg
namespace LeviAlg
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u' : D.what₂.Word}
end LeviAlg
end Formalism.L2.SG.Pf.SlabCount


