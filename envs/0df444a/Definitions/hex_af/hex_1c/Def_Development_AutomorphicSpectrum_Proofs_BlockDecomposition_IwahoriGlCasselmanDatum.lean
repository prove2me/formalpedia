-- Prove2me | Definitions.hex_af.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:09:41.330928+00:00
-- url     : https://prove2.me/theorems/af1c1396-901e-5963-be2f-340b8b68c832
-- title:
--   Iwahori Gl Casselman Datum
-- statement:
--   Definitions and structural lemmas for Iwahori Gl Casselman Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriGlCasselmanDatum.lean

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_67.hex_f6.Thm_GlobalTheory_IwahoriTraceProof_iwahori_factorisation
import Theorems.hex_99.hex_9b.Thm_GlobalTheory_IwahoriTraceProof_mem_unipBLower
import Theorems.hex_09.hex_11.Thm_GlobalTheory_IwahoriTraceProof_mem_unipO_iff
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_48.hex_22.Thm_GlobalTheory_SmGL_IwahoriOnto_isCompact_iwahori
import Theorems.hex_8a.hex_09.Thm_GlobalTheory_SmGL_IwahoriOnto_isOpen_iwahori
import Theorems.hex_88.hex_e1.Thm_GlobalTheory_SmGL_KOne_le_iwahori
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_SmGL_leviEmb_mem_normalizer
import Theorems.hex_f2.hex_5a.Thm_GlobalTheory_SmGL_leviEmb_mem_normalizer_lower
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
import Theorems.hex_06.hex_18.Thm_GlobalTheory_SplitWeil_Model_secondCountable_and_t2_local_field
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct ValuativeRel
namespace GlobalTheory.CompanionTheory.IwahoriDatumGL
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
theorem isClosed_entries (P : Fin n → Fin n → Prop) (c : Fin n → Fin n → k) :
    IsClosed {g : GL (Fin n) k | ∀ i j, P i j → g.val i j = c i j} := by
  obtain ⟨_, _⟩ := GlobalTheory.SplitWeil.Model.secondCountable_and_t2_local_field (k := k)
  have : {g : GL (Fin n) k | ∀ i j, P i j → g.val i j = c i j} =
      ⋂ i, ⋂ j, ⋂ _ : P i j, {g : GL (Fin n) k | g.val i j = c i j} := by
    ext g; simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const
theorem isClosed_unipB' : IsClosed (unipB k (Fin n) : Set (GL (Fin n) k)) := by
  convert isClosed_entries k n (fun i j => j ≤ i) (fun i j => (1 : Matrix (Fin n) (Fin n) k) i j) using 1
  ext g
  simp only [SetLike.mem_coe, mem_unipB, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩ i j hij
    rcases hij.lt_or_eq with h | rfl
    · rw [h1 i j h, one_apply_ne h.ne']
    · rw [h2, one_apply_eq]
  · intro h
    exact ⟨fun i j hij => by rw [h i j hij.le, one_apply_ne hij.ne'],
      fun i => by rw [h i i le_rfl, one_apply_eq]⟩
theorem isClosed_unipBLower' : IsClosed (unipBLower k (Fin n) : Set (GL (Fin n) k)) := by
  convert isClosed_entries k n (fun i j => i ≤ j) (fun i j => (1 : Matrix (Fin n) (Fin n) k) i j) using 1
  ext g
  simp only [SetLike.mem_coe, GlobalTheory.IwahoriTraceProof.mem_unipBLower, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩ i j hij
    rcases hij.lt_or_eq with h | rfl
    · rw [h1 i j h, one_apply_ne h.ne]
    · rw [h2, one_apply_eq]
  · intro h
    exact ⟨fun i j hij => by rw [h i j hij.le, one_apply_ne hij.ne],
      fun i => by rw [h i i le_rfl, one_apply_eq]⟩
theorem mem_range_diagT_iff (g : GL (Fin n) k) :
    g ∈ (diagT k (Fin n)).range ↔ ∀ i j, i ≠ j → g.val i j = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ i j hij
    rw [val_diagT, diagonal_apply_ne _ hij]
  · intro h
    have hd : ∀ i, g.val i i ≠ 0 := by
      intro i hi
      have h1 : (g.val * (g⁻¹).val) i i = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq]
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ hj => by rw [h i j hj.symm, zero_mul])
        (by simp), hi, zero_mul] at h1
      exact zero_ne_one h1
    refine ⟨fun i => Units.mk0 _ (hd i), Units.ext ?_⟩
    rw [val_diagT]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [diagonal_apply_ne _ hij, h i j hij]
theorem isClosed_diagT : IsClosed ((diagT k (Fin n)).range : Set (GL (Fin n) k)) := by
  convert isClosed_entries k n (fun i j => i ≠ j) (fun _ _ => 0) using 1
  ext g
  exact mem_range_diagT_iff k n g
theorem fact_up' {x : GL (Fin n) k} (hx : x ∈ iwahori k (Fin n)) :
    ∃ c ∈ iwahori k (Fin n) ⊓ unipB k (Fin n), ∃ b ∈ iwahori k (Fin n) ⊓ (diagT k (Fin n)).range,
      ∃ a ∈ iwahori k (Fin n) ⊓ unipBLower k (Fin n), x = c * b * a := by
  obtain ⟨u, hu, d, hd, c, hc, rfl⟩ := GlobalTheory.IwahoriTraceProof.iwahori_factorisation hx
  exact ⟨u, ⟨(GlobalTheory.IwahoriTraceProof.mem_unipO_iff hu.1).2 hu, hu.1⟩, _,
    ⟨diagT_mem_iwahori hd, ⟨d, rfl⟩⟩, c, ⟨KOne_le_iwahori k (Fin n) hc.2, hc.1⟩, rfl⟩
theorem fact_low' {x : GL (Fin n) k} (hx : x ∈ iwahori k (Fin n)) :
    ∃ a ∈ iwahori k (Fin n) ⊓ unipBLower k (Fin n), ∃ b ∈ iwahori k (Fin n) ⊓ (diagT k (Fin n)).range,
      ∃ c ∈ iwahori k (Fin n) ⊓ unipB k (Fin n), x = a * b * c := by
  obtain ⟨c, hc, b, hb, a, ha, e⟩ := fact_up' k n (inv_mem hx)
  refine ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, c⁻¹, inv_mem hc, ?_⟩
  rw [← _root_.inv_inj, e]
  group
def iwahoriCass : CassData (GL (Fin n) k) where
  N := unipB k (Fin n)
  Nm := unipBLower k (Fin n)
  T := (diagT k (Fin n)).range
  J := iwahori k (Fin n)
  isOpen_J := IwahoriOnto.isOpen_iwahori k (Fin n)
  isCompact_J := IwahoriOnto.isCompact_iwahori k (Fin n)
  isClosed_N := isClosed_unipB' k n
  isClosed_Nm := isClosed_unipBLower' k n
  isClosed_alt := isClosed_diagT k n
  norm_N := by
    rintro _ ⟨t, rfl⟩
    exact leviEmb_mem_normalizer k (points (Fin n)) _
  norm_Nm := by
    rintro _ ⟨t, rfl⟩
    exact leviEmb_mem_normalizer_lower k (points (Fin n)) _
  fact_low _ hx := fact_low' k n hx
  fact_up _ hx := fact_up' k n hx
end GlobalTheory.CompanionTheory.IwahoriDatumGL
end


