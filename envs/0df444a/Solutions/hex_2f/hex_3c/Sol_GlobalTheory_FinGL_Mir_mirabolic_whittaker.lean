-- Prove2me | solution 1 for GlobalTheory.FinGL.Mir.mirabolic_whittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:04:21.628707+00:00
-- url     : https://prove2.me/submissions/d60b934a-9fd8-4e58-b95e-16009b7abba0

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Theorems.hex_7b.hex_59.Thm_GlobalTheory_FinGL_Mir_solve_rec
import Theorems.hex_39.hex_f4.Thm_GlobalTheory_FinGL_Mir_edgeSum_congr
import Theorems.hex_a0.hex_d0.Thm_GlobalTheory_FinGL_Mir_dm_congr
import Theorems.hex_d2.hex_af.Thm_GlobalTheory_FinGL_Mir_dm_sym_succ
import Theorems.hex_52.hex_0c.Thm_GlobalTheory_FinGL_Mir_dm_perm
import Theorems.hex_13.hex_37.Thm_GlobalTheory_FinGL_Mir_dm_fourier
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
namespace GlobalTheory.FinGL.Mir
theorem _root_.solution (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (k : ℕ)
    (P : Subgroup (GL (Fin (k + 1)) F))
    (hP : ∀ g, g ∈ P ↔ ∀ j, (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (Fin.last k) j =
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (Fin.last k) j)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (π : Representation ℂ P V) :
    finrank ℂ (eig π {p | (p : GL (Fin (k + 1)) F) ∈ unipSym F (k + 1) 0 k}
        fun p => ψ (edgeSum (symEdge 0 k) (p : GL (Fin (k + 1)) F))) =
      ∑ j ∈ Finset.range (k + 1), gam (Fintype.card F) (k - j) *
        finrank ℂ (eig π {p | (p : GL (Fin (k + 1)) F) ∈ unip F (k + 1)}
          fun p => ψ (edgeSum (cutEdge (j)) (p : GL (Fin (k + 1)) F))) := by
  have hU : unip F (k + 1) ≤ P := fun g hg => (hP g).2 fun j => by
    rcases (Fin.le_last j).eq_or_lt with h | h
    · rw [h, unip_diag hg, Matrix.one_apply_eq]
    · rw [unip_lower hg h, Matrix.one_apply_ne h.ne']
  have hσ : ∀ m : Fin (k + 1), ∀ σ : Equiv.Perm (Fin (k + 1)), (∀ i, m ≤ i → σ i = i) →
      ∀ g : GL (Fin (k + 1)) F,
        (∀ a j, (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) a j = if a = σ j then 1 else 0) → g ∈ P := by
    intro m σ h g hg
    refine (hP g).2 fun j => ?_
    rw [hg, Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    conv_lhs => rw [← h _ (Fin.le_last m)]
    exact σ.apply_eq_iff_eq
  have hD : ∀ m : Fin (k + 1), ∀ (d : Fin (k + 1) → F) (g : GL (Fin (k + 1)) F), (∀ i, m ≤ i → d i = 1) →
      (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) = Matrix.diagonal d → g ∈ P := by
    intro m d g h hg
    refine (hP g).2 fun j => ?_
    rw [hg, Matrix.diagonal_apply, h _ (Fin.le_last m), Matrix.one_apply]
  let S : ℕ → ℕ → ℕ := fun a c => dm π ψ (pat F (k + 1) 0 0 a (a + c)) (edgeSum (symEdge a c))
  let T : ℕ → ℕ → ℕ := fun a m => dm π ψ (pat F (k + 1) 0 0 a m) (edgeSum (cutEdge m))
  let D : ℕ → ℕ := fun m => dm π ψ (unip F (k + 1)) (edgeSum (cutEdge m))
  have hS : ∀ c a, a + c ≤ k → S a c = T 0 c := by
    intro c a
    induction a with
    | zero =>
      intro _
      refine dm_congr π (fun u => by rw [zero_add]) fun u _ => edgeSum_congr _ _ 1 fun i j => ?_
      simp only [Equiv.Perm.coe_one, id, cutEdge, symEdge, and_true, and_self]
      by_cases h1 : j.val = i.val + 1 ∧ i.val + 1 ≠ c
      · left; omega
      · right; left; omega
    | succ a ih =>
      intro h
      rw [← ih (by omega)]
      exact (dm_sym_succ π hψ hU (a := ⟨a, by omega⟩) (m := ⟨a + 1 + c, by omega⟩) rfl).trans
        (dm_perm π hψ hU rfl (hσ _))
  have hT : ∀ m ≤ k, ∀ c a, a + c = m →
      T a m = D m + (Fintype.card F - 1) * ∑ l ∈ Finset.range c, T 0 l := by
    intro m hm c
    induction c with
    | zero =>
      intro a ha
      rw [Finset.sum_range_zero, mul_zero, add_zero]
      exact dm_congr π (fun u => ⟨fun h => h.1, fun h => ⟨h, fun i j h1 h2 => by omega⟩⟩) fun _ _ => rfl
    | succ c ih =>
      intro a ha
      have h1 := dm_fourier π hψ hU (a := ⟨a, by omega⟩) (m := ⟨m, by omega⟩) (by show a < m; omega) (hD _)
      rw [dm_perm π hψ hU (c := c) (by show m = a + 1 + c; omega) (hσ _)] at h1
      have h2 : T a m = T (a + 1) m + (Fintype.card F - 1) * S a c := h1
      rw [h2, ih (a + 1) (by omega), hS c a (by omega), Finset.sum_range_succ]
      ring
  have h := solve_rec (Fintype.card F) Fintype.card_pos k (T 0) D (fun m hm => hT m hm m 0 (zero_add m)) k le_rfl
  rw [← hS k 0 (by omega)] at h
  refine Eq.trans ?_ h
  refine dm_congr π (H := unipSym F (k + 1) 0 k) (f := edgeSum (symEdge 0 k)) (fun u => ?_) fun _ _ => rfl
  exact ⟨fun h => ⟨h.1, fun i j h1 h2 => h.2 i j (by omega) (by omega) (by omega)⟩,
    fun h => ⟨h.1, fun i j h1 h2 h3 => h.2 i j (by omega) (by omega)⟩⟩
end GlobalTheory.FinGL.Mir
