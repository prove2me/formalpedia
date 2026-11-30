-- Prove2me | Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:32:43.783412+00:00
-- url     : https://prove2.me/theorems/6a3734fd-3644-5ac9-b672-70984f3554e5
-- title:
--   Fin Sum Fin Equiv Symm Eq
-- statement:
--   Definitions and structural lemmas for Fin Sum Fin Equiv Symm Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir PositivityTheory.RgUd.Form
namespace PositivityTheory.RgUd.Form.U.Lift2.TrM
section Alg
variable {k : Type} [Field k]
theorem finSumFinEquiv_symm_eq {a b : ℕ} (x : Fin (a + b)) :
    finSumFinEquiv.symm x = if h : (x : ℕ) < a then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x - a, by omega⟩ := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · simp [finSumFinEquiv_symm_apply_castAdd, i.2]
  · simp [finSumFinEquiv_symm_apply_natAdd]
theorem blkAt_val (n N : ℕ) (h : n ≤ N) (g : GL (Fin n) k) (i j : Fin N) :
    ((blkAt k n N h g : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j =
      if hi : (i : ℕ) < n then (if hj : (j : ℕ) < n then (g : Matrix (Fin n) (Fin n) k) ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else if i = j then 1 else 0 := by
  have e1 : ((blkAt k n N h g : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) =
      reindex (finCongr (Nat.add_sub_cancel' h)) (finCongr (Nat.add_sub_cancel' h))
        (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (g : Matrix (Fin n) (Fin n) k) 0 0 1)) := rfl
  rw [e1, reindex_apply, reindex_apply, submatrix_apply, submatrix_apply, finSumFinEquiv_symm_eq,
    finSumFinEquiv_symm_eq]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n
  · simp [hi, hj]
  · simp [hi, hj]
  · have hne : i ≠ j := fun e => hi (e ▸ hj)
    simp [hi, hj, hne]
  · simp only [hi, hj, dite_false, fromBlocks_apply₂₂, one_apply, Fin.ext_iff]
    by_cases e : (i : ℕ) = j
    · simp [e]
    · rw [if_neg (by omega), if_neg (by omega)]
theorem lastCases_mk {n : ℕ} (x : Fin n → k) (r : ℕ) (hr : r < n + 1) :
    (Fin.lastCases (0 : k) x (⟨r, hr⟩ : Fin (n + 1)) : k) = if h : r < n then x ⟨r, h⟩ else 0 := by
  by_cases h : r < n
  · have e : (⟨r, hr⟩ : Fin (n + 1)) = Fin.castSucc ⟨r, h⟩ := rfl
    rw [e, Fin.lastCases_castSucc, dif_pos h]
  · have e : (⟨r, hr⟩ : Fin (n + 1)) = Fin.last n := by ext; simp; omega
    rw [e, Fin.lastCases_last, dif_neg h]
theorem colEl_val (m N : ℕ) (h : m + 2 ≤ N) (x : Fin (m + 1) → k) (r c : Fin N) :
    ((colEl k m N h x : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) r c =
      (if r = c then 1 else 0) + (if hr : (r : ℕ) < m + 1 then (if (c : ℕ) = m + 1 then x ⟨r, hr⟩ else 0) else 0) := by
  rw [colEl, blkAt_val]
  have e : ((unip k (m + 1) (Multiplicative.ofAdd x) : GL (Fin (m + 2)) k) : Matrix (Fin (m + 2)) (Fin (m + 2)) k) =
      1 + colMat k (m + 1) x := rfl
  rw [e]
  by_cases hr : (r : ℕ) < m + 2 <;> by_cases hc : (c : ℕ) < m + 2
  · simp only [hr, hc, dite_true, Matrix.add_apply]
    have e3 : colMat k (m + 1) x ⟨r, hr⟩ ⟨c, hc⟩ =
        if (c : ℕ) = m + 1 then (if h : (r : ℕ) < m + 1 then x ⟨r, h⟩ else 0) else 0 := by
      simp only [colMat, Fin.ext_iff, Fin.val_last, lastCases_mk]
    have e4 : (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) k) ⟨r, hr⟩ ⟨c, hc⟩ = if r = c then 1 else 0 := by
      simp only [one_apply, Fin.ext_iff]
    rw [e3, e4]
    by_cases hr' : (r : ℕ) < m + 1 <;> by_cases hc' : (c : ℕ) = m + 1 <;> simp [hr', hc']
  · have hne : r ≠ c := fun e => hc (e ▸ hr)
    have hc' : (c : ℕ) ≠ m + 1 := by omega
    simp [hr, hc, hne, hc']
  · have hne : r ≠ c := fun e => hr (e ▸ hc)
    have hr' : ¬ (r : ℕ) < m + 1 := by omega
    simp [hr, hc, hne, hr']
  · have hr' : ¬ (r : ℕ) < m + 1 := by omega
    simp [hr, hc, hr']
end Alg
section Conj
variable {k : Type} [Field k]
end Conj
section Lvl
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem mem_derUnip_iff (N n : ℕ) (u : GL (Fin N) k) :
    u ∈ derUnip k N n ↔ (∀ i j : Fin N, j < i → (u : Matrix (Fin N) (Fin N) k) i j = 0) ∧
      (∀ i : Fin N, (u : Matrix (Fin N) (Fin N) k) i i = 1) ∧
      ∀ i j : Fin N, (j : ℕ) < n → (u : Matrix (Fin N) (Fin N) k) i j = if i = j then 1 else 0 := by
  rw [derUnip, Subgroup.mem_inf, mem_unipB, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  show (∀ j : Fin N, (j : ℕ) < n → (u : Matrix (Fin N) (Fin N) k) *ᵥ Pi.single j 1 = Pi.single j 1) ↔ _
  constructor
  · intro hc i j hj
    have := congrFun (hc j hj) i
    rw [mulVec_single_one] at this
    simpa [Pi.single_apply] using this
  · intro hc j hj
    funext i
    rw [mulVec_single_one]
    simp [Pi.single_apply, hc i j hj]
theorem derUnip_succ_le (N n : ℕ) : derUnip k N (n + 1) ≤ derUnip k N n := by
  intro u hu
  obtain ⟨h1, h2, h3⟩ := (mem_derUnip_iff N (n + 1) u).1 hu
  exact (mem_derUnip_iff N n u).2 ⟨h1, h2, fun i j hj => h3 i j (by omega)⟩
theorem colEl_mem (m N : ℕ) (h : m + 2 ≤ N) (x : Fin (m + 1) → k) : colEl k m N h x ∈ derUnip k N (m + 1) := by
  rw [mem_derUnip_iff]
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hj => ?_⟩
  · have hij' : (j : ℕ) < i := hij
    rw [colEl_val, if_neg (by rw [Fin.ext_iff]; omega)]
    by_cases e1 : (i : ℕ) < m + 1
    · rw [dif_pos e1, if_neg (by omega), add_zero]
    · rw [dif_neg e1, add_zero]
  · rw [colEl_val, if_pos rfl]
    by_cases e1 : (i : ℕ) < m + 1
    · rw [dif_pos e1, if_neg (by omega), add_zero]
    · rw [dif_neg e1, add_zero]
  · rw [colEl_val]
    by_cases e1 : (i : ℕ) < m + 1
    · rw [dif_pos e1, if_neg (show ¬ (j : ℕ) = m + 1 by omega), add_zero]
    · rw [dif_neg e1, add_zero]
end Lvl
section Top
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Top
end PositivityTheory.RgUd.Form.U.Lift2.TrM


