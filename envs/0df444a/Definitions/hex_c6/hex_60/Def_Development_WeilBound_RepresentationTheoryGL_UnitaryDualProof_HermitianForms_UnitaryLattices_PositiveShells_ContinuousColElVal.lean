-- Prove2me | Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:42:32.757594+00:00
-- url     : https://prove2.me/theorems/c6601d54-0ff1-5906-9bca-e7181d4cf463
-- title:
--   Continuous Col El Val
-- statement:
--   Definitions and structural lemmas for Continuous Col El Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ContinuousColElVal.lean

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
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
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
namespace PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem blkAt_val {n N : ℕ} (h : n ≤ N) (g : GL (Fin n) k) (i j : Fin N) :
    (blkAt k n N h g : Matrix (Fin N) (Fin N) k) i j =
      fromBlocks (g : Matrix (Fin n) (Fin n) k) 0 0 (1 : Matrix (Fin (N - n)) (Fin (N - n)) k)
        (finSumFinEquiv.symm (Fin.cast (Nat.add_sub_cancel' h).symm i))
        (finSumFinEquiv.symm (Fin.cast (Nat.add_sub_cancel' h).symm j)) := by
  rfl
theorem cast_eq_castAdd {n N : ℕ} (h : n ≤ N) (i : Fin N) (hi : (i : ℕ) < n) :
    Fin.cast (Nat.add_sub_cancel' h).symm i = Fin.castAdd (N - n) (⟨i, hi⟩ : Fin n) := Fin.ext rfl
theorem cast_eq_natAdd {n N : ℕ} (h : n ≤ N) (i : Fin N) (hi : n ≤ (i : ℕ)) :
    Fin.cast (Nat.add_sub_cancel' h).symm i = Fin.natAdd n (⟨i - n, by omega⟩ : Fin (N - n)) := by
  ext; simp; omega
theorem blkAt_val_lt {n N : ℕ} (h : n ≤ N) (g : GL (Fin n) k) (i j : Fin N) (hi : (i : ℕ) < n) (hj : (j : ℕ) < n) :
    (blkAt k n N h g : Matrix (Fin N) (Fin N) k) i j = (g : Matrix (Fin n) (Fin n) k) ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [blkAt_val, cast_eq_castAdd h i hi, cast_eq_castAdd h j hj, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁]
theorem blkAt_val_left {n N : ℕ} (h : n ≤ N) (g : GL (Fin n) k) (i j : Fin N) (hi : n ≤ (i : ℕ)) :
    (blkAt k n N h g : Matrix (Fin N) (Fin N) k) i j = (1 : Matrix (Fin N) (Fin N) k) i j := by
  rw [blkAt_val, cast_eq_natAdd h i hi, finSumFinEquiv_symm_apply_natAdd]
  by_cases hj : (j : ℕ) < n
  · rw [cast_eq_castAdd h j hj, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₂₁,
      one_apply_ne (fun e => by rw [e] at hi; omega)]
    rfl
  · rw [cast_eq_natAdd h j (by omega), finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]
    simp only [one_apply, Fin.ext_iff]
    congr 1
    apply propext; omega
theorem blkAt_val_right {n N : ℕ} (h : n ≤ N) (g : GL (Fin n) k) (i j : Fin N) (hj : n ≤ (j : ℕ)) :
    (blkAt k n N h g : Matrix (Fin N) (Fin N) k) i j = (1 : Matrix (Fin N) (Fin N) k) i j := by
  by_cases hi : n ≤ (i : ℕ)
  · exact blkAt_val_left h g i j hi
  rw [blkAt_val, cast_eq_castAdd h i (by omega), finSumFinEquiv_symm_apply_castAdd,
    cast_eq_natAdd h j hj, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂,
    one_apply_ne (fun e => by rw [e] at hi; omega)]
  rfl
theorem unip_val (n : ℕ) (x : Fin n → k) (i j : Fin (n + 1)) :
    ((unip k n (Multiplicative.ofAdd x) : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i j =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i j + if hij : (j : ℕ) = n ∧ (i : ℕ) < n then x ⟨i, hij.2⟩ else 0 := by
  show (1 + colMat k n x) i j = _
  rw [Matrix.add_apply]
  congr 1
  by_cases hj : j = Fin.last n
  · subst hj
    induction i using Fin.lastCases with
    | last => simp [colMat]
    | cast i => simp [colMat]
  · have : ¬ ((j : ℕ) = n) := fun e => hj (Fin.ext (by simp [e]))
    simp [colMat, hj, this]
theorem colEl_val {m N : ℕ} (h : m + 2 ≤ N) (x : Fin (m + 1) → k) (i j : Fin N) :
    (colEl k m N h x : Matrix (Fin N) (Fin N) k) i j =
      (1 : Matrix (Fin N) (Fin N) k) i j + if hij : (j : ℕ) = m + 1 ∧ (i : ℕ) ≤ m then x ⟨i, by omega⟩ else 0 := by
  show (blkAt k (m + 2) N h (unip k (m + 1) (Multiplicative.ofAdd x)) : Matrix (Fin N) (Fin N) k) i j = _
  by_cases hi : (i : ℕ) < m + 2
  · by_cases hj : (j : ℕ) < m + 2
    · rw [blkAt_val_lt h _ i j hi hj, unip_val]
      congr 1
      · simp [one_apply, Fin.ext_iff]
      · by_cases c : (j : ℕ) = m + 1 ∧ (i : ℕ) ≤ m
        · rw [dif_pos ⟨c.1, by simp only [Fin.val_mk]; omega⟩, dif_pos c]
        · rw [dif_neg (by simp only [Fin.val_mk]; omega), dif_neg c]
    · rw [blkAt_val_right h _ i j (by omega), dif_neg (by omega), add_zero]
  · rw [blkAt_val_left h _ i j (by omega), dif_neg (by omega), add_zero]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
theorem mem_colFix_iff {N n : ℕ} (g : GL (Fin N) k) :
    g ∈ colFix k N n ↔ ∀ r i : Fin N, (i : ℕ) < n →
      (g : Matrix (Fin N) (Fin N) k) r i = (1 : Matrix (Fin N) (Fin N) k) r i := by
  have e : ∀ i : Fin N, (g : Matrix (Fin N) (Fin N) k).mulVec (Pi.single i 1) =
      fun r => (g : Matrix (Fin N) (Fin N) k) r i := by
    intro i; funext r; simp [mulVec, dotProduct, Pi.single_apply]
  have e1 : ∀ i : Fin N, (Pi.single i (1 : k) : Fin N → k) = fun r => (1 : Matrix (Fin N) (Fin N) k) r i := by
    intro i; funext r; simp [Pi.single_apply, one_apply]
  constructor
  · intro hg r i hi
    have hg' : ∀ i : Fin N, (i : ℕ) < n →
        (g : Matrix (Fin N) (Fin N) k).mulVec (Pi.single i 1) = Pi.single i 1 := hg
    exact congrFun ((e i).symm.trans ((hg' i hi).trans (e1 i))) r
  · intro hg i hi
    show (g : Matrix (Fin N) (Fin N) k).mulVec (Pi.single i 1) = Pi.single i 1
    rw [e i, e1 i]; funext r; exact hg r i hi
theorem colEl_mem_unipB {m N : ℕ} (h : m + 2 ≤ N) (x : Fin (m + 1) → k) : colEl k m N h x ∈ unipB k (Fin N) := by
  rw [mem_unipB]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have := Fin.lt_def.1 hij
    rw [colEl_val, one_apply_ne (fun e => by rw [e] at this; omega), dif_neg (by omega), add_zero]
  · rw [colEl_val, one_apply_eq, dif_neg (by omega), add_zero]
theorem colEl_mem_derUnip {m N : ℕ} (h : m + 2 ≤ N) (x : Fin (m + 1) → k) : colEl k m N h x ∈ derUnip k N (m + 1) :=
  Subgroup.mem_inf.2 ⟨colEl_mem_unipB h x, (mem_colFix_iff _).2 fun r i hi => by
    rw [colEl_val, dif_neg (by omega), add_zero]⟩
end PositivityTheory.RgUd.Form.U.Shell


