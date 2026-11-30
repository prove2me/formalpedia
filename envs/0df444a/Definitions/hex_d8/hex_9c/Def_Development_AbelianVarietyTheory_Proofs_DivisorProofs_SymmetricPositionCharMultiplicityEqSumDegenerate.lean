-- Prove2me | Definitions.hex_d8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityEqSumDegenerate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityEqSumDegenerate
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:29:20.563071+00:00
-- url     : https://prove2.me/theorems/d89caedd-8cc0-4a2f-8a29-a1be7e0113ab
-- title:
--   Symmetric Position Char Multiplicity Eq Sum Degenerate
-- statement:
--   Definitions and structural lemmas for Symmetric Position Char Multiplicity Eq Sum Degenerate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicityEqSumDegenerate.lean

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspaceStatement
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
namespace GlobalTheory.FinGL.PosOne
open GlobalTheory.FinGL Formalism.L2.DIV Module Matrix
variable {F : Type} [Field F] {r : ℕ}
def tailOnesBlockSizes (k : ℕ) (a : Fin r) : ℕ := if a.val < k then 0 else a.val + 1
def tailUnip (F : Type) [Field F] (r k : ℕ) : Subgroup (GL (Fin r) F) where
  carrier := {g | g ∈ blockTri (κ := F) (tailOnesBlockSizes k) ∧ ∀ i : Fin r, k ≤ i.val → (g : Matrix (Fin r) (Fin r) F) i i = 1}
  one_mem' := ⟨Subgroup.one_mem _, fun i _ => by simp⟩
  mul_mem' := by
    rintro x y ⟨hx, hx1⟩ ⟨hy, hy1⟩
    refine ⟨Subgroup.mul_mem _ hx hy, fun i hi => ?_⟩
    rw [Units.val_mul, mul_apply, Finset.sum_eq_single i, hx1 i hi, hy1 i hi, one_mul]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · have h' : l.val < i.val := h
        rw [hx (show tailOnesBlockSizes k l < tailOnesBlockSizes k i by unfold tailOnesBlockSizes; split_ifs <;> omega), zero_mul]
      · have h' : i.val < l.val := h
        rw [hy (show tailOnesBlockSizes k i < tailOnesBlockSizes k l by unfold tailOnesBlockSizes; split_ifs <;> omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  inv_mem' := by
    rintro x ⟨hx, hx1⟩
    have hi := Subgroup.inv_mem _ hx
    refine ⟨hi, fun i hk => ?_⟩
    have h1 : ((x * x⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i i = 1 := by simp
    rw [Units.val_mul, mul_apply, Finset.sum_eq_single i, hx1 i hk, one_mul] at h1
    · exact h1
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · have h' : l.val < i.val := h
        rw [hx (show tailOnesBlockSizes k l < tailOnesBlockSizes k i by unfold tailOnesBlockSizes; split_ifs <;> omega), zero_mul]
      · have h' : i.val < l.val := h
        rw [hi (show tailOnesBlockSizes k i < tailOnesBlockSizes k l by unfold tailOnesBlockSizes; split_ifs <;> omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
theorem mem_tailUnip {k : ℕ} {g : GL (Fin r) F} : g ∈ tailUnip F r k ↔
    ∀ i j : Fin r, k ≤ i.val → j.val ≤ i.val →
      (g : Matrix (Fin r) (Fin r) F) i j = (1 : Matrix (Fin r) (Fin r) F) i j := by
  constructor
  · rintro ⟨h1, h2⟩ i j hi hj
    rcases hj.lt_or_eq with h | h
    · rw [h1 (show tailOnesBlockSizes k j < tailOnesBlockSizes k i by unfold tailOnesBlockSizes; split_ifs <;> omega),
        one_apply_ne (fun e => by rw [e] at h; omega)]
    · obtain rfl : j = i := Fin.ext h
      rw [h2 j hi, one_apply_eq]
  · intro h
    refine ⟨fun i j hij => ?_, fun i hi => by rw [h i i hi le_rfl, one_apply_eq]⟩
    have : k ≤ i.val ∧ j.val < i.val := by
      unfold tailOnesBlockSizes at hij; split_ifs at hij <;> omega
    rw [h i j this.1 this.2.le, one_apply_ne (fun e => by rw [e] at this; omega)]
theorem tailUnip_le (k : ℕ) : tailUnip F r k ≤ blockTri (blk2 (k + 1)) := by
  intro g hg i j hij
  have : k + 1 ≤ i.val ∧ j.val < k + 1 := by
    unfold blk2 at hij; split_ifs at hij <;> omega
  rw [mem_tailUnip.1 hg i j (by omega) (by omega), one_apply_ne (fun e => by rw [e] at this; omega)]
theorem one_castLE {n : ℕ} (h : n ≤ r) (i j : Fin n) :
    (1 : Matrix (Fin r) (Fin r) F) (Fin.castLE h i) (Fin.castLE h j) = (1 : Matrix (Fin n) (Fin n) F) i j := by
  simp [one_apply]
def corner {k : ℕ} (h : k + 1 ≤ r) : tailUnip F r k →* tailUnip F (k + 1) k :=
  ((blkR h).comp (Subgroup.inclusion (tailUnip_le k))).codRestrict _ fun g =>
    mem_tailUnip.2 fun i j hi hj => by
      rw [← one_castLE h]
      exact mem_tailUnip.1 g.2 (Fin.castLE h i) (Fin.castLE h j) hi hj
def tailEdge (k : ℕ) (a b : Fin r) : Prop := b.val = a.val + 1 ∧ k ≤ a.val
instance (k : ℕ) : DecidableRel (tailEdge (r := r) k) := fun a b =>
  inferInstanceAs (Decidable (b.val = a.val + 1 ∧ k ≤ a.val))
def tailHom (F : Type) [Field F] (r k : ℕ) : tailUnip F r k →* Multiplicative F :=
  edgeHom (tailEdge k) (tailUnip F r k) (fun i j h e => by unfold tailEdge at h; rw [e] at h; omega)
    (fun x hx y hy i j h => by
      obtain ⟨h1, h2⟩ := h
      have hij : i ≠ j := fun e => by rw [e] at h1; omega
      rw [Units.val_mul, mul_apply, Finset.sum_eq_add i j hij, hx.2 i h2, hy.2 j (by omega), one_mul, mul_one, add_comm]
      · rintro l _ ⟨hli, hlj⟩
        have a1 : l.val ≠ i.val := fun e => hli (Fin.ext e)
        have a2 : l.val ≠ j.val := fun e => hlj (Fin.ext e)
        rcases lt_or_gt_of_ne a1 with h | h
        · rw [mem_tailUnip.1 hx i l h2 h.le, one_apply_ne (Ne.symm hli), zero_mul]
        · rw [mem_tailUnip.1 hy l j (by omega) (by omega), one_apply_ne hlj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
      · intro h; exact absurd (Finset.mem_univ j) h)
end GlobalTheory.FinGL.PosOne


