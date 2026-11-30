-- Prove2me | Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:06:57.457909+00:00
-- url     : https://prove2.me/theorems/5f1c493f-6b4d-55b1-bac7-84648e94b07a
-- title:
--   Br Span G
-- statement:
--   Definitions and structural lemmas for Br Span G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_50.hex_9b.Thm_Formalism_MainNotions_G_Joints_colH_strip
import Theorems.hex_90.hex_15.Thm_Formalism_MainNotions_G_Joints_strip_le_one
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_eb.hex_37.Thm_GlobalTheory_CardFilterLt_card_filter_val_lt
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
open MvPolynomial Finset
open Classical
namespace Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints
theorem card_val_lt {n h : ℕ} (hh : h ≤ n) : (univ.filter fun m : Fin n => m.val < h).card = h := by
  first | exact GlobalTheory.CardFilterLt.card_filter_val_lt .. | (apply GlobalTheory.CardFilterLt.card_filter_val_lt <;> assumption) | (intros; apply GlobalTheory.CardFilterLt.card_filter_val_lt <;> assumption) | (apply @GlobalTheory.CardFilterLt.card_filter_val_lt <;> assumption) | (intros; apply @GlobalTheory.CardFilterLt.card_filter_val_lt <;> assumption) | (apply @GlobalTheory.CardFilterLt.card_filter_val_lt <;> first | assumption | infer_instance) | exact @GlobalTheory.CardFilterLt.card_filter_val_lt n h hh | exact @GlobalTheory.CardFilterLt.card_filter_val_lt n h | exact @GlobalTheory.CardFilterLt.card_filter_val_lt n
theorem colH_le {n : ℕ} (mu : Fin n → ℤ) (c : ℤ) : colH mu c ≤ n := by
  unfold colH
  exact (Finset.card_filter_le _ _).trans (by simp)
theorem colH_zero {n : ℕ} (c : ℤ) : colH (0 : Fin n → ℤ) c = if c ≤ 0 then n else 0 := by
  unfold colH
  split_ifs with h
  · rw [Finset.filter_true_of_mem (fun m _ => by simpa using h)]; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _; simpa using h
def oneMu (n N : ℕ) (h : Fin (N + 1) → ℕ) (e : ℤ) : Fin (N + 1) → Fin n → ℤ :=
  fun i m => (if m.val < h i then 1 else 0) - e
theorem hstrip_one {n : ℕ} (a b : ℕ) (e : ℤ) (hb : b ≤ n) (h1 : a ≤ b) (h2 : b ≤ a + 1) :
    HStrip (fun m : Fin n => (if m.val < a then (1 : ℤ) else 0) - e)
      (fun m : Fin n => (if m.val < b then (1 : ℤ) else 0) - e) (b - a) := by
  refine ⟨fun m => ?_, fun m hm => ?_, ?_⟩
  · show (if m.val < a then (1 : ℤ) else 0) - e ≤ (if m.val < b then (1 : ℤ) else 0) - e
    split_ifs <;> omega
  · show (if m.val + 1 < b then (1 : ℤ) else 0) - e ≤ (if m.val < a then (1 : ℤ) else 0) - e
    split_ifs <;> omega
  · have e1 : ∀ m : Fin n, ((if m.val < b then (1 : ℤ) else 0) - e - ((if m.val < a then (1 : ℤ) else 0) - e)) =
        (if m.val < b then (1 : ℤ) else 0) - (if m.val < a then (1 : ℤ) else 0) := fun m => by ring
    simp only [e1]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, card_val_lt hb, card_val_lt (h1.trans hb)]
    push_cast [Nat.cast_sub h1]
    ring
def onePath {n N : ℕ} {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath n N LL d) (c : ℤ) :
    PPath n N LL (fun i => if IsUsed P.mu c i then 1 else 0) where
  mu := oneMu n N (fun i => colH (P.mu i) c) (if 1 ≤ c then 0 else 1)
  zero := by
    funext m
    show (if m.val < colH (P.mu 0) c then (1 : ℤ) else 0) - (if 1 ≤ c then 0 else 1) = 0
    rw [P.zero, colH_zero]
    have := m.2
    split_ifs <;> omega
  dom := by
    intro i m m' hmm
    have h0 : m.val ≤ m'.val := hmm
    show (if m'.val < colH (P.mu i) c then (1 : ℤ) else 0) - _ ≤ (if m.val < colH (P.mu i) c then (1 : ℤ) else 0) - _
    split_ifs <;> omega
  step := by
    intro i
    have hstep := P.step i
    by_cases hv : LL.vec i = true
    · rw [if_pos hv] at hstep ⊢
      have h1 := colH_strip hstep.1 c
      have h2 := strip_le_one hstep (P.dom _) c
      have h3 := hstrip_one (n := n) (colH (P.mu i.castSucc) c) (colH (P.mu i.succ) c) (if 1 ≤ c then 0 else 1)
        (colH_le _ _) (by omega) (by omega)
      have h4 : (if IsUsed P.mu c i then 1 else 0) = colH (P.mu i.succ) c - colH (P.mu i.castSucc) c := by
        unfold IsUsed
        split_ifs with h <;> omega
      rw [h4]; exact h3
    · rw [if_neg hv] at hstep ⊢
      have h1 := colH_strip hstep.1 c
      have h2 := strip_le_one hstep (P.dom _) c
      have h3 := hstrip_one (n := n) (colH (P.mu i.succ) c) (colH (P.mu i.castSucc) c) (if 1 ≤ c then 0 else 1)
        (colH_le _ _) (by omega) (by omega)
      have h4 : (if IsUsed P.mu c i then 1 else 0) = colH (P.mu i.castSucc) c - colH (P.mu i.succ) c := by
        unfold IsUsed
        split_ifs with h <;> omega
      rw [h4]; exact h3
section ColEst
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end ColEst
section Lift
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
abbrev Idx (N r : ℕ) (LL : Letters (Fin N)) (d : Fin N → ℕ) : Type :=
  {x : PPath r N LL d × (ℤ → Finset (Fin r)) // IsSt x.1.mu x.2}
end Lift
end Formalism.MainNotions.G.Joints.PlaneGramSpan


