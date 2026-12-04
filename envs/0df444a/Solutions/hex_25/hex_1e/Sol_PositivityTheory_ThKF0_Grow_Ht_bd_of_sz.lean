-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.Ht.bd_of_sz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:42:29.454174+00:00
-- url     : https://prove2.me/submissions/bfefcbcf-a4ea-44c5-85b6-3b67e8870f65

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Theorems.hex_7c.hex_02.Thm_PositivityTheory_ThKF0_Grow_Ht_inf_mul
import Theorems.hex_81.hex_9b.Thm_PositivityTheory_ThKF0_Grow_Ht_inf_sum
import Theorems.hex_f0.hex_0d.Thm_PositivityTheory_ThKF0_Grow_Ht_intF_mul
import Theorems.hex_fe.hex_5d.Thm_PositivityTheory_ThKF0_Grow_Ht_intF_sum
import Theorems.hex_19.hex_f8.Thm_PositivityTheory_ThKF0_Grow_Ht_crd_apply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF0.Grow.Ht
theorem _root_.solution {s : Pt F κ →ₗ[AF F] Pt F κ} {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, Sz m c (crd F κ (s ((crd F κ).symm (Pi.single j 1))) i)) : Bd s m (Fintype.card (κ ⊕ κ) * c) := by
  refine ⟨fun w hw => ?_, fun w => ?_⟩
  · have hw' : ∀ j, IntF (crd F κ w j) := by
      rintro (j | j)
      exacts [hw.1 j, hw.2 j]
    have : ∀ i, IntF (crd F κ ((m : AF F) • s w) i) := fun i => by
      rw [map_smul, Pi.smul_apply, crd_apply, smul_eq_mul, Finset.mul_sum]
      refine intF_sum fun j => ?_
      rw [mul_left_comm]
      exact intF_mul (hw' j) (h i j).2
    exact ⟨fun i => this (Sum.inl i), fun i => this (Sum.inr i)⟩
  · let z : κ ⊕ κ → mixedEmbedding.mixedSpace F := fun i =>
      ∑ j, Sum.elim w.1 w.2 j * evH (crd F κ (s ((crd F κ).symm (Pi.single j 1))) i)
    have hz : ∀ i, crd F κ (s (emb w)) i = inf (z i) := fun i => by
      rw [crd_apply, ← inf_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← inf_mul]
      rcases j with j | j <;> rfl
    have hn : ∀ i, ‖z i‖ ≤ Fintype.card (κ ⊕ κ) * c * ‖w‖ := fun i => by
      refine (norm_sum_le_of_le (n := fun _ => ‖w‖ * c) _ fun j _ => (norm_mul_le _ _).trans
        (mul_le_mul ?_ (h i j).1 (norm_nonneg _) (norm_nonneg _))).trans (le_of_eq ?_)
      · rcases j with j | j
        exacts [(norm_le_pi_norm w.1 j).trans (norm_fst_le w), (norm_le_pi_norm w.2 j).trans (norm_snd_le w)]
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h0 : 0 ≤ Fintype.card (κ ⊕ κ) * c * ‖w‖ := by positivity
    exact ⟨(fun i => z (Sum.inl i), fun i => z (Sum.inr i)),
      Prod.ext (funext fun i => hz (Sum.inl i)) (funext fun i => hz (Sum.inr i)),
      max_le ((pi_norm_le_iff_of_nonneg h0).2 fun i => hn _) ((pi_norm_le_iff_of_nonneg h0).2 fun i => hn _)⟩
end PositivityTheory.ThKF0.Grow.Ht
