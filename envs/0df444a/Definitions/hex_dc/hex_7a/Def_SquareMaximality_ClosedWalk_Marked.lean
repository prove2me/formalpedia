-- Prove2me | Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
-- name    : SquareMaximality_ClosedWalk_Marked
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:28:58.885521+00:00
-- url     : https://prove2.me/theorems/dc7ab40f-b643-5f28-9140-c5959f8514c7
-- title:
--   Marked
-- statement:
--   Definitions and structural lemmas for Marked, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Marked.lean

import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
import Theorems.hex_3c.hex_42.Thm_SquareMaximality_ClosedWalk_exists_hit_of_nonneg_of_le_endpoint
import Theorems.hex_0f.hex_9d.Thm_SquareMaximality_ClosedWalk_firstHit_eq_of_hit_of_minimal
import Theorems.hex_ee.hex_cf.Thm_SquareMaximality_ClosedWalk_firstHit_le_length
import Theorems.hex_57.hex_41.Thm_SquareMaximality_ClosedWalk_firstHit_reflectAt
import Theorems.hex_5a.hex_ac.Thm_SquareMaximality_ClosedWalk_firstHit_strict_minimal
import Theorems.hex_56.hex_fb.Thm_SquareMaximality_ClosedWalk_oneEndpoint_reflectAt
import Theorems.hex_da.hex_cc.Thm_SquareMaximality_ClosedWalk_oneEndpoint_reflectAt_of_bridge_of_hit
import Theorems.hex_16.hex_f6.Thm_SquareMaximality_ClosedWalk_onePosition_firstHit
import Theorems.hex_15.hex_e0.Thm_SquareMaximality_ClosedWalk_onePosition_reflectAt_of_le
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
def negateOne {n : ℕ} (γ : OneWord n) : OneWord n := fun i => !γ i
@[simp] theorem negateOne_involutive {n : ℕ} :
    Function.Involutive (negateOne : OneWord n → OneWord n) := by
  intro γ
  funext i
  simp [negateOne]
theorem oneStepAt_negateOne {n j : ℕ} (γ : OneWord n) :
    oneStepAt (negateOne γ) j = -oneStepAt γ j := by
  by_cases hj : j < n <;> simp [oneStepAt, negateOne, hj]
theorem onePosition_negateOne {n t : ℕ} (γ : OneWord n) :
    onePosition (negateOne γ) t = -onePosition γ t := by
  simp only [onePosition, oneStepAt_negateOne, Finset.sum_neg_distrib]
theorem oneEndpoint_negateOne {n : ℕ} (γ : OneWord n) :
    oneEndpoint (negateOne γ) = -oneEndpoint γ := by
  simp [oneEndpoint, onePosition_negateOne]
def midLevel (a : ℕ) (γ : OneWord (2 * a)) : ℤ :=
  ((positiveSet γ).card : ℤ) - a
theorem oneEndpoint_eq_two_mul_midLevel (a : ℕ) (γ : OneWord (2 * a)) :
    oneEndpoint γ = 2 * midLevel a γ := by
  rw [oneEndpoint_eq_card]
  simp only [midLevel]
  push_cast
  ring
theorem midLevel_mem_oneVisited (a : ℕ) (γ : OneWord (2 * a)) :
    midLevel a γ ∈ oneVisited γ := by
  let k := midLevel a γ
  by_cases hk : 0 ≤ k
  · apply mem_oneVisited.mpr
    apply exists_hit_of_nonneg_of_le_endpoint γ k hk
    rw [oneEndpoint_eq_two_mul_midLevel]
    dsimp only [k]
    omega
  · have hkneg : 0 ≤ -k := by omega
    have hle : -k ≤ oneEndpoint (negateOne γ) := by
      rw [oneEndpoint_negateOne, oneEndpoint_eq_two_mul_midLevel]
      dsimp only [k]
      omega
    rcases exists_hit_of_nonneg_of_le_endpoint (negateOne γ) (-k) hkneg hle with
      ⟨t, ht, hpos⟩
    apply mem_oneVisited.mpr
    refine ⟨t, ht, ?_⟩
    rw [onePosition_negateOne] at hpos
    omega
abbrev MarkedBridge (a : ℕ) :=
  Σ γ : { γ : OneWord (2 * a) // IsBridge γ },
    { k : ℤ // k ∈ oneVisited γ.1 }
def markedBridgeToWord (a : ℕ) : MarkedBridge a → OneWord (2 * a)
  | ⟨γ, k⟩ => reflectAt (firstHit γ.1 k.1 k.2) γ.1
def wordToMarkedBridge (a : ℕ) (δ : OneWord (2 * a)) : MarkedBridge a := by
  let k := midLevel a δ
  have hk : k ∈ oneVisited δ := midLevel_mem_oneVisited a δ
  let σ := firstHit δ k hk
  let γ := reflectAt σ δ
  have hbridge : IsBridge γ := by
    rw [IsBridge, oneEndpoint_reflectAt δ (firstHit_le_length δ k hk),
      onePosition_firstHit δ k hk, oneEndpoint_eq_two_mul_midLevel a δ]
    dsimp only [k]
    ring
  have hvisit : k ∈ oneVisited γ := by
    apply mem_oneVisited.mpr
    refine ⟨σ, firstHit_le_length δ k hk, ?_⟩
    rw [onePosition_reflectAt_of_le δ le_rfl, onePosition_firstHit]
  exact ⟨⟨γ, hbridge⟩, ⟨k, hvisit⟩⟩
theorem midLevel_eq_of_endpoint {a : ℕ} {δ : OneWord (2 * a)} {k : ℤ}
    (h : oneEndpoint δ = 2 * k) : midLevel a δ = k := by
  rw [oneEndpoint_eq_two_mul_midLevel] at h
  omega
theorem markedBridgeToWord_wordToMarkedBridge (a : ℕ) (δ : OneWord (2 * a)) :
    markedBridgeToWord a (wordToMarkedBridge a δ) = δ := by
  let k := midLevel a δ
  have hk : k ∈ oneVisited δ := midLevel_mem_oneVisited a δ
  let σ := firstHit δ k hk
  let γ := reflectAt σ δ
  have hvisit : k ∈ oneVisited γ := by
    apply mem_oneVisited.mpr
    refine ⟨σ, firstHit_le_length δ k hk, ?_⟩
    rw [onePosition_reflectAt_of_le δ le_rfl, onePosition_firstHit]
  have hfirst : firstHit γ k hvisit = σ := firstHit_reflectAt δ k hk hvisit
  change reflectAt (firstHit γ k hvisit) γ = δ
  rw [hfirst]
  exact reflectAt_involutive δ
theorem wordToMarkedBridge_markedBridgeToWord (a : ℕ) (x : MarkedBridge a) :
    wordToMarkedBridge a (markedBridgeToWord a x) = x := by
  rcases x with ⟨⟨γ, hbridge⟩, ⟨k, hk⟩⟩
  let σ := firstHit γ k hk
  let δ := reflectAt σ γ
  have hend : oneEndpoint δ = 2 * k := by
    exact oneEndpoint_reflectAt_of_bridge_of_hit (firstHit_le_length γ k hk)
      hbridge (onePosition_firstHit γ k hk)
  have hmid : midLevel a δ = k := midLevel_eq_of_endpoint hend
  have hkδ : k ∈ oneVisited δ := by
    apply mem_oneVisited.mpr
    refine ⟨σ, firstHit_le_length γ k hk, ?_⟩
    rw [onePosition_reflectAt_of_le γ le_rfl, onePosition_firstHit]
  have hfirst : firstHit δ k hkδ = σ := firstHit_reflectAt γ k hk hkδ
  have hword : reflectAt (firstHit δ k hkδ) δ = γ := by
    rw [hfirst]
    exact reflectAt_involutive γ
  have hkmid : midLevel a δ ∈ oneVisited δ := midLevel_mem_oneVisited a δ
  have hfirstmid : firstHit δ (midLevel a δ) hkmid = σ := by
    apply firstHit_eq_of_hit_of_minimal
    · exact firstHit_le_length γ k hk
    · calc
        onePosition δ σ = onePosition γ σ := onePosition_reflectAt_of_le γ le_rfl
        _ = k := onePosition_firstHit γ k hk
        _ = midLevel a δ := hmid.symm
    · intro t ht hpos
      have hpos' : onePosition γ t = k := by
        rw [← hmid, ← hpos]
        exact (onePosition_reflectAt_of_le γ (Nat.le_of_lt ht)).symm
      exact firstHit_strict_minimal γ k hk ht hpos'
  have hwordmid : reflectAt (firstHit δ (midLevel a δ) hkmid) δ = γ := by
    rw [hfirstmid]
    exact reflectAt_involutive γ
  change wordToMarkedBridge a δ = ⟨⟨γ, hbridge⟩, ⟨k, hk⟩⟩
  have hfst : (wordToMarkedBridge a δ).fst = ⟨γ, hbridge⟩ := by
    apply Subtype.ext
    change reflectAt (firstHit δ (midLevel a δ) _) δ = γ
    exact hwordmid
  apply Sigma.ext hfst
  · apply (Subtype.heq_iff_coe_eq (fun z => by
      have hw := congrArg Subtype.val hfst
      change (z ∈ oneVisited (wordToMarkedBridge a δ).fst.1) ↔ z ∈ oneVisited γ
      rw [hw])).2
    exact hmid
def markedBridgeEquivWord (a : ℕ) : MarkedBridge a ≃ OneWord (2 * a) where
  toFun := markedBridgeToWord a
  invFun := wordToMarkedBridge a
  left_inv := wordToMarkedBridge_markedBridgeToWord a
  right_inv := markedBridgeToWord_wordToMarkedBridge a
end ClosedWalk
end SquareMaximality


