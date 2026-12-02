-- Prove2me | Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
-- name    : SquareMaximality_ClosedWalk_PlaneMarked
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:37:24.65093+00:00
-- url     : https://prove2.me/theorems/2b2c6831-303b-5757-8aa2-b62cf766f183
-- title:
--   Plane Marked
-- statement:
--   Definitions and structural lemmas for Plane Marked, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneMarked.lean

import Definitions.hex_de.hex_90.Def_SquareMaximality_ClosedWalk_VerticalCount
import Theorems.hex_c6.hex_f5.Thm_SquareMaximality_ClosedWalk_exists_x_hit_of_nonneg_of_le_total
import Theorems.hex_77.hex_c0.Thm_SquareMaximality_ClosedWalk_firstHitX_eq_of_hit_of_minimal
import Theorems.hex_53.hex_22.Thm_SquareMaximality_ClosedWalk_firstHitX_le_length
import Theorems.hex_60.hex_1f.Thm_SquareMaximality_ClosedWalk_firstHitX_reflectXAt
import Theorems.hex_45.hex_89.Thm_SquareMaximality_ClosedWalk_firstHitX_strict_minimal
import Theorems.hex_ad.hex_e3.Thm_SquareMaximality_ClosedWalk_position_firstHitX
import Theorems.hex_09.hex_32.Thm_SquareMaximality_ClosedWalk_position_reflectXAt_of_le
import Theorems.hex_49.hex_0a.Thm_SquareMaximality_ClosedWalk_position_reflectXAt_zero_fst
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
import Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
import Theorems.hex_ad.hex_be.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_fst
import Theorems.hex_2c.hex_74.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_snd
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_2b.hex_e5.Thm_SquareMaximality_ClosedWalk_total_reflectXAt_fst
import Theorems.hex_e8.hex_ba.Thm_SquareMaximality_ClosedWalk_total_reflectXAt_snd
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_fst
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_snd
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
def midX (a : ℕ) (ω : Word (2 * a)) : ℤ := ((firstSignSet ω).card : ℤ) - a
theorem total_fst_eq_two_mul_midX_of_verticalZero {a : ℕ} {ω : Word (2 * a)}
    (hy : VerticalZero ω) : (total ω).1 = 2 * midX a ω := by
  calc
    (total ω).1 = (total ω).1 + (total ω).2 := by rw [hy]; simp
    _ = ∑ i, signValue (stepSignEquiv (ω i)).1 := (first_sign_sum_eq ω).symm
    _ = 2 * ((firstSignSet ω).card : ℤ) - (2 * a : ℕ) := first_sign_sum_card ω
    _ = 2 * midX a ω := by simp only [midX]; push_cast; ring
theorem midX_mem_visitedX {a : ℕ} {ω : Word (2 * a)} (hy : VerticalZero ω) :
    midX a ω ∈ visitedX ω := by
  let k := midX a ω
  by_cases hk : 0 ≤ k
  · apply mem_visitedX.mpr
    apply exists_x_hit_of_nonneg_of_le_total ω k hk
    rw [total_fst_eq_two_mul_midX_of_verticalZero hy]
    dsimp only [k]
    omega
  · have hk' : 0 ≤ -k := by omega
    have hle : -k ≤ (total (reflectXAt 0 ω)).1 := by
      rw [total_reflectXAt_fst ω (Nat.zero_le _), position_zero,
        total_fst_eq_two_mul_midX_of_verticalZero hy]
      dsimp only [k]
      omega
    rcases exists_x_hit_of_nonneg_of_le_total (reflectXAt 0 ω) (-k) hk' hle with
      ⟨t, ht, hpos⟩
    apply mem_visitedX.mpr
    refine ⟨t, ht, ?_⟩
    rw [position_reflectXAt_zero_fst] at hpos
    omega
abbrev MarkedClosedX (a : ℕ) :=
  Σ ω : { ω : Word (2 * a) // IsClosed ω }, { k : ℤ // k ∈ visitedX ω.1 }
def markedClosedXToVerticalZero (a : ℕ) :
    MarkedClosedX a → { ω : Word (2 * a) // VerticalZero ω }
  | ⟨ω, k⟩ => ⟨reflectXAt (firstHitX ω.1 k.1 k.2) ω.1, by
      rw [VerticalZero, total_reflectXAt_snd]
      have h := ω.2
      exact congrArg Prod.snd h⟩
def verticalZeroToMarkedClosedX (a : ℕ)
    (δ : { δ : Word (2 * a) // VerticalZero δ }) : MarkedClosedX a := by
  let k := midX a δ.1
  have hk : k ∈ visitedX δ.1 := midX_mem_visitedX δ.2
  let σ := firstHitX δ.1 k hk
  let ω := reflectXAt σ δ.1
  have hclosed : IsClosed ω := by
    apply Prod.ext
    · change (total ω).1 = 0
      rw [total_reflectXAt_fst δ.1 (firstHitX_le_length δ.1 k hk),
        position_firstHitX δ.1 k hk, total_fst_eq_two_mul_midX_of_verticalZero δ.2]
      dsimp only [k]
      ring
    · change (total ω).2 = 0
      rw [total_reflectXAt_snd]
      exact δ.2
  have hvisit : k ∈ visitedX ω := by
    apply mem_visitedX.mpr
    refine ⟨σ, firstHitX_le_length δ.1 k hk, ?_⟩
    rw [position_reflectXAt_of_le δ.1 le_rfl, position_firstHitX]
  exact ⟨⟨ω, hclosed⟩, ⟨k, hvisit⟩⟩
theorem markedClosedXToVerticalZero_verticalZeroToMarkedClosedX (a : ℕ)
    (δ : { δ : Word (2 * a) // VerticalZero δ }) :
    markedClosedXToVerticalZero a (verticalZeroToMarkedClosedX a δ) = δ := by
  apply Subtype.ext
  let k := midX a δ.1
  have hk : k ∈ visitedX δ.1 := midX_mem_visitedX δ.2
  let σ := firstHitX δ.1 k hk
  let ω := reflectXAt σ δ.1
  have hvisit : k ∈ visitedX ω := by
    apply mem_visitedX.mpr
    refine ⟨σ, firstHitX_le_length δ.1 k hk, ?_⟩
    rw [position_reflectXAt_of_le δ.1 le_rfl, position_firstHitX]
  have hfirst : firstHitX ω k hvisit = σ := firstHitX_reflectXAt δ.1 k hk hvisit
  change reflectXAt (firstHitX ω k hvisit) ω = δ.1
  rw [hfirst]
  exact reflectXAt_involutive δ.1
theorem midX_eq_of_total {a : ℕ} {δ : Word (2 * a)} {k : ℤ}
    (hy : VerticalZero δ) (hx : (total δ).1 = 2 * k) : midX a δ = k := by
  rw [total_fst_eq_two_mul_midX_of_verticalZero hy] at hx
  omega
theorem verticalZeroToMarkedClosedX_markedClosedXToVerticalZero (a : ℕ)
    (x : MarkedClosedX a) :
    verticalZeroToMarkedClosedX a (markedClosedXToVerticalZero a x) = x := by
  rcases x with ⟨⟨ω, hclosed⟩, ⟨k, hk⟩⟩
  let σ := firstHitX ω k hk
  let δ := reflectXAt σ ω
  have hy : VerticalZero δ := by
    rw [VerticalZero, total_reflectXAt_snd]
    exact congrArg Prod.snd hclosed
  have hx : (total δ).1 = 2 * k := by
    rw [total_reflectXAt_fst ω (firstHitX_le_length ω k hk),
      position_firstHitX ω k hk]
    have hx0 : (total ω).1 = 0 := congrArg Prod.fst hclosed
    rw [hx0]
    ring
  have hmid : midX a δ = k := midX_eq_of_total hy hx
  have hkδ : k ∈ visitedX δ := by
    apply mem_visitedX.mpr
    refine ⟨σ, firstHitX_le_length ω k hk, ?_⟩
    rw [position_reflectXAt_of_le ω le_rfl, position_firstHitX]
  have hkmid : midX a δ ∈ visitedX δ := midX_mem_visitedX hy
  have hfirstmid : firstHitX δ (midX a δ) hkmid = σ := by
    apply firstHitX_eq_of_hit_of_minimal
    · exact firstHitX_le_length ω k hk
    · calc
        (position δ σ).1 = (position ω σ).1 :=
          congrArg Prod.fst (position_reflectXAt_of_le ω le_rfl)
        _ = k := position_firstHitX ω k hk
        _ = midX a δ := hmid.symm
    · intro t ht hpos
      have hpos' : (position ω t).1 = k := by
        rw [← hmid, ← hpos]
        exact congrArg Prod.fst (position_reflectXAt_of_le ω (Nat.le_of_lt ht)).symm
      exact firstHitX_strict_minimal ω k hk ht hpos'
  have hwordmid : reflectXAt (firstHitX δ (midX a δ) hkmid) δ = ω := by
    rw [hfirstmid]
    exact reflectXAt_involutive ω
  change verticalZeroToMarkedClosedX a ⟨δ, hy⟩ = ⟨⟨ω, hclosed⟩, ⟨k, hk⟩⟩
  have hfst : (verticalZeroToMarkedClosedX a ⟨δ, hy⟩).fst = ⟨ω, hclosed⟩ := by
    apply Subtype.ext
    change reflectXAt (firstHitX δ (midX a δ) _) δ = ω
    exact hwordmid
  apply Sigma.ext hfst
  · apply (Subtype.heq_iff_coe_eq (fun z => by
      have hw := congrArg Subtype.val hfst
      change (z ∈ visitedX (verticalZeroToMarkedClosedX a ⟨δ, hy⟩).fst.1) ↔
        z ∈ visitedX ω
      rw [hw])).2
    exact hmid
def markedClosedXEquivVerticalZero (a : ℕ) :
    MarkedClosedX a ≃ { ω : Word (2 * a) // VerticalZero ω } where
  toFun := markedClosedXToVerticalZero a
  invFun := verticalZeroToMarkedClosedX a
  left_inv := verticalZeroToMarkedClosedX_markedClosedXToVerticalZero a
  right_inv := markedClosedXToVerticalZero_verticalZeroToMarkedClosedX a
def closedSubtypeEquivMem (n : ℕ) :
    { ω : Word n // IsClosed ω } ≃ { ω : Word n // ω ∈ closedWords n } where
  toFun ω := ⟨ω.1, mem_closedWords.mpr ω.2⟩
  invFun ω := ⟨ω.1, mem_closedWords.mp ω.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end ClosedWalk
end SquareMaximality


