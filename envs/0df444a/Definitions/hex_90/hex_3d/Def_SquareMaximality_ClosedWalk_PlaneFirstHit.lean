-- Prove2me | Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
-- name    : SquareMaximality_ClosedWalk_PlaneFirstHit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:32:53.595352+00:00
-- url     : https://prove2.me/theorems/903d9ae4-1698-53ee-a0c3-a47b12ef52a6
-- title:
--   Plane First Hit
-- statement:
--   Definitions and structural lemmas for Plane First Hit, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
import Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
import Theorems.hex_ad.hex_be.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_fst
import Theorems.hex_2c.hex_74.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_snd
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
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
@[simp] theorem mem_visitedX {n : ℕ} {ω : Word n} {k : ℤ} :
    k ∈ visitedX ω ↔ ∃ t ≤ n, (position ω t).1 = k := by
  constructor
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    exact ⟨t, by simpa using ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨position ω t, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨t, by simp; omega, rfl⟩
def xHitTimes {n : ℕ} (ω : Word n) (k : ℤ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun t => (position ω t).1 = k
@[simp] theorem mem_xHitTimes {n : ℕ} {ω : Word n} {k : ℤ} {t : ℕ} :
    t ∈ xHitTimes ω k ↔ t ≤ n ∧ (position ω t).1 = k := by
  simp [xHitTimes]
theorem xHitTimes_nonempty {n : ℕ} {ω : Word n} {k : ℤ}
    (hk : k ∈ visitedX ω) : (xHitTimes ω k).Nonempty := by
  rcases mem_visitedX.mp hk with ⟨t, ht, hpos⟩
  exact ⟨t, mem_xHitTimes.mpr ⟨ht, hpos⟩⟩
def firstHitX {n : ℕ} (ω : Word n) (k : ℤ) (hk : k ∈ visitedX ω) : ℕ :=
  (xHitTimes ω k).min' (xHitTimes_nonempty hk)
def takeWord {n t : ℕ} (ω : Word n) (ht : t ≤ n) : Word t :=
  fun i => ω ⟨i.1, lt_of_lt_of_le i.2 ht⟩
end ClosedWalk
end SquareMaximality


