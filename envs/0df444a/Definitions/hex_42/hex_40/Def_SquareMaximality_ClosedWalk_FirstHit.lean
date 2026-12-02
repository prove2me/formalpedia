-- Prove2me | Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
-- name    : SquareMaximality_ClosedWalk_FirstHit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:24:16.305532+00:00
-- url     : https://prove2.me/theorems/424017fc-392b-592c-bb06-86452031f06f
-- title:
--   First Hit
-- statement:
--   Definitions and structural lemmas for First Hit, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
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
def dropLast {n : ℕ} (γ : OneWord (n + 1)) : OneWord n := fun i => γ i.castSucc
def hitTimes {n : ℕ} (γ : OneWord n) (k : ℤ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun t => onePosition γ t = k
@[simp] theorem mem_hitTimes {n : ℕ} {γ : OneWord n} {k : ℤ} {t : ℕ} :
    t ∈ hitTimes γ k ↔ t ≤ n ∧ onePosition γ t = k := by
  simp [hitTimes]
theorem hitTimes_nonempty {n : ℕ} {γ : OneWord n} {k : ℤ}
    (hk : k ∈ oneVisited γ) : (hitTimes γ k).Nonempty := by
  rcases mem_oneVisited.mp hk with ⟨t, ht, hpos⟩
  exact ⟨t, mem_hitTimes.mpr ⟨ht, hpos⟩⟩
def firstHit {n : ℕ} (γ : OneWord n) (k : ℤ) (hk : k ∈ oneVisited γ) : ℕ :=
  (hitTimes γ k).min' (hitTimes_nonempty hk)
end ClosedWalk
end SquareMaximality


