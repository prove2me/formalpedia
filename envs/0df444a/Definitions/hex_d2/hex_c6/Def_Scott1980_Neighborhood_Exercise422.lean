-- Prove2me | Definitions.hex_d2.hex_c6.Def_Scott1980_Neighborhood_Exercise422
-- name    : Scott1980_Neighborhood_Exercise422
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:21:52.190785+00:00
-- url     : https://prove2.me/theorems/d2c6b704-9d09-4a7a-a384-1c82a3964188
-- title:
--   Exercise422
-- statement:
--   Definitions and structural lemmas for Exercise422, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise422.lean

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
import Theorems.hex_57.hex_d0.Thm_Scott1980_Neighborhood_Exercise414_lfpSet_subset

set_option autoImplicit true
namespace Scott1980.Neighborhood.Exercise422
open Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {M : Type*} (zero : M) (succ : M → M)
def genOp (x : Set M) : Set M := {zero} ∪ succ '' x
def nats : Set M := lfpSet (genOp zero succ)
theorem zero_mem_nats : zero ∈ nats zero succ := by
  intro x hx
  exact hx (Or.inl rfl)
theorem succ_mem_nats {n : M} (hn : n ∈ nats zero succ) : succ n ∈ nats zero succ := by
  intro x hx
  exact hx (Or.inr ⟨n, hn x hx, rfl⟩)
theorem nats_induction (s : Set M) (h0 : zero ∈ s) (hsucc : ∀ n ∈ s, succ n ∈ s) :
    nats zero succ ⊆ s := by
  apply lfpSet_subset (genOp zero succ)
  rintro x (rfl | ⟨n, hn, rfl⟩)
  · exact h0
  · exact hsucc n hn
abbrev Nat' : Type _ := {m : M // m ∈ nats zero succ}
def subZero : Nat' zero succ := ⟨zero, zero_mem_nats zero succ⟩
def subSucc (n : Nat' zero succ) : Nat' zero succ := ⟨succ n.1, succ_mem_nats zero succ n.2⟩
def peanoSub (hzero : ∀ n, zero ≠ succ n) (hinj : Function.Injective succ) :
    PeanoModel (Nat' zero succ) where
  zero := subZero zero succ
  succ := subSucc zero succ
  zero_ne_succ n h := hzero n.1 (Subtype.ext_iff.mp h)
  succ_injective a b h := Subtype.ext (hinj (Subtype.ext_iff.mp h))
  induction s h0 hstep := by
    -- pull `s` back to a subset of `N*`, show it is closed under `0`/`⁺`, apply `nats_induction`
    intro n
    have hsub : nats zero succ ⊆
        {m | ∃ h : m ∈ nats zero succ, (⟨m, h⟩ : Nat' zero succ) ∈ s} := by
      apply nats_induction zero succ
      · exact ⟨zero_mem_nats zero succ, h0⟩
      · rintro m ⟨hmnat, hms⟩
        exact ⟨succ_mem_nats zero succ hmnat, hstep ⟨m, hmnat⟩ hms⟩
    obtain ⟨_, hns⟩ := hsub n.2
    exact hns
def natPeano : PeanoModel ℕ where
  zero := 0
  succ := Nat.succ
  zero_ne_succ n := (Nat.succ_ne_zero n).symm
  succ_injective := Nat.succ_injective
  induction s h0 hstep := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih => exact hstep k ih
end Scott1980.Neighborhood.Exercise422


