-- Prove2me | Definitions.hex_8d.hex_59.Def_Scott1980_Neighborhood_Exercise123
-- name    : Scott1980_Neighborhood_Exercise123
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:29:06.611855+00:00
-- url     : https://prove2.me/theorems/8d5972d3-a738-55cc-b531-90aa170fc317
-- title:
--   Exercise123
-- statement:
--   Definitions and structural lemmas for Exercise123, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise123.lean

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_cc.hex_34.Thm_Scott1980_Neighborhood_NeighborhoodSystem_interUpTo_subset
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


set_option autoImplicit true
namespace Scott1980.Neighborhood
namespace NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
theorem interUpTo_antitone (X : ℕ → Set α) {j k : ℕ} (h : j ≤ k) :
    V.interUpTo X k ⊆ V.interUpTo X j := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · rw [h']
    · exact Set.inter_subset_left.trans (ih (Nat.lt_succ_iff.mp h'))
end NeighborhoodSystem
namespace Exercise123
open NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α) (enum : ℕ → Set α) [DecidablePred V.mem]
def state : ℕ → Set α × Set α
  | 0 => (enum 0, V.master ∩ enum 0)
  | (n + 1) =>
      if V.mem ((state n).2 ∩ enum (n + 1)) then
        (enum (n + 1), (state n).2 ∩ enum (n + 1))
      else
        state n
def Y (n : ℕ) : Set α := (state V enum n).1
def acc (n : ℕ) : Set α := (state V enum n).2
abbrev cond (n : ℕ) : Prop := V.mem (acc V enum n ∩ enum (n + 1))
@[simp] theorem Y_zero : Y V enum 0 = enum 0 := rfl
@[simp] theorem acc_zero : acc V enum 0 = V.master ∩ enum 0 := rfl
theorem state_succ (n : ℕ) :
    state V enum (n + 1) =
      if cond V enum n then (enum (n + 1), acc V enum n ∩ enum (n + 1)) else state V enum n :=
  rfl
theorem Y_succ_pos {n : ℕ} (h : cond V enum n) : Y V enum (n + 1) = enum (n + 1) := by
  show (state V enum (n + 1)).1 = enum (n + 1)
  rw [state_succ, if_pos h]
theorem Y_succ_neg {n : ℕ} (h : ¬ cond V enum n) : Y V enum (n + 1) = Y V enum n := by
  show (state V enum (n + 1)).1 = (state V enum n).1
  rw [state_succ, if_neg h]
theorem acc_succ_pos {n : ℕ} (h : cond V enum n) :
    acc V enum (n + 1) = acc V enum n ∩ enum (n + 1) := by
  show (state V enum (n + 1)).2 = acc V enum n ∩ enum (n + 1)
  rw [state_succ, if_pos h]
theorem acc_succ_neg {n : ℕ} (h : ¬ cond V enum n) :
    acc V enum (n + 1) = acc V enum n := by
  show (state V enum (n + 1)).2 = (state V enum n).2
  rw [state_succ, if_neg h]
theorem acc_eq_interUpTo : ∀ n, acc V enum n = V.interUpTo (Y V enum) (n + 1) := by
  intro n
  induction n with
  | zero =>
    rw [acc_zero, interUpTo_succ, interUpTo_zero, Y_zero]
  | succ n ih =>
    rw [interUpTo_succ, ← ih]
    by_cases h : cond V enum n
    · rw [acc_succ_pos V enum h, Y_succ_pos V enum h]
    · rw [acc_succ_neg V enum h, Y_succ_neg V enum h]
      have hsub : acc V enum n ⊆ Y V enum n := by
        rw [ih]; exact V.interUpTo_subset (Y V enum) (Nat.lt_succ_self n)
      rw [Set.inter_eq_left.mpr hsub]
variable (henum : ∀ n, V.mem (enum n))
include henum
theorem acc_mem : ∀ n, V.mem (acc V enum n) := by
  intro n
  induction n with
  | zero =>
    rw [acc_zero, Set.inter_eq_right.mpr (V.sub_master (henum 0))]
    exact henum 0
  | succ n ih =>
    by_cases h : cond V enum n
    · rw [acc_succ_pos V enum h]; exact h
    · rw [acc_succ_neg V enum h]; exact ih
theorem mem_interUpTo_Y : ∀ n, V.mem (V.interUpTo (Y V enum) n) := by
  intro n
  cases n with
  | zero => rw [interUpTo_zero]; exact V.master_mem
  | succ n => rw [← acc_eq_interUpTo V enum]; exact acc_mem V enum henum n
def greedyElement : V.Element where
  mem X := V.mem X ∧ ∃ n, V.interUpTo (Y V enum) n ⊆ X
  sub h := h.1
  master_mem := ⟨V.master_mem, 0, by rw [interUpTo_zero]⟩
  inter_mem := by
    rintro X X' ⟨hX, n, hn⟩ ⟨hX', m, hm⟩
    have hsub : V.interUpTo (Y V enum) (max n m) ⊆ X ∩ X' :=
      Set.subset_inter
        ((V.interUpTo_antitone (Y V enum) (le_max_left n m)).trans hn)
        ((V.interUpTo_antitone (Y V enum) (le_max_right n m)).trans hm)
    exact ⟨V.inter_mem hX hX' (mem_interUpTo_Y V enum henum (max n m)) hsub, max n m, hsub⟩
  up_mem := by
    rintro X X' ⟨_, n, hn⟩ hX' hsub
    exact ⟨hX', n, hn.trans hsub⟩
variable (hsurj : ∀ {X : Set α}, V.mem X → ∃ n, enum n = X)
include hsurj
end Exercise123
end Scott1980.Neighborhood


