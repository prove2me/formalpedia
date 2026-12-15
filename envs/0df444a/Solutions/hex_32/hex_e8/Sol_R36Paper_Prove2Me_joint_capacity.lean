-- Prove2me | solution 1 for R36Paper.Prove2Me.joint_capacity
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-15T13:01:11.573671+00:00
-- url     : https://prove2.me/submissions/8b8cbfde-38c4-47e5-8d19-1356bbcf6a07

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Definitions.hex_97.hex_a9.Def_R36Paper_Prove2Me_singletonCount
import Mathlib.Tactic

set_option autoImplicit false

open Finset
open scoped BigOperators

open R36Paper.Prove2Me

theorem solution {W : Type*} (L : Finset W) (p q : W → ℕ)
    (hp : (L.filter (fun s => p s = 1)).card ≤ 4)
    (hq : (L.filter (fun s => q s = 1)).card ≤ 4) :
    ∑ s ∈ L, singletonCount (p s) (q s) ≤ 8 := by
  classical
  have h1 : (∑ s ∈ L, (if p s = 1 then 1 else 0 : ℕ)) =
      (L.filter (fun s => p s = 1)).card := by
    rw [← sum_filter]
    simp
  have h2 : (∑ s ∈ L, (if q s = 1 then 1 else 0 : ℕ)) =
      (L.filter (fun s => q s = 1)).card := by
    rw [← sum_filter]
    simp
  simp only [singletonCount, sum_add_distrib, h1, h2]
  omega
