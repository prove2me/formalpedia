-- Prove2me | solution 1 for BealCycle12.dual_frey_collision_and_mod3_dichotomy_all_p_ge17
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:47:53.352843+00:00
-- url     : https://prove2.me/submissions/2cb1ff54-4eb3-4907-a7a3-d1dd8b2bd60a

import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12

theorem solution :
    (∀ m v : Nat, 2 * m * v ≠ 1) ∧
    (∀ p : Nat, p ≥ 17 → p % 3 ≠ 0 → p % 3 = 1 ∨ p % 3 = 2) := by
  constructor
  · intro m v h
    have hmul : 2 * (m * v) = 1 := by
      rw [← Nat.mul_assoc]
      exact h
    cases hm : m * v with
    | zero =>
      rw [hm] at hmul
      exact Nat.noConfusion hmul
    | succ k =>
      rw [hm] at hmul
      have hge2 : 2 * (k + 1) ≥ 2 := by
        have : 2 * (k + 1) = 2 * k + 2 := Nat.mul_succ 2 k
        rw [this]
        exact Nat.le_add_left 2 (2 * k)
      rw [hmul] at hge2
      exact Nat.not_le_of_gt (by decide : 1 < 2) hge2
  · intro p _ hp3
    have hlt : p % 3 < 3 := Nat.mod_lt p (by decide)
    cases h : p % 3 with
    | zero => exact False.elim (hp3 h)
    | succ a =>
      cases a with
      | zero => exact Or.inl rfl
      | succ b =>
        cases b with
        | zero => exact Or.inr rfl
        | succ c =>
          rw [h] at hlt
          exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 c) hlt)
