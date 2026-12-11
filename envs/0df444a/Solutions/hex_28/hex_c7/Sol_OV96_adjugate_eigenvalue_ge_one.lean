-- Prove2me | solution 1 for OV96.adjugate_eigenvalue_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:15:17.255097+00:00
-- url     : https://prove2.me/submissions/95e09ae0-8b61-41c6-91df-c9aecc22c738

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (k : Nat) (xs : List Int) (h : allGeOne xs) :
    1 ≤ prodList (eraseAt k xs) := by
  have key : ∀ xs : List Int, allGeOne xs → 1 ≤ prodList xs := by
    intro xs; induction xs with
    | nil => intro _; simp [prodList]
    | cons x tl ih => intro h; obtain ⟨h1, h2⟩ := h; have := ih h2; simp only [prodList]; have := Int.mul_le_mul h1 this (by omega) (by omega); omega
  induction xs generalizing k with
  | nil => simp [eraseAt, prodList]
  | cons x tl ih =>
    obtain ⟨h1, h2⟩ := h
    cases k with
    | zero => simpa [eraseAt] using key tl h2
    | succ k => simp only [eraseAt, prodList]; have := ih k h2; have := Int.mul_le_mul h1 this (by omega) (by omega); omega
