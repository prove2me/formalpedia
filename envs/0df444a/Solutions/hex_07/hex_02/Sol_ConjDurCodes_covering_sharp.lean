-- Prove2me | solution 1 for ConjDurCodes.covering_sharp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:28:47.079222+00:00
-- url     : https://prove2.me/submissions/bc6cb5f4-e6d1-4462-8670-4403688fc869

import Definitions.hex_1f.hex_ba.Def_conj_dur_codes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open ConjDurCodes

theorem solution (m : Nat) (hm : 3 ≤ m) :
    ∃ s : Fin (m + 1) → ZMod 2, ∀ p : Fin (2 ^ m) → Bool,
      ConjDurCodes.weight m p ≤ 1 → ConjDurCodes.syndrome m p ≠ s := by
  refine ⟨fun i => if i.val = 0 then 1 else 0, ?_⟩
  intro p hp hs
  -- last coordinate of the syndrome is the weight mod 2
  have hlast : syndrome m p (Fin.last m) = (weight m p : ZMod 2) := by
    simp only [syndrome, weight, Finset.sum_apply]
    have : ∀ j, (if p j = true then col m j else 0) (Fin.last m) = if p j = true then (1 : ZMod 2) else 0 := by
      intro j; split_ifs <;> simp [col]
    simp only [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 := congrFun hs (Fin.last m)
  rw [hlast] at h1
  have hne : (Fin.last m).val ≠ 0 := by simp; omega
  simp only [hne, if_false] at h1
  interval_cases hw : weight m p
  · -- weight zero: p is identically false
    have hp0 : ∀ j, p j = false := by
      intro j
      by_contra hj
      have : j ∈ Finset.univ.filter (fun j => p j = true) := by simp; simpa using hj
      have hpos : 0 < weight m p := Finset.card_pos.mpr ⟨j, this⟩
      omega
    have h0 := congrFun hs ⟨0, by omega⟩
    simp [syndrome, hp0] at h0
  · simp at h1
