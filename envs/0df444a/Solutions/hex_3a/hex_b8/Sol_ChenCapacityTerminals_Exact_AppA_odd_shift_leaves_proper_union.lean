-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.odd_shift_leaves_proper_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:59:16.622001+00:00
-- url     : https://prove2.me/submissions/5f76ebdb-b8f9-4116-bbee-5045da2edfa0

import Mathlib.Data.ZMod.Units
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (a : ℕ) (h : ℕ) (hodd : Odd h) (I : Finset (ZMod (2 ^ a)))
    (hne : I.Nonempty) (hprop : ∃ x, x ∉ I) :
    ∃ i ∈ I, i + (h : ZMod (2 ^ a)) ∉ I := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨x, hx⟩ := hprop
  have hcop : Nat.Coprime h (2 ^ a) := by
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_two_left.mpr hodd).symm
  have hu : IsUnit (h : ZMod (2 ^ a)) := (ZMod.unitOfCoprime h hcop).isUnit
  have hclosed : ∀ j : ℕ, i0 + (j : ZMod (2 ^ a)) * h ∈ I := by
    intro j
    induction j with
    | zero => simpa using hi0
    | succ j ih =>
      have := hcon _ ih
      push_cast
      rwa [add_mul, one_mul, ← add_assoc]
  obtain ⟨u, hu'⟩ := hu
  have := hclosed ((x - i0) * (u⁻¹ : (ZMod (2 ^ a))ˣ)).val
  rw [ZMod.natCast_zmod_val, ← hu', mul_assoc, Units.inv_mul, mul_one, add_sub_cancel] at this
  exact hx this
