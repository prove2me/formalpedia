-- Prove2me | solution 1 for DiamondRigidity.sumFin_lt_of_le_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:42:11.83146+00:00
-- url     : https://prove2.me/submissions/341672d8-6355-4a5b-a487-e913c5eb991d

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → (∃ i, f i < g i) → sumFin n f < sumFin n g := by
  have mono : ∀ (n : Nat) (f g : Fin n → Nat), (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g := by
    intro n
    induction n with
    | zero => intro f g _; simp [sumFin]
    | succ n ih =>
      intro f g hle
      simp only [sumFin]
      have := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun j => hle _)
      have := hle ⟨n, Nat.lt_succ_self n⟩
      omega
  intro n
  induction n with
  | zero => intro f g _ ⟨i, _⟩; exact i.elim0
  | succ n ih =>
    intro f g hle ⟨i, hi⟩
    simp only [sumFin]
    by_cases h : i.val = n
    · have : f ⟨n, Nat.lt_succ_self n⟩ < g ⟨n, Nat.lt_succ_self n⟩ := by
        have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
        subst this; exact hi
      have := mono n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun j => hle _)
      omega
    · have hin : i.val < n := by omega
      have := ih (f := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (g := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun j => hle _) ⟨⟨i.val, hin⟩, hi⟩
      have := hle ⟨n, Nat.lt_succ_self n⟩
      omega
