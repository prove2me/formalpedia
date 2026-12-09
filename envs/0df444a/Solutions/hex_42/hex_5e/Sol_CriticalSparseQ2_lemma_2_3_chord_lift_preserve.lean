-- Prove2me | solution 1 for CriticalSparseQ2.lemma_2_3_chord_lift_preserve
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:37:54.509811+00:00
-- url     : https://prove2.me/submissions/93536404-4562-4c6e-a4cb-aa8230baa8c0

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open CriticalSparseQ2

theorem chord_congr_aux (d a b i j : Nat) (U : Nat → Nat → Int) :
    ∀ m, m ≤ d → intSum m (fun k => chordLift d a b U i k * chordLift d a b U j k)
      = intSum m (fun k => U i k * U j k) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    simp only [intSum]
    rw [ih (by omega)]
    simp [chordLift, show m < d by omega]

theorem chord_split_aux (d a b i j : Nat) (U : Nat → Nat → Int) :
    rowDot (d + 1) (chordLift d a b U) i j
      = rowDot d U i j + chordLift d a b U i d * chordLift d a b U j d := by
  unfold rowDot
  simp only [intSum]
  rw [chord_congr_aux d a b i j U d le_rfl]

theorem solution (d a b i j : Nat) (U : Nat → Nat → Int)
    (hne : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) (hij : i ≠ j) :
    rowDot (d + 1) (chordLift d a b U) i j = rowDot d U i j := by
  rw [chord_split_aux]
  have h0 : chordLift d a b U i d * chordLift d a b U j d = 0 := by
    simp only [chordLift, Nat.lt_irrefl, if_false, if_true]
    by_cases hia : i = a
    · have hjb : j ≠ b := fun h => hne (Or.inl ⟨hia, h⟩)
      have hja : j ≠ a := fun h => hij (hia.trans h.symm)
      simp [hja, hjb]
    · by_cases hib : i = b
      · have hja : j ≠ a := fun h => hne (Or.inr ⟨hib, h⟩)
        have hjb : j ≠ b := fun h => hij (hib.trans h.symm)
        simp [hja, hjb]
      · simp [hia, hib]
  rw [h0, add_zero]
