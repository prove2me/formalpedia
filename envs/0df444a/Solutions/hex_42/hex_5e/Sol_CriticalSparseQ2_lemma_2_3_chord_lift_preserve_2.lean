-- Prove2me | solution 2 for CriticalSparseQ2.lemma_2_3_chord_lift_preserve
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:07:30.765503+00:00
-- url     : https://prove2.me/submissions/1f1cd17e-59c1-4ec4-bbba-c23183bd50c2

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Theorems.hex_ea.hex_d2.Thm_CriticalSparseQ2_intSum_congr

open CriticalSparseQ2

theorem solution (d a b i j : Nat) (U : Nat → Nat → Int)
    (hne : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) (hij : i ≠ j) :
    rowDot (d + 1) (chordLift d a b U) i j = rowDot d U i j := by
  unfold rowDot
  simp only [intSum]
  have hprev : intSum d (fun k => chordLift d a b U i k * chordLift d a b U j k) = rowDot d U i j :=
    intSum_congr d _ _ (fun k hk => by simp [chordLift, hk])
  rw [hprev]
  have hlast : chordLift d a b U i d * chordLift d a b U j d = 0 := by
    by_cases hia : i = a
    · by_cases hjb : j = b
      · exact False.elim (hne (Or.inl ⟨hia, hjb⟩))
      · have hja : j ≠ a := fun h => hij (hia.trans h.symm)
        simp [chordLift, hia, hja, hjb]
    · by_cases hib : i = b
      · by_cases hja : j = a
        · exact False.elim (hne (Or.inr ⟨hib, hja⟩))
        · have hjb : j ≠ b := fun h => hij (hib.trans h.symm)
          simp [chordLift, hib, hja, hjb]
      · simp [chordLift, hia, hib]
  rw [hlast]
  unfold rowDot
  omega
