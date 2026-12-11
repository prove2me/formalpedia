-- Prove2me | solution 2 for WeightedUnionClosed.totalWeight_le_len_mul_max
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:40:38.220674+00:00
-- url     : https://prove2.me/submissions/c6203517-fef5-42d2-ac69-46885fbeb2bb

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (prev : Nat) (pairs : List (Nat × Nat)) :
    totalWeight prev pairs ≤ pairs.length * maxLevelMass pairs := by
  induction pairs generalizing prev with
  | nil => simp [totalWeight, maxLevelMass]
  | cons tf rest ih =>
    rcases tf with ⟨t, f⟩
    simp only [totalWeight, maxLevelMass, List.length_cons]
    have h1 : (t - prev) * f ≤ t * f := Nat.mul_le_mul_right f (Nat.sub_le t prev)
    have h2 : t * f ≤ Nat.max (t * f) (maxLevelMass rest) := Nat.le_max_left _ _
    have h3 : totalWeight t rest ≤ rest.length * maxLevelMass rest := ih t
    have h4 : rest.length * maxLevelMass rest ≤ rest.length * Nat.max (t * f) (maxLevelMass rest) :=
      Nat.mul_le_mul_left rest.length (Nat.le_max_right _ _)
    have hstep : (rest.length + 1) * Nat.max (t * f) (maxLevelMass rest) =
        Nat.max (t * f) (maxLevelMass rest) + rest.length * Nat.max (t * f) (maxLevelMass rest) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hstep]
    exact Nat.add_le_add (Nat.le_trans h1 h2) (Nat.le_trans h3 h4)
