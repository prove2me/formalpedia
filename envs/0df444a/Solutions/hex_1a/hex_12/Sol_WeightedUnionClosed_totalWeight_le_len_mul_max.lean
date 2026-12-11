-- Prove2me | solution 1 for WeightedUnionClosed.totalWeight_le_len_mul_max
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:39:18.707969+00:00
-- url     : https://prove2.me/submissions/61137dc0-5568-40a2-9b2d-70ea4f199b87

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (prev : Nat) (pairs : List (Nat × Nat)) :
    totalWeight prev pairs ≤ pairs.length * maxLevelMass pairs := by
  induction pairs generalizing prev with
  | nil => simp [totalWeight]
  | cons h rest ih =>
    obtain ⟨t, f⟩ := h
    simp only [totalWeight, maxLevelMass, List.length_cons]
    have h1 : (t - prev) * f ≤ Nat.max (t * f) (maxLevelMass rest) :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.le_max_left _ _)
    have h2 : rest.length * maxLevelMass rest ≤ rest.length * Nat.max (t * f) (maxLevelMass rest) :=
      Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
    have h3 := ih t
    rw [Nat.succ_mul]
    omega
