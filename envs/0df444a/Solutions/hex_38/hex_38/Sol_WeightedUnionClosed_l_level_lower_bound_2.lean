-- Prove2me | solution 2 for WeightedUnionClosed.l_level_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:41:09.394103+00:00
-- url     : https://prove2.me/submissions/9d29d385-4c32-40c3-8dad-e406b37470ab

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem tw_le : ∀ (pairs : List (Nat × Nat)) (prev : Nat),
    totalWeight prev pairs ≤ pairs.length * maxLevelMass pairs := by
  intro pairs
  induction pairs with
  | nil => intro prev; simp [totalWeight]
  | cons a rest ih =>
    intro prev
    obtain ⟨t, f⟩ := a
    have h1 : (t - prev) * f ≤ t * f := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 := ih t
    have h3 : t * f ≤ maxLevelMass ((t, f) :: rest) := by
      simp only [maxLevelMass]; exact Nat.le_max_left _ _
    have h4 : maxLevelMass rest ≤ maxLevelMass ((t, f) :: rest) := by
      simp only [maxLevelMass]; exact Nat.le_max_right _ _
    have h5 : rest.length * maxLevelMass rest ≤ rest.length * maxLevelMass ((t, f) :: rest) :=
      Nat.mul_le_mul_left _ h4
    simp only [totalWeight, List.length_cons]
    rw [Nat.succ_mul]
    omega

theorem solution (pairs : List (Nat × Nat)) (p q hitMax : Nat)
    (hhit : p * maxLevelMass pairs ≤ q * hitMax) :
    p * totalWeight 0 pairs ≤ pairs.length * (q * hitMax) := by
  have h := tw_le pairs 0
  calc p * totalWeight 0 pairs ≤ p * (pairs.length * maxLevelMass pairs) := Nat.mul_le_mul_left _ h
    _ = pairs.length * (p * maxLevelMass pairs) := by rw [Nat.mul_left_comm]
    _ ≤ pairs.length * (q * hitMax) := Nat.mul_le_mul_left _ hhit
