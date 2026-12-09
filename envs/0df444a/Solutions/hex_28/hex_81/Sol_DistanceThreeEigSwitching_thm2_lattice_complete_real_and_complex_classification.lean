-- Prove2me | solution 1 for DistanceThreeEigSwitching.thm2_lattice_complete_real_and_complex_classification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:23:59.874684+00:00
-- url     : https://prove2.me/submissions/c32b8d3c-14dc-44e0-bec0-79138db574bd

import Definitions.hex_76.hex_0b.Def_DistanceThreeEigSwitchingCore_87HTDY
import Theorems.hex_2d.hex_cf.Thm_DistanceThreeEigSwitching_mul_ge_two_sub_two
import Theorems.hex_4f.hex_0f.Thm_DistanceThreeEigSwitching_quad_strict_ge_five

open DistanceThreeEigSwitching

theorem solution :
    (3 * (4 - 2) * 2 * (4 - 2) = 2 * 4 * (4 - 1)) ∧
    (3 * (6 - 2) * 1 * (6 - 1) = 2 * 6 * (6 - 1)) ∧
    (∀ t : Nat, t ≥ 3 → (3 * (t - 2) * (t - 1) = 2 * t * (t - 1) ↔ t = 6)) ∧
    (∀ t : Nat, t ≥ 3 → (3 * (t - 2) * (t - 1) ≥ 2 * t * (t - 1) ↔ t ≥ 6)) ∧
    (∀ t p : Nat, t ≥ 5 → p ≥ 2 → 2 * p ≤ t → 3 * (t - 2) * p * (t - p) > 2 * t * (t - 1)) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro t ht
    constructor
    · intro h
      have h1 : t - 1 > 0 := by omega
      have h2 : 3 * (t - 2) = 2 * t := Nat.eq_of_mul_eq_mul_right h1 h
      omega
    · intro h; subst h; rfl
  · intro t ht
    constructor
    · intro h
      if h6 : t ≥ 6 then
        exact h6
      else
        have hcases : t = 3 ∨ t = 4 ∨ t = 5 := by omega
        rcases hcases with rfl | rfl | rfl <;> omega
    · intro h6
      have hmul : 3 * (t - 2) ≥ 2 * t := by omega
      exact Nat.mul_le_mul_right (t - 1) hmul
  · intro t p ht hp h2p
    have hsub : t - p ≥ 2 := by omega
    have hq : p * (t - p) ≥ 2 * (t - 2) := mul_ge_two_sub_two t p hp hsub
    have h1 : 3 * (t - 2) * (p * (t - p)) ≥ 3 * (t - 2) * (2 * (t - 2)) :=
      Nat.mul_le_mul_left (3 * (t - 2)) hq
    have h2 : 3 * (t - 2) * (2 * (t - 2)) = 6 * (t - 2) * (t - 2) := by
      calc 3 * (t - 2) * (2 * (t - 2))
          = 3 * (t - 2) * 2 * (t - 2) := (Nat.mul_assoc (3 * (t - 2)) 2 (t - 2)).symm
        _ = (3 * 2) * (t - 2) * (t - 2) := by rw [Nat.mul_right_comm 3 (t - 2) 2]
        _ = 6 * (t - 2) * (t - 2) := rfl
    have h3 : 6 * (t - 2) * (t - 2) > 2 * t * (t - 1) := quad_strict_ge_five t ht
    have h4 : 3 * (t - 2) * p * (t - p) = 3 * (t - 2) * (p * (t - p)) :=
      Nat.mul_assoc (3 * (t - 2)) p (t - p)
    omega
