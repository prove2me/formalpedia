-- Prove2me | solution 1 for TwoPathSNFCycleSquare.thm1_unimodular_minor_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:29:33.863467+00:00
-- url     : https://prove2.me/submissions/4b20c02c-e996-4c5c-9390-09fe47751dd7

import Definitions.hex_99.hex_b3.Def_TwoPathSNFCycleSquareCore_8CY991

open TwoPathSNFCycleSquare

theorem solution :
    (redEntry 0 1 = 0 ∧ redEntry 1 1 = -1 ∧ redEntry 0 2 = -1 ∧ redEntry 1 2 = 0) ∧
    (∀ i : Nat, i ≥ 2 → redEntry i 0 = 1) ∧
    (∀ i j : Nat, i ≥ 2 → 1 ≤ j → j ≤ i → redEntry i j = 0) ∧
    (∀ i : Nat, i ≥ 2 → redEntry i (i + 1) = -1 ∧ redEntry i (i + 2) = -1) ∧
    (∀ i j : Nat, i ≥ 2 → j ≥ i + 3 → redEntry i j = 0) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only [redEntry, dP2, g2]
    have c1 : i + 2 ≥ 0 := Nat.zero_le _
    have c2 : i ≥ 0 := Nat.zero_le _
    simp only [hi, c1, c2, ↓reduceIte]
    omega
  · intro i j hi hj1 hji
    dsimp only [redEntry, dP2, g2]
    simp only [hi, hj1, ↓reduceIte]
    have c1 : i + 2 ≥ j := by omega
    have c2 : i ≥ j := hji
    have c3 : i + 2 ≥ j - 1 := by omega
    have c4 : i ≥ j - 1 := by omega
    simp only [c1, c2, c3, c4, ↓reduceIte]
    omega
  · intro i hi
    constructor
    · dsimp only [redEntry, dP2, g2]
      have hj1 : i + 1 ≥ 1 := by omega
      simp only [hi, hj1, ↓reduceIte]
      have c1 : i + 2 ≥ i + 1 := by omega
      have c2 : ¬ (i ≥ i + 1) := by omega
      have c3 : i + 2 ≥ i + 1 - 1 := by omega
      have c4 : i ≥ i + 1 - 1 := by omega
      simp only [c1, c2, c3, c4, ↓reduceIte]
      omega
    · dsimp only [redEntry, dP2, g2]
      have hj1 : i + 2 ≥ 1 := by omega
      simp only [hi, hj1, ↓reduceIte]
      have c1 : i + 2 ≥ i + 2 := by omega
      have c2 : ¬ (i ≥ i + 2) := by omega
      have c3 : i + 2 ≥ i + 2 - 1 := by omega
      have c4 : ¬ (i ≥ i + 2 - 1) := by omega
      simp only [c1, c2, c3, c4, ↓reduceIte]
      omega
  · intro i j hi hj3
    dsimp only [redEntry, dP2, g2]
    have hj1 : j ≥ 1 := by omega
    simp only [hi, hj1, ↓reduceIte]
    have c1 : ¬ (i + 2 ≥ j) := by omega
    have c2 : ¬ (i ≥ j) := by omega
    have c4 : ¬ (i ≥ j - 1) := by omega
    rcases Nat.lt_or_eq_of_le hj3 with hgt | rfl
    · have c3 : ¬ (i + 2 ≥ j - 1) := by omega
      simp only [c1, c2, c3, c4, ↓reduceIte]
      omega
    · have c3 : i + 2 ≥ i + 3 - 1 := by omega
      simp only [c1, c2, c3, c4, ↓reduceIte]
      omega
