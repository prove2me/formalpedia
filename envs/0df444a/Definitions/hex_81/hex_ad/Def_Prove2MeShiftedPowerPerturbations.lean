-- Prove2me | Definitions.hex_81.hex_ad.Def_Prove2MeShiftedPowerPerturbations
-- name    : Prove2MeShiftedPowerPerturbations
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:14:41.036754+00:00
-- url     : https://prove2.me/theorems/81ade528-108b-5004-99d3-eb573e5fbe82
-- title:
--   Hajdu–Sárközy multiplicative indecomposability of perturbed shifted powers — definitions
-- statement:
--   The product is over sets of positive integers with two distinct choices in each factor. Finite modifications remain within the positive integers. A positive shifted power is an integer output from a positive integer root.
-- source:
--   Hajdu and Sárközy, On multiplicative decompositions of polynomial sequences III, Conjecture 1.2 and Definition 1.6, https://math.unideb.hu/sites/default/files/inline-files/poly3_revised.pdf

import Mathlib

namespace Prove2MeShiftedPowerPerturbations

def Positive (S : Set ℕ) : Prop := S ⊆ Set.Ioi 0

def AtLeastTwo (S : Set ℕ) : Prop := ∃ a ∈ S, ∃ b ∈ S, a ≠ b

def TotallyPrimitive (S : Set ℕ) : Prop :=
  ∀ T : Set ℕ, Positive T → ((S \ T) ∪ (T \ S)).Finite →
    ¬ ∃ A B : Set ℕ, Positive A ∧ Positive B ∧ AtLeastTwo A ∧ AtLeastTwo B ∧
      T = {m | ∃ a ∈ A, ∃ b ∈ B, m = a * b}

noncomputable def countThrough (S : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun m => m ∈ S)).card

def shiftedPowers (k : ℕ) (c : ℤ) : Set ℕ :=
  {n | 0 < n ∧ ∃ m : ℕ, 0 < m ∧ (n : ℤ) = (m : ℤ)^k + c}

end Prove2MeShiftedPowerPerturbations


