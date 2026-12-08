-- Prove2me | Definitions.hex_34.hex_05.Def_Prove2MeCheckerboardColdSpots
-- name    : Prove2MeCheckerboardColdSpots
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:02:55.268483+00:00
-- url     : https://prove2.me/theorems/340573b4-0689-5768-8c6e-34c9ac933494
-- title:
--   Bétermin checkerboard Gaussian cold spots are exactly deep holes — definitions
-- statement:
--   The checkerboard uses even integer coordinate sum. Every dual point has either all integer or all half-integer coordinates. Distances use the squared Euclidean norm. Cold spots minimize the lattice sum, and deep holes maximize the nearest squared distance.
-- source:
--   Laurent Bétermin, Minimal Soft Lattice Theta Functions, Remark 5.10, https://doi.org/10.1007/s00365-019-09494-x

import Mathlib

namespace Prove2MeCheckerboardColdSpots

abbrev Coordinates (n : ℕ) := Fin n → ℝ

def checkerboard (n : ℕ) : Set (Coordinates n) :=
  {x | ∃ m : Fin n → ℤ, Even (∑ i, m i) ∧ ∀ i, x i = m i}

def dualCheckerboard (n : ℕ) : Set (Coordinates n) :=
  {x | ∃ (m : Fin n → ℤ) (b : ℝ), (b = 0 ∨ b = 1 / 2) ∧ ∀ i, x i = m i + b}

noncomputable def distanceSquared {n : ℕ} (x y : Coordinates n) : ℝ :=
  ∑ i, (x i - y i)^2

noncomputable def gaussianSum {n : ℕ} (L : Set (Coordinates n)) (a : ℝ)
    (z : Coordinates n) : ℝ :=
  ∑' x : L, Real.exp (-a * distanceSquared x.val z)

noncomputable def distanceToLatticeSquared {n : ℕ} (L : Set (Coordinates n))
    (z : Coordinates n) : ℝ :=
  sInf (Set.range (fun x : L => distanceSquared x.val z))

def ColdSpot {n : ℕ} (L : Set (Coordinates n)) (a : ℝ) (z : Coordinates n) : Prop :=
  ∀ x, gaussianSum L a z ≤ gaussianSum L a x

def DeepHole {n : ℕ} (L : Set (Coordinates n)) (z : Coordinates n) : Prop :=
  ∀ x, distanceToLatticeSquared L x ≤ distanceToLatticeSquared L z

end Prove2MeCheckerboardColdSpots


