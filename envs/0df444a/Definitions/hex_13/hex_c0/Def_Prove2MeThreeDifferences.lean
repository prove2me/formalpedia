-- Prove2me | Definitions.hex_13.hex_c0.Def_Prove2MeThreeDifferences
-- name    : Prove2MeThreeDifferences
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:03.696613+00:00
-- url     : https://prove2.me/theorems/13c09107-0dc6-5152-87ca-c7d4f288fd3e
-- title:
--   Haralambis’s exact density for three missing differences — definitions
-- statement:
--   Avoidance excludes every indicated positive ordered difference. Upper density is the limsup of counts in initial nonnegative intervals divided by length. Packing density is the supremum over all avoiding sets. Circle value is the supremum over [0,1] of the minimum distance of the three multiples to the nearest integer.
-- source:
--   Haralambis (1977); Liu and Robinson, Conjecture 3, §6 of arXiv:1611.03940, https://arxiv.org/pdf/1611.03940

import Mathlib

namespace Prove2MeThreeDifferences

def Avoids (d : Fin 3 → ℕ) (A : Set ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ i : Fin 3, y-x ≠ (d i : ℤ)

noncomputable def prefixCount (A : Set ℤ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun k => (k : ℤ) ∈ A)).card

noncomputable def upperDensity (A : Set ℤ) : ℝ :=
  Filter.limsup (fun n : ℕ => (prefixCount A n : ℝ) / n) Filter.atTop

noncomputable def packingDensity (d : Fin 3 → ℕ) : ℝ :=
  sSup {ρ : ℝ | ∃ A : Set ℤ, Avoids d A ∧ upperDensity A = ρ}

noncomputable def distToInteger (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

noncomputable def circleValue (d : Fin 3 → ℕ) : ℝ :=
  sSup ((fun t : ℝ => (Finset.univ : Finset (Fin 3)).inf' Finset.univ_nonempty
    (fun i => distToInteger ((d i : ℝ)*t))) '' Set.Icc 0 1)

end Prove2MeThreeDifferences


