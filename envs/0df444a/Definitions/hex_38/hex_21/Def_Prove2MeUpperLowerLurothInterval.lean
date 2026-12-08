-- Prove2me | Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
-- name    : Prove2MeUpperLowerLurothInterval
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:12:29.177322+00:00
-- url     : https://prove2.me/theorems/382109a7-ae23-50f9-bcf6-d7f8ef18a878
-- title:
--   Gravgaard–Lee’s exact upper/lower Lüroth sum interval — definitions
-- statement:
--   The value is the convergent infinite Lüroth series over digits starting at index zero. The current digit contributes its reciprocal and each preceding digit contributes the reciprocal product d(d−1). A set sum selects one value from each set.
-- source:
--   Gravgaard and Lee, Decomposition of real numbers into sums of Lüroth sets, Conjecture 2.6, https://arxiv.org/html/2506.12513v2#S2.SS1

import Mathlib

namespace Prove2MeUpperLowerLurothInterval

noncomputable def lurothValue (d : ℕ → ℕ) : ℝ :=
  ∑' i : ℕ, ((d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1))⁻¹

def digitSet (admissible : ℕ → Prop) : Set ℝ :=
  {x | ∃ d : ℕ → ℕ, (∀ i, 2 ≤ d i ∧ admissible (d i)) ∧ x = lurothValue d}

def upperDigitSet (k : ℕ) : Set ℝ := digitSet (fun d => d ≤ k)

def lowerDigitSet (k : ℕ) : Set ℝ := digitSet (fun d => k ≤ d)

def setSum (A B : Set ℝ) : Set ℝ :=
  {z | ∃ x ∈ A, ∃ y ∈ B, z = x + y}

noncomputable def diameter (k : ℕ) : ℝ :=
  ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) - 1)

end Prove2MeUpperLowerLurothInterval


