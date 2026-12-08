-- Prove2me | Definitions.hex_72.hex_fb.Def_Prove2MeLargeLurothSum
-- name    : Prove2MeLargeLurothSum
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:06:28.598887+00:00
-- url     : https://prove2.me/theorems/72fbc86f-921b-505b-9b43-cb2792a1584a
-- title:
--   Gravgaard–Lee’s large-digit Lüroth two-summand interval — definitions
-- statement:
--   The value is the convergent infinite Lüroth series over digits starting at index zero. The current digit contributes its reciprocal and each preceding digit contributes the reciprocal product d(d−1). A set sum selects one value from each set.
-- source:
--   Gravgaard and Lee, Decomposition of real numbers into sums of Lüroth sets, Conjecture 2.12, https://arxiv.org/html/2506.12513v2#S2.SS2

import Mathlib

namespace Prove2MeLargeLurothSum

noncomputable def lurothValue (d : ℕ → ℕ) : ℝ :=
  ∑' i : ℕ, ((d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1))⁻¹

def digitSet (admissible : ℕ → Prop) : Set ℝ :=
  {x | ∃ d : ℕ → ℕ, (∀ i, 2 ≤ d i ∧ admissible (d i)) ∧ x = lurothValue d}

def upperDigitSet (k : ℕ) : Set ℝ := digitSet (fun d => d ≤ k)

def lowerDigitSet (k : ℕ) : Set ℝ := digitSet (fun d => k ≤ d)

def setSum (A B : Set ℝ) : Set ℝ :=
  {z | ∃ x ∈ A, ∃ y ∈ B, z = x + y}

end Prove2MeLargeLurothSum


