-- Prove2me | Definitions.hex_3b.hex_c3.Def_Prove2MeLurothDiameterThreshold
-- name    : Prove2MeLurothDiameterThreshold
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:05:19.874681+00:00
-- url     : https://prove2.me/theorems/3bc30115-90aa-5622-b447-0b2613213f13
-- title:
--   Gravgaard–Lee’s exact diameter threshold for arbitrarily many large-digit Lüroth sets — definitions
-- statement:
--   The value is the convergent infinite Lüroth series over digits starting at index zero. The current digit contributes its reciprocal and each preceding digit contributes the reciprocal product d(d−1). A set sum selects one value from each set. The finite indexed sum selects actual values. Covering residues means reaching a real translate of each x by an integer.
-- source:
--   Gravgaard and Lee, Decomposition of real numbers into sums of Lüroth sets, question following Theorem 2.3, https://arxiv.org/html/2506.12513v2#S2.SS1

import Mathlib

namespace Prove2MeLurothDiameterThreshold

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

noncomputable def totalDiameter {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  ∑ i, diameter (k i)

def familySum {n : ℕ} (k : Fin n → ℕ) : Set ℝ :=
  {z | ∃ x : Fin n → ℝ, (∀ i, x i ∈ lowerDigitSet (k i)) ∧ z = ∑ i, x i}

def CoversResidues (S : Set ℝ) : Prop :=
  ∀ x : ℝ, ∃ y ∈ S, ∃ m : ℤ, y = x + m

end Prove2MeLurothDiameterThreshold


