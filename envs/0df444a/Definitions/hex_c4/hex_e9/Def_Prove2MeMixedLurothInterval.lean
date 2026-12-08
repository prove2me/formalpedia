-- Prove2me | Definitions.hex_c4.hex_e9.Def_Prove2MeMixedLurothInterval
-- name    : Prove2MeMixedLurothInterval
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:09:57.068372+00:00
-- url     : https://prove2.me/theorems/c4e96d6c-5480-5844-b32c-509fa777ef6a
-- title:
--   Gravgaard–Lee’s mixed bounded-digit Lüroth interval — definitions
-- statement:
--   The value is the convergent infinite Lüroth series over digits starting at index zero. The current digit contributes its reciprocal and each preceding digit contributes the reciprocal product d(d−1). A set sum selects one value from each set.
-- source:
--   Gravgaard and Lee, Decomposition of real numbers into sums of Lüroth sets, Conjecture 2.2, https://arxiv.org/html/2506.12513v2#S2.SS1

import Mathlib

namespace Prove2MeMixedLurothInterval

noncomputable def lurothValue (d : ℕ → ℕ) : ℝ :=
  ∑' i : ℕ, ((d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1))⁻¹

def digitSet (admissible : ℕ → Prop) : Set ℝ :=
  {x | ∃ d : ℕ → ℕ, (∀ i, 2 ≤ d i ∧ admissible (d i)) ∧ x = lurothValue d}

def upperDigitSet (k : ℕ) : Set ℝ := digitSet (fun d => d ≤ k)

def lowerDigitSet (k : ℕ) : Set ℝ := digitSet (fun d => k ≤ d)

def setSum (A B : Set ℝ) : Set ℝ :=
  {z | ∃ x ∈ A, ∃ y ∈ B, z = x + y}

end Prove2MeMixedLurothInterval


