-- Prove2me | Definitions.hex_91.hex_c4.Def_Prove2MeWaringGapSymmetry
-- name    : Prove2MeWaringGapSymmetry
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:01:44.592549+00:00
-- url     : https://prove2.me/theorems/91c4d66c-ee68-5c46-a5ef-030fd5319558
-- title:
--   Stable Waring gaps violate both Benfield–Lippard symmetry claims — definitions
-- statement:
--   Representation uses exactly j positive integer bases whose e-th powers sum to j+n. One common cutoff in j fixes the whole list of positive unrepresentable offsets.
-- source:
--   Benfield and Lippard, Integers That Are Not the Sum of Positive Powers, Conjectures 10.1 and 10.2, https://arxiv.org/html/2404.08193v2#S10.Thmtheorem1

import Mathlib

namespace Prove2MeWaringGapSymmetry

def Represents (e j n : ℕ) : Prop :=
  ∃ terms : List ℕ, terms.length=j ∧ (∀ m ∈ terms, 0 < m) ∧
    (terms.map fun m => m^e).sum=j+n

def Stabilizes (e : ℕ) (B : List ℕ) : Prop :=
  ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ n, n ∈ B ↔ (0 < n ∧ ¬ Represents e j n)

end Prove2MeWaringGapSymmetry


