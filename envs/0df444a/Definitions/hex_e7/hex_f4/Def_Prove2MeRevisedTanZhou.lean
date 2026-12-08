-- Prove2me | Definitions.hex_e7.hex_f4.Def_Prove2MeRevisedTanZhou
-- name    : Prove2MeRevisedTanZhou
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T07:37:27.376328+00:00
-- url     : https://prove2.me/theorems/e7f41407-1b8e-5740-a680-1b08dd4133db
-- title:
--   The full revised Tan–Zhou Hausdorff dimension formula — definitions
-- statement:
--   A digit indexed by j is a(j)+2. The standard denominator includes the current digit and the products d(d−1) from all earlier digits. The value of the expansion is the infinite sum of inverse denominators and each convergent is its corresponding finite sum.
-- source:
--   Ying Wai Lee, INTEGERS 26 (2026), A45, Conjecture 2, revised Tan and Zhou conjecture, https://math.colgate.edu/~integers/aa45/aa45.pdf#page=7

import Mathlib

namespace Prove2MeRevisedTanZhou

open scoped BigOperators ENNReal

def scale (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, (a j+2)*(a j+1)

def Q (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  scale a n*(a n+2)

noncomputable def center (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, 1/(Q a j : ℝ)

noncomputable def value (a : ℕ → ℕ) : ℝ :=
  ∑' j : ℕ, 1/(Q a j : ℝ)

def approximatedSet (ψ : ℕ → ℝ) : Set ℝ :=
  {x | x ∈ Set.Ioc (0:ℝ) 1 ∧ ∃ a : ℕ → ℕ, value a=x ∧
    ∀ N : ℕ, ∃ n ≥ N, |x-center a (n+1)| < ψ (Q a n)/(Q a n : ℝ)}

noncomputable def lowerOrder (ψ : ℕ → ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun q : ℕ => ENNReal.ofReal (-Real.log (ψ q)/Real.log (q : ℝ)))
    Filter.atTop

end Prove2MeRevisedTanZhou


