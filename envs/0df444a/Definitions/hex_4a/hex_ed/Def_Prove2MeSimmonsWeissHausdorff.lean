-- Prove2me | Definitions.hex_4a.hex_ed.Def_Prove2MeSimmonsWeissHausdorff
-- name    : Prove2MeSimmonsWeissHausdorff
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:28:51.286586+00:00
-- url     : https://prove2.me/theorems/4aeda9e0-2344-5afc-9c62-f582f2d1e094
-- title:
--   Hausdorff-null badly approximable points after irrational continued-fraction translations — definitions
-- statement:
--   The finite approximants are evaluated from the last positive digit backward. The digit set contains the limits of all infinite streams of allowed digits. Bad approximation is one positive lower bound on the denominator-squared error over every rational fraction.
-- source:
--   Simmons and Weiss, Random walks on homogeneous spaces and Diophantine approximation on fractals, Example 9.2, https://eprints.whiterose.ac.uk/id/eprint/145241/1/BQ_and_BA.pdf#page=33

import Mathlib

namespace Prove2MeSimmonsWeissHausdorff

noncomputable def convergent (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((List.range n).map a).foldr (fun k z => 1/((k : ℝ)+z)) 0

def digitSet (N : ℕ) : Set ℝ :=
  {x | ∃ a : ℕ → ℕ, (∀ i, 1 ≤ a i ∧ a i ≤ N) ∧
    Filter.Tendsto (convergent a) Filter.atTop (nhds x)}

def badlyApproximable : Set ℝ :=
  {x | ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
    ε ≤ (q : ℝ)^2 * |x-(p : ℝ)/(q : ℝ)|}

def ProjectivelyRational (a b c d : ℝ) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ ∃ p q r s : ℚ,
    a=t*(p : ℝ) ∧ b=t*(q : ℝ) ∧ c=t*(r : ℝ) ∧ d=t*(s : ℝ)

end Prove2MeSimmonsWeissHausdorff


