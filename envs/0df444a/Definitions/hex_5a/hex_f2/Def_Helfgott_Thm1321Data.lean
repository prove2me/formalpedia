-- Prove2me | Definitions.hex_5a.hex_f2.Def_Helfgott_Thm1321Data
-- name    : Helfgott_Thm1321Data
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-07T16:03:56.33948+00:00
-- url     : https://prove2.me/theorems/5af2205b-6062-5528-808b-1f795ef57c59
-- title:
--   Data for the repaired Theorem 13.2.1 (prime support, l2 majorant, mixed arcs)
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/Thm1321.lean:120-136

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants

open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

/-- Hypotheses on `a`: supported on primes `> √x`, and `ℓ¹`. -/
def PrimeSupportedBook (x : ℝ) (a : ℕ → ℂ) : Prop :=
  (∀ n, a n ≠ 0 → n.Prime ∧ √x < n) ∧ Summable fun n => ‖a n‖

/-- The ℓ² majorant for the y-arcs: (12.42) with δ₀ = 392 below the level `r₁`, and `T` at `r₁`. -/
noncomputable def Hl2yBook (x T : ℝ) (r₁ n : ℕ) : ℝ :=
  if n < r₁ then
    (Real.log (2 * ((n : ℝ) + 1)) + 2) / (Real.log (2 * √(x / 784)) + cE) * T
  else T

/-- The mixed family of major arcs: `𝔐_{8,n}(x)` up to level `r₀`, `𝔐_{8,n}(x/κ)` beyond. -/
def MmixBook (x : ℝ) (r₀ n : ℕ) : Set (AddCircle (1 : ℝ)) :=
  if n ≤ r₀ then majorArcs 8 n x else majorArcs 8 n (x / κ)

end Helfgott


