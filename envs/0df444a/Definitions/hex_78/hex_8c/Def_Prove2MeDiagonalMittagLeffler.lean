-- Prove2me | Definitions.hex_78.hex_8c.Def_Prove2MeDiagonalMittagLeffler
-- name    : Prove2MeDiagonalMittagLeffler
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:36:12.934422+00:00
-- url     : https://prove2.me/theorems/788ce283-861a-5985-a8b5-5d539a33a6fe
-- title:
--   Ferreira–Simon strict diagonal Mittag–Leffler monotonicity at minus one — definitions
-- statement:
--   The diagonal value is the infinite real series with nth numerator (−1)^n and denominator Γ(an+a).
-- source:
--   Ferreira and Simon, Mittag-Leffler functions and convex ordering, Remark 5(b), https://arxiv.org/pdf/2512.04940v1#page=14

import Mathlib

namespace Prove2MeDiagonalMittagLeffler

noncomputable def diagonal (a : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ)^n / Real.Gamma (a*n+a)

end Prove2MeDiagonalMittagLeffler


