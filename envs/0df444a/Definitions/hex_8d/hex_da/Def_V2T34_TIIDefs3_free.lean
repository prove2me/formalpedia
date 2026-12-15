-- Prove2me | Definitions.hex_8d.hex_da.Def_V2T34_TIIDefs3_free
-- name    : V2T34_TIIDefs3_free
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T09:02:03.94069+00:00
-- url     : https://prove2.me/theorems/8dda2627-68aa-5534-a1f4-5cd79710f0a6
-- title:
--   V2T34_TIIDefs3 (gamma-free clone: TGRZ_TypeIDefs2_free)
-- statement:
--   Gamma-safe clone of V2T34_TIIDefs3: identical body, but the redundant non-gamma Def_Helfgott_MinorTotalNumerics import is removed.
-- source:
--   Automated clone of V2T34_TIIDefs3

import Mathlib
import Definitions.hex_5c.hex_21.Def_V2T9_T2Defs
import Definitions.hex_53.hex_b6.Def_TGRZ_TG17b_Zeta3
import Definitions.hex_fd.hex_6c.Def_V2T30_TIIDefs

open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

open Real Finset

/-- `∑_{W' < p ≤ W} (log p)²`. -/
noncomputable def logSqSum (W' W : ℝ) : ℝ :=
  ∑ p ∈ (Ioc ⌊W'⌋₊ ⌊W⌋₊).filter Nat.Prime, Real.log p ^ 2

/-- The integrand `G(W)` of the general-`δ` Type II total [H, (6.40)]. -/
noncomputable def Ggen (x U V : ℝ) (q : ℕ) (c m β W : ℝ) : ℝ :=
  x * √(m / (2 * Nat.totient q)) * β / 2 * (1 / W) +
    x * √(m / (2 * Nat.totient q)) * β / 2 * Real.log c * (1 / (W * Real.log (W / c))) +
    x * √(m / (2 * Nat.totient q)) / (2 * β) * (H2 (x / (W * U)) / W) +
    x * √(m / (2 * Nat.totient q)) / (2 * β) * (zeta3 * √x / U) * (1 / (W * √W)) +
    √(kap1 x U V * q * x / (2 * Nat.totient q)) * (√W / W) +
    √(kap1 x U V * q * x / (2 * Nat.totient q)) * √(Real.log c) *
      (√W / (W * √(Real.log (W / c)))) +
    1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (1 / (W * √W))

end TernaryGoldbach.MinorArcs


