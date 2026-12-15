-- Prove2me | Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
-- name    : V2T33_TIIDefs2_free
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T09:01:19.804363+00:00
-- url     : https://prove2.me/theorems/7057d9be-6ae6-5e1a-bd53-6216174a6a17
-- title:
--   V2T33_TIIDefs2 (gamma-free clone: TGRZ_TypeIDefs2_free)
-- statement:
--   Gamma-safe clone of V2T33_TIIDefs2: identical body, but the redundant non-gamma Def_Helfgott_MinorTotalNumerics import is removed.
-- source:
--   Automated clone of V2T33_TIIDefs2

import Mathlib
import Definitions.hex_5c.hex_21.Def_V2T9_T2Defs
import Definitions.hex_53.hex_b6.Def_TGRZ_TG17b_Zeta3
import Definitions.hex_fd.hex_6c.Def_V2T30_TIIDefs
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

open Real Finset ArithmeticFunction

/-- `∑_{W' < p ≤ W} (log p) e(βp)` over primes. -/
noncomputable def primeExpSum (W' W β : ℝ) : ℂ :=
  ∑ p ∈ (Ioc ⌊W'⌋₊ ⌊W⌋₊).filter Nat.Prime, (Real.log p : ℂ) * Helfgott.ebook (β * p)

/-- `∑_{A₀ < m ≤ A₁, m odd} ‖∑_{W' < p ≤ W} (log p) e(αmp)‖²`. -/
noncomputable def oddSqSum (α W' W A₀ A₁ : ℝ) : ℝ :=
  ∑ m ∈ Ioc ⌊A₀⌋ ⌊A₁⌋, if Odd m then ‖primeExpSum W' W (α * m)‖ ^ 2 else 0

/-- `S₂(U', W', W) = ∑_{U' < m ≤ x/W, m odd} |∑_{W' < p ≤ W} (log p) e(αmp)|²` [H, (5.38)], `v = 2`. -/
noncomputable def S2 (α x U' W' W : ℝ) : ℝ := oddSqSum α W' W U' (x / W)

/-- `S₁(U, W)` [H, (5.6)] with `v = 2`. -/
noncomputable def S1 (x U W : ℝ) : ℝ :=
  ∑ m ∈ Ioc ⌊max U (x / (2 * W))⌋₊ ⌊x / W⌋₊,
    if Odd m then (∑ d ∈ m.divisors.filter (fun d : ℕ => U < (d : ℝ)), (moebius d : ℝ)) ^ 2 else 0

/-- The integrand `G(W)` of our version of [H, (6.20)–(6.37)]. -/
noncomputable def G637 (x U V : ℝ) (q : ℕ) (β W : ℝ) : ℝ :=
  x / √(8 * Nat.totient q) * β / 2 * (1 / W) +
    x / √(8 * Nat.totient q) * β / 2 * Real.log (2 * q) * (1 / (W * Real.log (W / (2 * q)))) +
    x / √(8 * Nat.totient q) / (2 * β) * (H2 (x / (W * U)) / W) +
    x / √(8 * Nat.totient q) / (2 * β) * (zeta3 * √x / U) * (1 / (W * √W)) +
    √(kap1 x U V * q * x / (2 * Nat.totient q)) * (√W / W) +
    √(kap1 x U V * q * x / (2 * Nat.totient q)) * √(Real.log (2 * q)) *
      (√W / (W * √(Real.log (W / (2 * q))))) +
    1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (1 / (W * √W))

end TernaryGoldbach.MinorArcs


