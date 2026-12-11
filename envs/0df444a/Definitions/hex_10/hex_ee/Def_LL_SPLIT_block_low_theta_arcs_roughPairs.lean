-- Prove2me | Definitions.hex_10.hex_ee.Def_LL_SPLIT_block_low_theta_arcs_roughPairs
-- name    : LL_SPLIT_block_low_theta_arcs_roughPairs
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:05:45.734701+00:00
-- url     : https://prove2.me/theorems/10eec13e-7ae9-594d-b41d-5c4d4ea87717
-- title:
--   Prime and rough pairs in the window
-- statement:
--   The finite set of pairs $(k,m)$ with $k\le\lfloor X\rfloor$, $m\le\lfloor\sqrt Y\rfloor$, $X-Y\le k<X$, $\sqrt Y/2\le m<\sqrt Y$, $k$ prime and every prime factor of $m$ at least $Y^{1/4}P^{-2}$.

import Mathlib

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def roughPairs (X Y P : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.range (⌊X⌋₊ + 1)).product (Finset.range (⌊Real.sqrt Y⌋₊ + 1))).filter
    (fun v => X - Y ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) < X ∧
      Real.sqrt Y / 2 ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) < Real.sqrt Y ∧
      v.1.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ v.2 →
        Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p : ℝ))

end

end LL_SPLIT_block_low_theta_arcs


