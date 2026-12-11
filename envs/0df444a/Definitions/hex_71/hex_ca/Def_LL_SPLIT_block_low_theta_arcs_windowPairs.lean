-- Prove2me | Definitions.hex_71.hex_ca.Def_LL_SPLIT_block_low_theta_arcs_windowPairs
-- name    : LL_SPLIT_block_low_theta_arcs_windowPairs
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:04:08.915476+00:00
-- url     : https://prove2.me/theorems/71cac616-060f-5759-b56c-a703881e8333
-- title:
--   Pairs $(k,m)$ with $k+m^2=n$ in the window
-- statement:
--   For reals $X,Y$ and natural $n$, the finite set of pairs of naturals $(k,m)$ with $k\le\lfloor X\rfloor$, $m\le\lfloor\sqrt Y\rfloor$, $X-Y\le k<X$, $\sqrt Y/2\le m<\sqrt Y$ and $k+m^2=n$.

import Mathlib

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def windowPairs (X Y : ℝ) (n : ℕ) : Finset (ℕ × ℕ) := ((Finset.range (⌊X⌋₊ + 1)).product (Finset.range (⌊Real.sqrt Y⌋₊ + 1))).filter (fun v => X - Y ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) < X ∧ Real.sqrt Y / 2 ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) < Real.sqrt Y ∧ v.1 + v.2 ^ 2 = n)

end

end LL_SPLIT_block_low_theta_arcs


