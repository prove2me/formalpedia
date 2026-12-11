-- Prove2me | Definitions.hex_68.hex_f2.Def_LL_SPLIT_block_low_theta_arcs_rough_squareWindow
-- name    : LL_SPLIT_block_low_theta_arcs_rough_squareWindow
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:10:02.752561+00:00
-- url     : https://prove2.me/theorems/68f267bf-0d1c-5751-a047-470529d37d1a
-- title:
--   Integers $m$ with $\sqrt Y/2\le m<\sqrt Y$
-- statement:
--   The finite set of natural numbers $m$ with $\sqrt Y/2\le m<\sqrt Y$.

import Mathlib

namespace LL_SPLIT_block_low_theta_arcs_rough

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def squareWindow (Y : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.sqrt Y⌋₊ + 1)).filter
    (fun m : ℕ => Real.sqrt Y / 2 ≤ (m : ℝ) ∧ (m : ℝ) < Real.sqrt Y)

end

end LL_SPLIT_block_low_theta_arcs_rough


