-- Prove2me | Definitions.hex_b8.hex_31.Def_LL_SPLIT_block_low_theta_arcs_majorArcs
-- name    : LL_SPLIT_block_low_theta_arcs_majorArcs
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:06:17.141668+00:00
-- url     : https://prove2.me/theorems/b8312995-341b-5dcc-8e09-a49ae6febadb
-- title:
--   Major arcs of level $P$ for block length $H$
-- statement:
--   The set of real $\alpha$ for which there are an integer $1\le q\le P$ and an integer $a$ coprime to $q$ with $|q\alpha-a|\le (H/P)^{-1}$.

import Mathlib

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def majorArcs (H P : ℝ) : Set ℝ :=
  {α | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ P ∧ ∃ a : ℤ,
    IsCoprime a (q : ℤ) ∧ |(q : ℝ) * α - a| ≤ (H / P)⁻¹}

end

end LL_SPLIT_block_low_theta_arcs


