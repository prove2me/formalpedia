-- Prove2me | Definitions.hex_ea.hex_2a.Def_LL_SPLIT_block_low_theta_arcs_rough_majorArcs
-- name    : LL_SPLIT_block_low_theta_arcs_rough_majorArcs
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:09:52.432972+00:00
-- url     : https://prove2.me/theorems/ea2aa36c-7ca0-5c11-b903-022fb1264a5c
-- title:
--   Major arcs of level $P$ for block length $H$
-- statement:
--   The set of real $\alpha$ for which there are an integer $1\le q\le P$ and an integer $a$ coprime to $q$ with $|q\alpha-a|\le (H/P)^{-1}$.

import Mathlib

namespace LL_SPLIT_block_low_theta_arcs_rough

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def majorArcs (H P : ℝ) : Set ℝ :=
  {α | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ P ∧ ∃ a : ℤ,
    IsCoprime a (q : ℤ) ∧ |(q : ℝ) * α - a| ≤ (H / P)⁻¹}

end

end LL_SPLIT_block_low_theta_arcs_rough


