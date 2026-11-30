-- Prove2me | solution 1 for Section4.FiniteHalfspace.isClosed_halfspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:25.746164+00:00
-- url     : https://prove2.me/submissions/585a785d-1a71-40b2-8def-b8d8ca3af4c3

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace

set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Section4.FiniteHalfspace
theorem _root_.solution (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ) (n : ℕ) :
    IsClosed (halfspace e b n) := by
  exact isClosed_le continuous_const (continuous_const.add (b n).continuous)
end Section4.FiniteHalfspace
