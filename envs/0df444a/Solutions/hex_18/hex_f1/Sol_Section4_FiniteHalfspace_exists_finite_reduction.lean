-- Prove2me | solution 1 for Section4.FiniteHalfspace.exists_finite_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:48.62589+00:00
-- url     : https://prove2.me/submissions/16864150-d993-49dc-9726-9d4e5f659f84

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Theorems.hex_49.hex_12.Thm_Section4_FiniteHalfspace_fullIntersection_subset_finiteIntersection
import Theorems.hex_f5.hex_1b.Thm_Section4_FiniteHalfspace_finiteIntersection_anti
import Theorems.hex_6f.hex_37.Thm_Section4_FiniteHalfspace_exists_bounded_finiteIntersection

set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Section4.FiniteHalfspace
theorem _root_.solution [FiniteDimensional ℝ V]
    (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (hdetect : ∀ v : V, v ≠ 0 → ∃ n, b n v < 0)
    (htail : EventuallyContainsClosedBalls e b) :
    ∃ I : Finset ℕ,
      Bornology.IsBounded (finiteIntersection e b I) ∧
        finiteIntersection e b I = fullIntersection e b := by
  obtain ⟨B, hB⟩ := exists_bounded_finiteIntersection e b hdetect
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).1 hB
  let R : ℝ := max r 0
  have hR : 0 ≤ R := le_max_right r 0
  have hBR : finiteIntersection e b B ⊆ closedBall (0 : V) R :=
    hr.trans (closedBall_subset_closedBall (le_max_left r 0))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htail R hR)
  let I : Finset ℕ := B ∪ Finset.range N
  have hBI : B ⊆ I := Finset.subset_union_left
  have hboundedI : Bornology.IsBounded (finiteIntersection e b I) :=
    hB.subset (finiteIntersection_anti e b hBI)
  refine ⟨I, hboundedI, Set.Subset.antisymm ?_ ?_⟩
  · intro v hv n
    by_cases hn : n < N
    · exact hv n (Finset.mem_union_right B (Finset.mem_range.2 hn))
    · have hvB : v ∈ finiteIntersection e b B :=
        finiteIntersection_anti e b hBI hv
      exact hN n (Nat.le_of_not_gt hn) (hBR hvB)
  · exact fullIntersection_subset_finiteIntersection e b I
end Section4.FiniteHalfspace
