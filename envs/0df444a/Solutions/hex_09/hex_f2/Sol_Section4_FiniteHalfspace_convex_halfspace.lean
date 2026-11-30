-- Prove2me | solution 1 for Section4.FiniteHalfspace.convex_halfspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:27.666582+00:00
-- url     : https://prove2.me/submissions/37f2a911-6221-44e3-9a4f-802c5aab5aa1

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_halfspace
attribute [local simp] Section4.FiniteHalfspace.mem_finiteIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_fullIntersection

set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Section4.FiniteHalfspace
theorem _root_.solution (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ) (n : ℕ) :
    Convex ℝ (halfspace e b n) := by
  intro x hx y hy a c ha hc hac
  simp only [mem_halfspace] at hx hy ⊢
  rw [map_add, map_smul, map_smul]
  calc
    0 ≤ a * (e n + b n x) + c * (e n + b n y) :=
      add_nonneg (mul_nonneg ha hx) (mul_nonneg hc hy)
    _ = e n + (a * b n x + c * b n y) := by
      linear_combination (e n) * hac
end Section4.FiniteHalfspace
