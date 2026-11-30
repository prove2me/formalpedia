-- Prove2me | solution 1 for stdSimplexAggregate_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:22.365772+00:00
-- url     : https://prove2.me/submissions/8bebfa41-4b99-443e-bcd8-15e70ba5f3cd

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Data.Fintype.BigOperators
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
open scoped Classical
open Convexity
theorem _root_.solution {κ R : Type*} [Finite κ]
    [Semiring R] [PartialOrder R] [AddLeftStrictMono R] [IsOrderedCancelAddMonoid R]
    {f : ι → κ} (hf : Function.Surjective f)
    {u : ι → R} (hu : ∀ i, 0 < u i) :
    ∀ k, 0 < stdSimplexAggregate f u k := by
  classical
  intro k
  change 0 < (FunOnFinite.linearMap R R f u) k
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_pos
  · intro i _
    exact hu i
  · rcases hf k with ⟨i, hi⟩
    use i
    simp [hi]
