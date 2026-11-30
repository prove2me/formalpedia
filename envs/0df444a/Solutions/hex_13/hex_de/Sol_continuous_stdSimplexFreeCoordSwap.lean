-- Prove2me | solution 1 for continuous_stdSimplexFreeCoordSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:14.882675+00:00
-- url     : https://prove2.me/submissions/d454505d-f89f-4111-8291-2791cd57330a

module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity
theorem _root_.solution (i j : ι) (hij : i ≠ j) :
    Continuous (stdSimplexFreeCoordSwap (R := ℝ) i j hij) := by
  apply continuous_pi
  intro q
  unfold stdSimplexFreeCoordSwap stdSimplexFreeCoordSwapLinear
  dsimp
  split_ifs <;> fun_prop
