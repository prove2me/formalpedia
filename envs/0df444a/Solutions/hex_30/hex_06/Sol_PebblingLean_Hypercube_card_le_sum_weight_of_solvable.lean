-- Prove2me | solution 1 for PebblingLean.Hypercube.card_le_sum_weight_of_solvable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T06:06:45.566371+00:00
-- url     : https://prove2.me/submissions/2d334c08-ffc2-42c4-86c3-d77b2dac50d2

module
public import Definitions.hex_00.hex_6f.Def_LeanPool_PebblingLean_Hypercube
public import Definitions.hex_f3.hex_0b.Def_LeanPool_PebblingLean_Weight
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_3c.hex_8b.Def_LeanPool_PebblingLean_LowerBound
public import Theorems.hex_cc.hex_41.Thm_PebblingLean_Hypercube_one_le_weight_of_solvable
public import Theorems.hex_82.hex_e4.Thm_PebblingLean_Pebbling_moveDistribution_apply_from
public import Theorems.hex_1b.hex_dc.Thm_PebblingLean_Pebbling_moveDistribution_apply_of_ne
public import Theorems.hex_86.hex_74.Thm_PebblingLean_Pebbling_moveDistribution_apply_to
public import Theorems.hex_a6.hex_3a.Thm_PebblingLean_Pebbling_size_zero
public import Theorems.hex_94.hex_71.Thm_PebblingLean_Pebbling_weight_zero
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_from
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_of_ne
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_to
attribute [local simp] PebblingLean.Pebbling.size_zero
attribute [local simp] PebblingLean.Pebbling.weight_zero



set_option autoImplicit true
@[expose] public section
public section
open PebblingLean
open PebblingLean.Hypercube
open Pebbling
namespace PebblingLean.Hypercube
theorem _root_.solution {n : ℕ} {D : Pebbling (HypercubeVertex n)}
    (hsolv : Solvable (graph n) D) :
    (Fintype.card (HypercubeVertex n) : ℚ) ≤
      ∑ target : HypercubeVertex n, weight dist D target := by
  calc
    (Fintype.card (HypercubeVertex n) : ℚ)
        = ∑ _target : HypercubeVertex n, (1 : ℚ) := by
          simp
    _ ≤ ∑ target : HypercubeVertex n, weight dist D target := by
          exact Finset.sum_le_sum fun target _ =>
            one_le_weight_of_solvable (D := D) hsolv target
end PebblingLean.Hypercube
