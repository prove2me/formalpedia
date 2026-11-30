-- Prove2me | solution 1 for PebblingLean.Hypercube.dist_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T05:52:40.67354+00:00
-- url     : https://prove2.me/submissions/ff0ffe31-40fd-4d17-9f7b-3d27220e5e59

module
public import Definitions.hex_5f.hex_8a.Def_LeanPool_PebblingLean_Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Bound.Init
public import Definitions.hex_00.hex_6f.Def_LeanPool_PebblingLean_Hypercube
public import Theorems.hex_82.hex_e4.Thm_PebblingLean_Pebbling_moveDistribution_apply_from
public import Theorems.hex_1b.hex_dc.Thm_PebblingLean_Pebbling_moveDistribution_apply_of_ne
public import Theorems.hex_86.hex_74.Thm_PebblingLean_Pebbling_moveDistribution_apply_to
public import Theorems.hex_a6.hex_3a.Thm_PebblingLean_Pebbling_size_zero
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_from
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_of_ne
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_to
attribute [local simp] PebblingLean.Pebbling.size_zero



set_option autoImplicit true
@[expose] public section
public section
open PebblingLean
open PebblingLean.Hypercube
namespace PebblingLean.Hypercube
theorem _root_.solution {n : ℕ} {x y : HypercubeVertex n} :
    dist x y = 0 ↔ x = y := by
  constructor
  · intro hdist
    funext i
    by_contra hne
    have hempty :
        (Finset.univ.filter fun i : Fin n => x i ≠ y i) = ∅ := by
      exact Finset.card_eq_zero.mp hdist
    simp_all
  · simp_all
end PebblingLean.Hypercube
