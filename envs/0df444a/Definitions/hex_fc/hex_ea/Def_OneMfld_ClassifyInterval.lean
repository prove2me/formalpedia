-- Prove2me | Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
-- name    : OneMfld_ClassifyInterval
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T16:20:34.545174+00:00
-- url     : https://prove2.me/theorems/fceafa83-ce7d-5591-bf9d-a8d497e13469
-- title:
--   Classify Interval
-- statement:
--   Definitions and structural lemmas for Classify Interval, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean

import Mathlib
set_option autoImplicit true
open Function
open Set
noncomputable def homeo_nnreal_real : (Set.Ioi 0 : Set NNReal) ≃ₜ (Set.univ : Set Real) where
  toFun := fun ⟨x,_⟩ => ⟨ Real.log x, trivial ⟩
  invFun := fun ⟨x,_⟩ => ⟨ NNReal.mk (Real.exp x) (Real.exp_nonneg x), Real.exp_pos x ⟩
  left_inv := fun ⟨ ⟨ x, nn ⟩, p ⟩  => by
    ext
    simp only [NNReal.coe_mk]
    exact Real.exp_log p
  right_inv := fun x => by
    simp only [NNReal.coe_mk, Real.log_exp, Subtype.coe_eta]
  continuous_toFun := by
    simp only
    refine Continuous.subtype_mk ?_ fun x => trivial
    refine Continuous.log ?_ ?_
    exact Isometry.continuous fun x1 => congrFun rfl
    intro x
    rcases x with ⟨x,hx⟩
    simp only [ne_eq, NNReal.coe_eq_zero]
    exact pos_iff_ne_zero.mp hx
  continuous_invFun := by
    simp only
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.rexp
    exact continuous_subtype_val
def relu (x : ℝ) : NNReal :=
  NNReal.mk (max x 0) (by simp)


