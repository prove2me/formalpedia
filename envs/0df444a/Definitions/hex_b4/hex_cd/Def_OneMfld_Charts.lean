-- Prove2me | Definitions.hex_b4.hex_cd.Def_OneMfld_Charts
-- name    : OneMfld_Charts
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:30:22.104898+00:00
-- url     : https://prove2.me/theorems/b4cdac93-21d5-4595-8ca4-3d96cb5e4693
-- title:
--   Charts
-- statement:
--   Definitions and structural lemmas for Charts, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
set_option autoImplicit true
structure OChart (M : Type*) [TopologicalSpace M]
  extends OpenPartialHomeomorph M NNReal where
  target_ioo : (∃ x y, (Set.Ioo x y = target))
structure HChart (M : Type*) [TopologicalSpace M]
  extends OpenPartialHomeomorph M NNReal where
  target_iio : (∃ x, (Set.Iio x = target))
structure IChart (M : Type*) [TopologicalSpace M]
  extends OpenPartialHomeomorph M NNReal where
  is_interval : (∃ x y, (Set.Ioo x y = target)) ∨ (∃ x, (Set.Iio x = target))
variable
  {M : Type*}
  [TopologicalSpace M]
def OChart.toIChart (a : OChart M) : IChart M :=
  { a with is_interval := Or.inl a.target_ioo }
def HChart.toIChart (a : HChart M) : IChart M :=
  { a with is_interval := Or.inr a.target_iio }
def Overlap (U : Set α) (V : Set α) : Prop :=
  (U ∩ V).Nonempty ∧ (U \ V).Nonempty ∧ (V \ U).Nonempty


