-- Prove2me | solution 1 for split_density_to_cols
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T10:05:19.844176+00:00
-- url     : https://prove2.me/submissions/200401ec-e7cd-41cd-8fbb-a257461590ba

module
public import Definitions.hex_1f.hex_51.Def_ScoutForbiddenMatrixContainment
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Definitions.hex_6c.hex_9a.Def_ForbiddenMatrix_ExtremalFunction
public import Theorems.hex_55.hex_0a.Thm_density_mono
public import Theorems.hex_e6.hex_95.Thm_ex_zero
public import Theorems.hex_52.hex_38.Thm_contains_of_isEmpty
attribute [local simp] contains_of_isEmpty


attribute [local gcongr] density_mono
attribute [local simp] ex_zero

set_option autoImplicit true
@[expose] public section
public section
open Finset
variable {α β γ δ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ] {m n : ℕ}
  {P : α → β → Prop}
theorem _root_.solution {n : ℕ} (M : Fin n → Fin n → Prop) :
    density M = ∑ i, col_density M i := by
  simpa [density, col_density, card_eq_sum_ones, -sum_const]
    using Finset.sum_finset_product_right _ _ _ (by simp)
