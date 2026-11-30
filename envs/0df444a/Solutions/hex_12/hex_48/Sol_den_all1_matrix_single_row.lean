-- Prove2me | solution 1 for den_all1_matrix_single_row
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T10:10:29.147633+00:00
-- url     : https://prove2.me/submissions/d48f18e6-27f3-441c-a198-a08b9fccc673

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
public import Theorems.hex_aa.hex_f0.Thm_card_rectPtSet
public import Theorems.hex_91.hex_57.Thm_card_rectPtsetSubsetMatrix
public import Theorems.hex_bc.hex_97.Thm_den_all1_matrix_row_interval
public import Theorems.hex_52.hex_38.Thm_contains_of_isEmpty
attribute [local simp] contains_of_isEmpty


attribute [local gcongr] density_mono
attribute [local simp] ex_zero
attribute [local simp] card_rectPtSet
attribute [local simp] card_rectPtsetSubsetMatrix

set_option autoImplicit true
@[expose] public section
public section
open Finset
variable {α β γ δ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ] {m n : ℕ}
  {P : α → β → Prop}
theorem _root_.solution {n : ℕ} (x : Fin n) :
    let M (i _ : Fin n) : Prop := i = x
    density M = n := by
  extract_lets M
  have := den_all1_matrix_row_interval x x
  simp only [density, Icc_self, mem_singleton, Prod.mk.eta, mem_product, mem_filter, mem_univ,
    true_and, and_true, add_tsub_cancel_left, mul_one] at this
  simp only [density, M]
  convert this
  aesop
