-- Prove2me | solution 3 for FundamentalCategory.comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:08:28.859009+00:00
-- url     : https://prove2.me/submissions/38472f00-a0dd-4cde-9f7c-2b9bd86a75a4

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Cat
import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
set_option autoImplicit true
open DirectedMap
open CategoryTheory
universe u v
variable {X : Type u} {Y : Type v} [DirectedSpace X] [DirectedSpace Y] {x₀ x₁ : X}
open scoped unitInterval
noncomputable section
open FundamentalCategory
attribute [local instance] Dipath.Dihomotopic.setoid
theorem solution (x y z : FundamentalCategory X) (p : x ⟶ y) (q : y ⟶ z) :
    p ≫ q = p.comp q := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold p.comp; first | rfl | ring | abel | norm_num | simp_all | grind)
