-- Prove2me | solution 2 for FundamentalCategory.comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:09.336798+00:00
-- url     : https://prove2.me/submissions/9ca7b01d-9050-498c-b1a3-8d52aa133328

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
