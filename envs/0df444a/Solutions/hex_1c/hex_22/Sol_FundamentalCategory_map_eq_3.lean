-- Prove2me | solution 3 for FundamentalCategory.map_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:51:11.032969+00:00
-- url     : https://prove2.me/submissions/2a7be6b5-b3ed-43c0-9aac-0a94a9ef8ee2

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
theorem solution {X Y : dTopCat} {x₀ x₁ : X} (f : D(X, Y)) (p : Dipath.Dihomotopic.Quotient x₀ x₁) :
  (dπₘ f).toFunctor.map p = p.mapFn f := by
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
  | (try unfold toFunctor.map; try unfold p.mapFn; first | rfl | ring | abel | norm_num | simp_all | grind)
