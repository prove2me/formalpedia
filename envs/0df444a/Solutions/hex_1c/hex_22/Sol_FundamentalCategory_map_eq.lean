-- Prove2me | solution 1 for FundamentalCategory.map_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:34:46.194643+00:00
-- url     : https://prove2.me/submissions/fb8d9041-6e99-498b-9497-04b6be34a617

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
namespace FundamentalCategory
theorem _root_.solution {X Y : dTopCat} {x₀ x₁ : X} (f : D(X, Y)) (p : Dipath.Dihomotopic.Quotient x₀ x₁) :
  (dπₘ f).toFunctor.map p = p.mapFn f := rfl
end FundamentalCategory
