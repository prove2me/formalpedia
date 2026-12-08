-- Prove2me | solution 3 for Dipath.Dihomotopic.map_lift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:03.976322+00:00
-- url     : https://prove2.me/submissions/31e8e399-2c95-4084-b56c-e9f1765231c4

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
set_option autoImplicit true
universe u v
open unitIAux
open DirectedUnitInterval
open scoped unitInterval
variable {X : Type u} {Y : Type v}
variable [DirectedSpace X] [DirectedSpace Y]
variable {x y z : X}
noncomputable section
open Dipath
open Dipath.Dihomotopic
attribute [local instance] Dihomotopic.setoid
theorem solution (P₀ : Dipath x y) (f : D(X, Y)) :
  ⟦P₀.map f⟧ = Quotient.mapFn ⟦P₀⟧ f := by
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
  | (try unfold map; try unfold Quotient.mapFn; first | rfl | ring | abel | norm_num | simp_all | grind)
