-- Prove2me | solution 2 for Dipath.Dihomotopic.map_lift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:04.933778+00:00
-- url     : https://prove2.me/submissions/9e0ca4b7-2037-4e92-92e3-c0b1481cc435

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
