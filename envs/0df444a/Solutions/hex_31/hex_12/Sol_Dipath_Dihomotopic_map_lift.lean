-- Prove2me | solution 1 for Dipath.Dihomotopic.map_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:30:01.352861+00:00
-- url     : https://prove2.me/submissions/3026e788-5f20-4035-b1c9-ea5c36db253f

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
namespace Dipath.Dihomotopic
theorem _root_.solution (P₀ : Dipath x y) (f : D(X, Y)) :
  ⟦P₀.map f⟧ = Quotient.mapFn ⟦P₀⟧ f := rfl
end Dipath.Dihomotopic
