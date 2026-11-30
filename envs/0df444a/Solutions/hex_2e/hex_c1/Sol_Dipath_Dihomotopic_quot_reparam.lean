-- Prove2me | solution 1 for Dipath.Dihomotopic.quot_reparam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:30:38.902993+00:00
-- url     : https://prove2.me/submissions/7583800c-b73b-4827-9a66-31083058e574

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
theorem _root_.solution (γ : Dipath x y) {f : D(I, I)} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    @Eq (Dipath.Dihomotopic.Quotient _ _) ⟦γ.reparam f hf₀ hf₁⟧ ⟦γ⟧ := by
  symm
  exact Quotient.eq.mpr (Dipath.Dihomotopic.reparam γ f hf₀ hf₁)
end Dipath.Dihomotopic
