-- Prove2me | solution 1 for Dipath.Dihomotopy.coeFn_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:30:31.22493+00:00
-- url     : https://prove2.me/submissions/84bfe040-dcef-4860-8753-366a3be34b00

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Theorems.hex_c9.hex_f7.Thm_DirectedMap_coe_injective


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
open Dipath.Dihomotopy
variable {p₀ p₁ : Dipath x y}
namespace Dipath.Dihomotopy
theorem _root_.solution : @Function.Injective (Dihomotopy p₀ p₁) (I × I → X) (⇑) :=
  DFunLike.coe_injective
end Dipath.Dihomotopy
