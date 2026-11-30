-- Prove2me | solution 1 for Dipath.range_reparam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:21:09.950984+00:00
-- url     : https://prove2.me/submissions/784fc0c1-215b-4354-85f3-4a50cc4ae8cc

import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_4d.hex_06.Def_Lean4_dipath

set_option autoImplicit true
noncomputable section
open DirectedMap Set
open scoped unitInterval
universe u
variable {X : Type u} [DirectedSpace X] {x y z : X}
open Dipath
variable (γ : Dipath x y)
namespace Dipath
theorem _root_.solution (γ : Dipath x y) (f : D(I, I)) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
  range (γ.reparam f hf₀ hf₁) = range γ :=
Path.range_reparam γ.toPath f.continuous_toFun hf₀ hf₁
end Dipath
