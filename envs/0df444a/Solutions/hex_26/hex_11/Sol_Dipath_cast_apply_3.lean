-- Prove2me | solution 3 for Dipath.cast_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:48:32.160637+00:00
-- url     : https://prove2.me/submissions/64d2dde0-0ac8-4a36-afce-b7a7367b97d5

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
theorem solution (γ : Dipath x y) {x' y'} (hx : x' = x) (hy : y' = y) (t : I):
  (γ.cast hx hy) t = γ t := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cast; first | rfl | simp_all | ring | omega | grind | aesop)
