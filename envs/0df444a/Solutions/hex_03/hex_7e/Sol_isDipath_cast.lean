-- Prove2me | solution 1 for isDipath_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:07:59.694132+00:00
-- url     : https://prove2.me/submissions/da454baf-ab81-4bda-92c2-2814ef58ad98

import Mathlib.Topology.Connected.PathConnected
import Definitions.hex_f9.hex_66.Def_Lean4_directed_space

set_option autoImplicit true
universe u
open scoped unitInterval
variable {α : Type u} {x y z : α} [DirectedSpace α] {γ : Path x y}  {γ' : Path y z} {t₀ t₁ : I} {f : Path t₀ t₁}
theorem _root_.solution {x y x' y' : α} (γ : Path x y) (hx : x' = x) (hy : y' = y) (hγ : IsDipath γ) :
  IsDipath (γ.cast hx hy) := by
    subst_vars
    simpa only [Path.cast_rfl_rfl] using hγ
