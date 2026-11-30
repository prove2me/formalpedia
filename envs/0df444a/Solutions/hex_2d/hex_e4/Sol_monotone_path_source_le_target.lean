-- Prove2me | solution 1 for monotone_path_source_le_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:08:01.162552+00:00
-- url     : https://prove2.me/submissions/a0a8394b-ac56-494b-a44c-7dd25924a8fc

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Basic
import Definitions.hex_60.hex_38.Def_Lean4_monotone_path

set_option autoImplicit true
open scoped unitInterval
theorem _root_.solution {α : Type*} {x y : α} [TopologicalSpace α] [Preorder α]
  {γ : Path x y} (hγ : Monotone γ) : x ≤ y :=
  calc
    x = γ 0 := γ.source.symm
    _ ≤ γ 1 := hγ (by norm_num : (0 : I) ≤ 1)
    _ = y := γ.target
