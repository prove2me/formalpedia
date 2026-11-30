-- Prove2me | solution 2 for testFunctions_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:54.220393+00:00
-- url     : https://prove2.me/submissions/50e51129-0a48-4c1f-b9e9-6ed20c20692a

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory
theorem _root_.solution {Ω Ω' : Set ℂ} (h : Ω ⊆ Ω') : testFunctions Ω ≤ testFunctions Ω' :=
  fun _ ⟨hu, hu', hu''⟩ => ⟨hu, hu', hu''.trans h⟩
