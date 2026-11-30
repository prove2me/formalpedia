-- Prove2me | solution 1 for testFunctions_mono
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:26:57.419469+00:00
-- url     : https://prove2.me/submissions/82777ac9-d7fd-4043-95de-2b9fb7b80e89

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory

theorem solution {Ω Ω' : Set ℂ} (h : Ω ⊆ Ω') : testFunctions Ω ≤ testFunctions Ω' := by
  intro u hu
  exact ⟨hu.1, hu.2.1, hu.2.2.trans h⟩
