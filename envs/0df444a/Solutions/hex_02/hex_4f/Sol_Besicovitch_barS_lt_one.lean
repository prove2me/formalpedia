-- Prove2me | solution 1 for Besicovitch.barS_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:33.629742+00:00
-- url     : https://prove2.me/submissions/317b6cbe-40fa-4c2f-89b4-1f3132d979e4

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Theorems.hex_f9.hex_e4.Thm_Besicovitch_half_lt_barS_and_barS_lt_one

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution : barS < 1 := half_lt_barS_and_barS_lt_one.2
end Besicovitch
