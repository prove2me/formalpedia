-- Prove2me | solution 1 for Besicovitch.half_lt_barS
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:33.177104+00:00
-- url     : https://prove2.me/submissions/5fc6f836-0b08-4095-8e4b-a6ea19e197de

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
theorem _root_.solution : 1 / 2 < barS := half_lt_barS_and_barS_lt_one.1
end Besicovitch
