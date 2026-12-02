-- Prove2me | solution 1 for Besicovitch.barC_mem_isolation_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:08.648102+00:00
-- url     : https://prove2.me/submissions/5602fa31-58a7-4938-bf5d-448ad8db0e4d

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    13867999999999999 / 10 ^ 16 < barC ∧ barC < 13868000000000001 / 10 ^ 16 := by
  constructor <;> norm_num [barC]
end Besicovitch
