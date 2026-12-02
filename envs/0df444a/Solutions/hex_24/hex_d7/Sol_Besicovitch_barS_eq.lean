-- Prove2me | solution 1 for Besicovitch.barS_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:08.183079+00:00
-- url     : https://prove2.me/submissions/ceb37df0-b837-47ec-96ad-081f34c9d58b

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
theorem _root_.solution : barS = 6934 / 10000 := by
  norm_num [barS, barC]
end Besicovitch
