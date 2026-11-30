-- Prove2me | solution 1 for Auto.aux_finCast_succAbove
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:48.705383+00:00
-- url     : https://prove2.me/submissions/9a433004-eb11-4e0b-a5b1-26f859034e3a

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {a b : ℕ} (e : a = b) (p : Fin (a + 1)) (i : Fin a) :
    Fin.cast (congrArg Nat.succ e) (p.succAbove i) =
      (Fin.cast (congrArg Nat.succ e) p).succAbove (Fin.cast e i) := by
  cases e
  rfl
end Auto
