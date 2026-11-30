-- Prove2me | solution 1 for Auto.aux_measurePreserving_prismTailSplit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:27:55.367448+00:00
-- url     : https://prove2.me/submissions/f0277b41-44b5-4397-8887-4990825dabda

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
theorem _root_.solution (d : ℕ) (j : Fin (d + 1)) :
    MeasurePreserving (aux_prismTailSplitEquiv d j) volume volume :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) j
end Auto
