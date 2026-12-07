-- Prove2me | solution 2 for Auto.aux_prismIndex_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:10:55.099479+00:00
-- url     : https://prove2.me/submissions/dc7ee9f0-5a72-4db6-ae5a-8af7eff95ebb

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
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    prismIndex (n := n) (k := n) hn le_rfl (aux_topFiberIndex n) = aux_topIndex n hn := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
