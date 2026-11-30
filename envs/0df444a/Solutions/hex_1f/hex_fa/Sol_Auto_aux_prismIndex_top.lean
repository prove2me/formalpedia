-- Prove2me | solution 1 for Auto.aux_prismIndex_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:08:00.762925+00:00
-- url     : https://prove2.me/submissions/14ce2778-23b2-4411-9a1a-e4e4dc6d4671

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
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) :
    prismIndex (n := n) (k := n) hn le_rfl (aux_topFiberIndex n) = aux_topIndex n hn := by
  apply Fin.ext
  change n - 1 + (aux_topFiberIndex n).val = n - 1
  change n - 1 + 0 = n - 1
  omega
end Auto
