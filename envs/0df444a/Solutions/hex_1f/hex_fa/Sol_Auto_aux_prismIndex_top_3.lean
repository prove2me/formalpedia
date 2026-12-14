-- Prove2me | solution 3 for Auto.aux_prismIndex_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:28.416207+00:00
-- url     : https://prove2.me/submissions/36e2b01f-b3f8-4a17-a4c1-9327460fb63d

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold le_rfl; try unfold aux_topFiberIndex; try unfold aux_topIndex; first | rfl | simp_all | ring | omega | grind | aesop)
