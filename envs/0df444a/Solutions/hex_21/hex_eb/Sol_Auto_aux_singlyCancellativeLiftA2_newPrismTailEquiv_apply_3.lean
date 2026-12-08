-- Prove2me | solution 3 for Auto.aux_singlyCancellativeLiftA2_newPrismTailEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:19:54.402843+00:00
-- url     : https://prove2.me/submissions/181adad9-bac4-4c3e-9672-d7c8396c9616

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
theorem solution (k d : ℕ)
    (x : RealVector (d + 1)) :
    aux_singlyCancellativeLiftA2_newPrismTailEquiv k d x = aux_newPrismFiber k d x := by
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
  | (try unfold aux_singlyCancellativeLiftA2_newPrismTailEquiv; try unfold aux_newPrismFiber; first | rfl | simp_all | ring | omega | grind | aesop)
