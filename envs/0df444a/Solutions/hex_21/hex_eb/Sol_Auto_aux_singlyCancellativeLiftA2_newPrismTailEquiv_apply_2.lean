-- Prove2me | solution 2 for Auto.aux_singlyCancellativeLiftA2_newPrismTailEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:06:28.506577+00:00
-- url     : https://prove2.me/submissions/10f69dfc-35fa-4ef8-a98f-1ec1a629427c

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
  rfl
