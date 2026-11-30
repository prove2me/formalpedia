-- Prove2me | solution 1 for Auto.aux_measurePreserving_singlyCancellativeLiftA2_newPrismTailEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:09:36.250565+00:00
-- url     : https://prove2.me/submissions/298186d7-4a8b-4ffa-b97a-a5ca546a6e5b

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
theorem _root_.solution
    (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeLiftA2_newPrismTailEquiv k d) volume volume := by
  let h : k + 1 + d - (k + 1) + 1 = d + 1 := by omega
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (d + 1) => ℝ)
    (Fin.castOrderIso h).toEquiv).symm _
end Auto
