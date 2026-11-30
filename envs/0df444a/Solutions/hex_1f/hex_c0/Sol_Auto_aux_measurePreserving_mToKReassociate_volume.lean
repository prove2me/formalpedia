-- Prove2me | solution 1 for Auto.aux_measurePreserving_mToKReassociate_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:35:33.04168+00:00
-- url     : https://prove2.me/submissions/854c944a-1875-434b-89fa-822d408518a2

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_96.hex_50.Thm_Auto_aux_measurePreserving_mToKReassociate

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) :
    MeasurePreserving (aux_mToKReassociate k) volume volume := by
  change MeasurePreserving (aux_mToKReassociate k)
    (((volume : Measure (RealVector k)).prod (volume : Measure ℝ)).prod
      (volume : Measure (RealVector (k - 1))))
    ((volume : Measure (RealVector k)).prod
      ((volume : Measure (RealVector (k - 1))).prod (volume : Measure ℝ)))
  exact aux_measurePreserving_mToKReassociate k
end Auto
