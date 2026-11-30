-- Prove2me | solution 1 for Auto.aux_aToLambda.coordinateToEuclidean_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:38:44.443813+00:00
-- url     : https://prove2.me/submissions/0e90070d-272d-46dd-a4f7-f6eafe00916b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_56.hex_0c.Thm_Auto_aux_aToLambda_coordinate_measurePreserving

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution (d : ℕ) (i : Fin (d + 1)) :
    MeasurePreserving (coordinateToEuclidean d i) volume volume := by
  change MeasurePreserving
    (fun x : RealVector (d + 1) => WithLp.toLp 2 (coordinate d i x)) volume volume
  exact (PiLp.volume_preserving_toLp (Fin (d + 1))).comp
    (coordinate_measurePreserving d i)
end Auto.aux_aToLambda
