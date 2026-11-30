-- Prove2me | solution 1 for Auto.aux_measurePreserving_cubeShift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:08.382718+00:00
-- url     : https://prove2.me/submissions/30fdd9aa-749c-48d7-9a92-bf23f2e19700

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
theorem _root_.solution (n k : ℕ) (hkn : k ≤ n) (h : Fin k → Fin 2)
    (u : RealVector k) :
    MeasurePreserving (cubeShift n k hkn h u) (volume : Measure (RealVector n)) volume := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector n)) :=
    isAddHaarMeasure_volume_pi (Fin n)
  exact measurePreserving_add_right (volume : Measure (RealVector n)) _
end Auto
