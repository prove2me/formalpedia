-- Prove2me | solution 1 for Auto.aux_measurePreserving_singlyCancellativeA2GroupedLastCoordinateMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:42:18.129646+00:00
-- url     : https://prove2.me/submissions/f95ffe97-e107-4b52-b059-0f260e374ddb

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_42.hex_33.Thm_Auto_aux_measurePreserving_lastCoordinateSplit

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeA2GroupedLastCoordinateMap k d) volume volume := by
  let e := (aux_lastCoordinateSplit k).toHomeomorph.toMeasurableEquiv
  have hsplit : MeasurePreserving e volume volume := by
    simpa [e] using aux_measurePreserving_lastCoordinateSplit k
  have hinv : MeasurePreserving e.symm volume volume := hsplit.symm e
  have hpair : MeasurePreserving (Prod.map e.symm e.symm) volume volume := by
    simpa only [Measure.volume_eq_prod] using hinv.prod hinv
  have hpairq : MeasurePreserving
      (Prod.map (Prod.map e.symm e.symm) (id : ℝ → ℝ)) volume volume := by
    simpa only [Measure.volume_eq_prod, id_eq] using
      hpair.prod (MeasurePreserving.id (volume : Measure ℝ))
  have hwhole := hpairq.prod (MeasurePreserving.id (volume : Measure (RealVector (d + 1))))
  convert hwhole using 1 <;> rfl
end Auto
