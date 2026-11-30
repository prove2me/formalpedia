-- Prove2me | solution 1 for Auto.aux_measurePreserving_singlyCancellativeCSFubiniReorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:41:42.640577+00:00
-- url     : https://prove2.me/submissions/4a83b9e2-f9c0-40b5-8570-b5068b10fe38

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) :
    MeasurePreserving (aux_singlyCancellativeCSFubiniReorder n k) volume volume := by
  let Y := RealVector k × RealVector k
  let X := RealVector (n - k)
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      Y × (ℝ × (ℝ × X)) ≃ᵐ (Y × ℝ) × (ℝ × X)) volume volume :=
    volume_preserving_prodAssoc.symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Y × ℝ))
        (MeasurableEquiv.prodComm : ℝ × X ≃ᵐ X × ℝ)) volume volume := by
    change MeasurePreserving
      (Prod.map (id : Y × ℝ → Y × ℝ) (Prod.swap : ℝ × X → X × ℝ)) volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure (Y × ℝ))).prod
        (aux_volume_preserving_prod_swap (volume : Measure ℝ) (volume : Measure X))
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (Y × ℝ) × (X × ℝ) ≃ᵐ Y × (ℝ × (X × ℝ))) volume volume :=
    volume_preserving_prodAssoc
  have h4 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Y) MeasurableEquiv.prodAssoc.symm :
        Y × (ℝ × (X × ℝ)) ≃ᵐ Y × ((ℝ × X) × ℝ)) volume volume := by
    exact (MeasurePreserving.id (volume : Measure Y)).prod volume_preserving_prodAssoc.symm
  have h5 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      Y × (ℝ × X) × ℝ ≃ᵐ (Y × (ℝ × X)) × ℝ) volume volume :=
    volume_preserving_prodAssoc.symm
  convert h5.comp (h4.comp (h3.comp (h2.comp h1))) using 1; rfl
end Auto
