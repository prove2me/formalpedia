-- Prove2me | solution 1 for Auto.aux_measurePreserving_baseReorderOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:23:45.919537+00:00
-- url     : https://prove2.me/submissions/caf2420a-5206-4de2-88a7-bc6bff2168e7

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    MeasurePreserving (aux_baseReorderOne n) volume volume := by
  let e1 := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have he1 : MeasurePreserving e1 volume volume := by
    simpa [e1] using volume_preserving_piUnique (fun _ : Fin 1 => ℝ)
  have hpairs : MeasurePreserving (Prod.map e1 e1) volume volume := by
    simpa only [Measure.volume_eq_prod] using he1.prod he1
  have hright : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (RealVector (n - 1 + 1)))
        (MeasurableEquiv.prodCongr e1 e1)) volume volume := by
    change MeasurePreserving (Prod.map (id : RealVector (n - 1 + 1) → RealVector (n - 1 + 1))
      (Prod.map e1 e1)) volume volume
    simpa only [Measure.volume_eq_prod] using
      (MeasurePreserving.id (volume : Measure (RealVector (n - 1 + 1)))).prod hpairs
  have hswap : MeasurePreserving
      (MeasurableEquiv.prodComm :
        ((RealVector 1 × RealVector 1) × RealVector (n - 1 + 1)) ≃ᵐ
          (RealVector (n - 1 + 1) × (RealVector 1 × RealVector 1))) volume volume := by
    change MeasurePreserving (Prod.swap :
      ((RealVector 1 × RealVector 1) × RealVector (n - 1 + 1)) →
        (RealVector (n - 1 + 1) × (RealVector 1 × RealVector 1))) volume volume
    exact aux_volume_preserving_prod_swap
      (volume : Measure (RealVector 1 × RealVector 1))
      (volume : Measure (RealVector (n - 1 + 1)))
  change MeasurePreserving
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (RealVector (n - 1 + 1)))
      (MeasurableEquiv.prodCongr e1 e1)) ∘ MeasurableEquiv.prodComm) volume volume
  exact hright.comp hswap
end Auto
