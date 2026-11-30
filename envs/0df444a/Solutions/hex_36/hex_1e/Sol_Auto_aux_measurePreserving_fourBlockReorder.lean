-- Prove2me | solution 1 for Auto.aux_measurePreserving_fourBlockReorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:12:13.420451+00:00
-- url     : https://prove2.me/submissions/b32a86a0-3a69-4ce3-9ca4-b9ef308ee297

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
theorem _root_.solution (k d : ℕ) :
    MeasurePreserving (aux_fourBlockReorder k d) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (RealVector k × (ℝ × RealVector d)) × ℝ ≃ᵐ
          RealVector k × ((ℝ × RealVector d) × ℝ)) volume volume :=
    volume_preserving_prodAssoc (α₁ := RealVector k) (β₁ := ℝ × RealVector d) (γ₁ := ℝ)
  have h2a : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (ℝ × RealVector d) × ℝ ≃ᵐ ℝ × (RealVector d × ℝ)) volume volume :=
    volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := RealVector d) (γ₁ := ℝ)
  have h2b : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.prodComm : RealVector d × ℝ ≃ᵐ ℝ × RealVector d)) volume volume := by
    change MeasurePreserving (Prod.map (id : ℝ → ℝ)
      (Prod.swap : RealVector d × ℝ → ℝ × RealVector d)) volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure ℝ)).prod
        (aux_volume_preserving_prod_swap (volume : Measure (RealVector d)) (volume : Measure ℝ))
  have h2c : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      ℝ × (ℝ × RealVector d) ≃ᵐ (ℝ × ℝ) × RealVector d) volume volume :=
    (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := RealVector d)).symm
  let e2 : (ℝ × RealVector d) × ℝ ≃ᵐ (ℝ × ℝ) × RealVector d :=
    MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.prodComm : RealVector d × ℝ ≃ᵐ ℝ × RealVector d)).trans
        MeasurableEquiv.prodAssoc.symm)
  have h2 : MeasurePreserving e2 volume volume := by
    change MeasurePreserving (MeasurableEquiv.prodAssoc.symm ∘
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.prodComm : RealVector d × ℝ ≃ᵐ ℝ × RealVector d)) ∘
        MeasurableEquiv.prodAssoc)) volume volume
    exact h2c.comp (h2b.comp h2a)
  have h2' : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (RealVector k)) e2) volume volume := by
    change MeasurePreserving (Prod.map (id : RealVector k → RealVector k) e2) volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure (RealVector k))).prod h2
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      RealVector k × ((ℝ × ℝ) × RealVector d) ≃ᵐ
        (RealVector k × (ℝ × ℝ)) × RealVector d) volume volume :=
    (volume_preserving_prodAssoc (α₁ := RealVector k) (β₁ := ℝ × ℝ) (γ₁ := RealVector d)).symm
  have hsplit : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      RealVector k × (ℝ × ℝ) ≃ᵐ (RealVector k × ℝ) × ℝ) volume volume :=
    (volume_preserving_prodAssoc (α₁ := RealVector k) (β₁ := ℝ) (γ₁ := ℝ)).symm
  have h4 : MeasurePreserving (MeasurableEquiv.prodCongr
      (MeasurableEquiv.prodAssoc.symm : RealVector k × (ℝ × ℝ) ≃ᵐ (RealVector k × ℝ) × ℝ)
      (MeasurableEquiv.refl (RealVector d))) volume volume := by
    change MeasurePreserving
      (Prod.map (MeasurableEquiv.prodAssoc.symm :
        RealVector k × (ℝ × ℝ) → (RealVector k × ℝ) × ℝ)
        (id : RealVector d → RealVector d)) volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      hsplit.prod (MeasurePreserving.id (volume : Measure (RealVector d)))
  have htotal := h4.comp (h3.comp (h2'.comp h1))
  convert htotal using 1; rfl
end Auto
