-- Prove2me | solution 1 for Auto.aux_measurePreserving_singlyCancellativeA2SourceSquareReorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:59:10.226007+00:00
-- url     : https://prove2.me/submissions/0e156482-b7f1-4f3b-be35-5c0291adaf31

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_8a.hex_b8.Thm_Auto_aux_measurePreserving_oldPrismTailEquiv
public import Theorems.hex_94.hex_24.Thm_Auto_aux_measurePreserving_prodCongr
public import Theorems.hex_f4.hex_4e.Thm_Auto_aux_measurePreserving_fourBlockTranspose
public import Theorems.hex_52.hex_0f.Thm_Auto_aux_measurePreserving_outerSquareReorder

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
    MeasurePreserving (aux_singlyCancellativeA2SourceSquareReorder k d) volume volume := by
  let Y := RealVector k
  let X' := RealVector (k + 1 + d - k)
  let A := (Y × ℝ) × (Y × ℝ)
  have h0 : MeasurePreserving
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl A) (aux_oldPrismTailEquiv k d))
        (MeasurableEquiv.refl ℝ)) volume volume := by
    apply aux_measurePreserving_prodCongr
    · apply aux_measurePreserving_prodCongr
      · exact MeasurePreserving.id volume
      · exact aux_measurePreserving_oldPrismTailEquiv k d
    · exact MeasurePreserving.id volume
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.prodCongr (aux_fourBlockTranspose Y ℝ Y ℝ)
          (MeasurableEquiv.refl X')) (MeasurableEquiv.refl ℝ)) volume volume := by
    apply aux_measurePreserving_prodCongr
    · apply aux_measurePreserving_prodCongr
      · exact aux_measurePreserving_fourBlockTranspose Y ℝ Y ℝ
      · exact MeasurePreserving.id volume
    · exact MeasurePreserving.id volume
  have h2 : MeasurePreserving
      (aux_outerSquareReorder (Y × Y) (ℝ × ℝ) X' ℝ) volume volume :=
    aux_measurePreserving_outerSquareReorder (Y × Y) (ℝ × ℝ) X' ℝ
  convert h2.comp (h1.comp h0) using 1
  funext p
  rfl
end Auto
