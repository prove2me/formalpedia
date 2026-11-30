-- Prove2me | solution 1 for Auto.aux_singlyCancellativeA2_integral_cornerProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:07:37.776376+00:00
-- url     : https://prove2.me/submissions/a5986cd2-7fdd-42f3-b2d7-f4cf7de90253

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_f7.hex_0c.Thm_Auto_aux_singlyCancellativeA2CoordinatesGroupedEquiv_coe
public import Theorems.hex_62.hex_fe.Thm_Auto_aux_measurePreserving_singlyCancellativeA2CoordinatesGroupedEquiv
public import Theorems.hex_6a.hex_d0.Thm_Auto_aux_singlyCancellativeA2CoordinatesGrouped_cornerProduct

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ) (hk : 1 ≤ k)
    (F : Fin (k + 1 + d) → RealVector (k + 1 + d) → ℝ)
    (G : aux_singlyCancellativeA2Target k d → ℝ) :
    (∫ p : aux_singlyCancellativeA2GroupedSource k d,
      G (aux_singlyCancellativeA2CoordinatesGrouped k d p) *
        aux_singlyCancellativeA2SourceCornerProduct k d hk F p) =
      ∫ z : aux_singlyCancellativeA2Target k d,
        G z * aux_singlyCancellativeA2TargetCornerProduct k d F z := by
  let H : aux_singlyCancellativeA2Target k d → ℝ := fun z =>
    G z * aux_singlyCancellativeA2TargetCornerProduct k d F z
  calc
    (∫ p : aux_singlyCancellativeA2GroupedSource k d,
        G (aux_singlyCancellativeA2CoordinatesGrouped k d p) *
          aux_singlyCancellativeA2SourceCornerProduct k d hk F p) =
        ∫ p : aux_singlyCancellativeA2GroupedSource k d,
          H (aux_singlyCancellativeA2CoordinatesGrouped k d p) := by
            apply integral_congr_ae
            filter_upwards [] with p
            dsimp [H]
            rw [← aux_singlyCancellativeA2CoordinatesGrouped_cornerProduct k d hk F p]
    _ = ∫ z : aux_singlyCancellativeA2Target k d,
        G z * aux_singlyCancellativeA2TargetCornerProduct k d F z := by
      have hcomp :
          (∫ p : aux_singlyCancellativeA2GroupedSource k d,
            H (aux_singlyCancellativeA2CoordinatesGroupedEquiv k d p)) =
            ∫ z : aux_singlyCancellativeA2Target k d, H z := by
        exact
          (aux_measurePreserving_singlyCancellativeA2CoordinatesGroupedEquiv k d).integral_comp' H
      rw [aux_singlyCancellativeA2CoordinatesGroupedEquiv_coe] at hcomp
      simpa [H] using hcomp
end Auto
