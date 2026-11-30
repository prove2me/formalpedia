-- Prove2me | solution 1 for Auto.aux_measurePreserving_lastCoordinateSplit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:42:23.278389+00:00
-- url     : https://prove2.me/submissions/364764d4-5457-4942-aabc-658100f6448f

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
theorem _root_.solution (k : ℕ) :
    MeasurePreserving (aux_lastCoordinateSplit k) volume volume := by
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k))
      (volume : Measure (RealVector (k + 1))) volume := by
    simpa using
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k))
  have hswap : MeasurePreserving
      (Prod.swap : ℝ × RealVector k → RealVector k × ℝ) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (aux_volume_preserving_prod_swap (volume : Measure ℝ)
        (volume : Measure (RealVector k)))
  convert hswap.comp hsplit using 1
  funext x
  simp only [Function.comp_apply, aux_lastCoordinateSplit,
    MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  apply Prod.ext
  · funext i
    simp [Fin.init]
  · rfl
end Auto
