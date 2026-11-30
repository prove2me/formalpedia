-- Prove2me | solution 1 for Auto.aux_coordinateSum_doublyCancellativeConstTail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:11:18.828999+00:00
-- url     : https://prove2.me/submissions/b4c32649-6916-4372-b6cf-70557bc85876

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
theorem _root_.solution (k : ℕ) (t : ℝ) :
    coordinateSum (fun _ : Fin (k + 1 + 1 - (k + 1)) => t) = t := by
  unfold coordinateSum
  let i0 : Fin (k + 1 + 1 - (k + 1)) := ⟨0, by omega⟩
  rw [Finset.sum_eq_single i0]
  · intro i _ hi
    exfalso
    apply hi
    apply Fin.ext
    omega
  · simp
end Auto
