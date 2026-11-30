-- Prove2me | solution 1 for Auto.aux_singlyCancellativeLiftA2_coordinateSum_newPrismFiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:10:06.353571+00:00
-- url     : https://prove2.me/submissions/64bb3943-b8e4-4bfd-8d3c-3202c304bb6a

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
theorem _root_.solution (k d : ℕ)
    (x : RealVector (d + 1)) :
    coordinateSum (aux_newPrismFiber k d x) = coordinateSum x := by
  let h : k + 1 + d - (k + 1) + 1 = d + 1 := by omega
  let e : Fin (d + 1) ≃ Fin (k + 1 + d - (k + 1) + 1) :=
    (Fin.castOrderIso h.symm).toEquiv
  unfold coordinateSum
  calc
    (∑ a, aux_newPrismFiber k d x a) =
        ∑ i, aux_newPrismFiber k d x (e i) := (Equiv.sum_comp e _).symm
    _ = ∑ i, x i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [e, aux_newPrismFiber]
end Auto
