-- Prove2me | solution 1 for Auto.aux_singlyCancellativeLiftA2_newPrismTailEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:03.408129+00:00
-- url     : https://prove2.me/submissions/a6279bcc-4963-4c1d-9b22-a4747926ab46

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
    aux_singlyCancellativeLiftA2_newPrismTailEquiv k d x = aux_newPrismFiber k d x := by
  let h : k + 1 + d - (k + 1) + 1 = d + 1 := by omega
  let e : Fin (k + 1 + d - (k + 1) + 1) ≃ Fin (d + 1) :=
    (Fin.castOrderIso h).toEquiv
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (d + 1) => ℝ) e
  change E.symm x = aux_newPrismFiber k d x
  funext a
  calc
    E.symm x a = E (E.symm x) (e a) :=
      (MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin (d + 1) => ℝ) e (E.symm x) a).symm
    _ = x (e a) := congrFun (E.apply_symm_apply x) (e a)
    _ = x (Fin.cast h a) := by simp [e]
end Auto
