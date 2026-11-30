-- Prove2me | solution 1 for Auto.aux_cauchySchwarzLiftEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:34:23.208133+00:00
-- url     : https://prove2.me/submissions/a4f1ee5e-6ec7-41ac-b6ca-d1326351e0c1

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ)
    (y : RealVector (k + 1) × RealVector (k + 1)) :
    aux_cauchySchwarzLiftEquiv k y =
      ((fun i => y.1 i.castSucc, fun i => y.2 i.castSucc),
        (y.1 (Fin.last k), y.2 (Fin.last k))) := by
  simp [aux_cauchySchwarzLiftEquiv, aux_lastCoordinateSplit,
    aux_cauchySchwarzLiftReassociate]
end Auto
