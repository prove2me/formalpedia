-- Prove2me | solution 1 for Auto.aux_tensorSquareExtensionEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:41:20.65575+00:00
-- url     : https://prove2.me/submissions/8a03d477-cd0c-493c-8550-6998f2bc6edb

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
theorem _root_.solution (d : ℕ) (i : Fin (d + 1))
    (y : RealVector (d + 1) × RealVector (d + 1)) :
    aux_tensorSquareExtensionEquiv d i y =
      ((eraseVector i y.1, eraseVector i y.2), (y.1 i, y.2 i)) := by
  simp [aux_tensorSquareExtensionEquiv, aux_eraseCoordinateSplit,
    aux_cauchySchwarzLiftReassociate]
end Auto
