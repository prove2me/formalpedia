-- Prove2me | solution 1 for Auto.aux_positivityKernelShear_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:46:12.976427+00:00
-- url     : https://prove2.me/submissions/4e060411-3c0e-4f0c-9ae7-2f630f112a55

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
theorem _root_.solution (k : ℕ) (i : Fin (k + 1))
    (u : RealVector (k + 1) × ℝ) (q : ℝ) :
    aux_positivityKernelShear k i (u, q) =
      (((eraseVector i u.1, u.2 - q), u.1 i + q), q) := by
  simp [aux_positivityKernelShear, aux_eraseCoordinateSplit,
    aux_singlyCancellativeLiftScalarShear]
end Auto
