-- Prove2me | solution 1 for Auto.aux_measurePreserving_concatVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:21:23.681768+00:00
-- url     : https://prove2.me/submissions/eb5e5f1d-9144-45db-ac94-d0f872c5f020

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
theorem _root_.solution (n k : ℕ) (hkn : k ≤ n) :
    MeasurePreserving (aux_concatVectorEquiv n k hkn) volume volume := by
  let hsplit := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin k ⊕ Fin (n - k) => ℝ)
  let hreindex := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ)
    (aux_concatIndexEquiv n k hkn)
  exact hreindex.comp (hsplit.symm _)
end Auto
