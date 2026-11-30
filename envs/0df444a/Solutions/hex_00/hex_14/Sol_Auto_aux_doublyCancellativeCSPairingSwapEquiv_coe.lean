-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSPairingSwapEquiv_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:11:04.978402+00:00
-- url     : https://prove2.me/submissions/cb95f861-549f-4d42-937e-f5f6d2139b99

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
theorem _root_.solution (k : ℕ) :
    (aux_doublyCancellativeCSPairingSwapEquiv k :
      aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) →
        aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1)) =
      aux_doublyCancellativeCSPairingSwap k := by
  funext p
  rfl
end Auto
