-- Prove2me | solution 1 for Auto.aux_measurePreserving_doublyCancellativeRawPairingTailScalarEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:11:20.623928+00:00
-- url     : https://prove2.me/submissions/16c65028-c7aa-4bbb-8f1a-2e6072332a47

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
theorem _root_.solution
    (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeRawPairingTailScalarEquiv k)
      volume volume := by
  let : Unique (Fin (k + 1 + 1 - (k + 1))) := by
    have hd : k + 1 + 1 - (k + 1) = 1 := by omega
    simpa only [hd] using (inferInstance : Unique (Fin 1))
  simpa [aux_doublyCancellativeRawPairingTailScalarEquiv] using
    (volume_preserving_piUnique
      (fun _ : Fin (k + 1 + 1 - (k + 1)) => ℝ))
end Auto
