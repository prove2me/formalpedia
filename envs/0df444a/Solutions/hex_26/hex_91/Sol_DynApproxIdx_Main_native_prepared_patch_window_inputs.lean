-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepared_patch_window_inputs
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T21:34:27.744717+00:00
-- url     : https://prove2.me/submissions/e2fddca0-e055-4cff-9b68-90214ad36d3f

import Definitions.hex_69.hex_e5.Def_DynApproxIdx_Main_NativePreparedPatchWindowInputs

open DynApproxIdx.Main
open NativePreparedPatchWindowInputs NativePrepareEditPatchBuffers NativePatchWindowLoad
open NativeNumericFormation NativeEditFringes NativeRunBoundaries OrderedNameTable
open NativeNumericBatch (wordCharge)
open SignatureArena RangeTree.RAM FixedScaleController

theorem solution : NativePreparedPatchWindowInputs.Spec := by
  intro op U i bo bn x dec name before after w side s d hresult
  intro R B top root oldLast newLast oldSrc newSrc mode L
  dsimp only
  intro oldLayout newLayout
  rcases hresult with ⟨_, _, _, _, hold, hnew, _⟩
  rcases oldLayout with ⟨hfit, hcontrol, hsource, hmiddle, hradix, htop,
    hcapacity, hsymbols, htree, hruns⟩
  rcases newLayout with ⟨hfit', hcontrol', hsource', hmiddle', hradix', htop',
    hcapacity', hsymbols', htree', hruns'⟩
  constructor
  · refine ⟨hfit, hcontrol, ?_, hsource, hmiddle, hradix, htop, hcapacity, hsymbols, htree, hruns⟩
    simpa [NativePatchWindowLoad.startField, NativePatchWindowLoad.limitField] using hold
  · refine ⟨hfit', hcontrol', ?_, hsource', hmiddle', hradix', htop', hcapacity', hsymbols', htree', hruns'⟩
    simpa [NativePatchWindowLoad.startField, NativePatchWindowLoad.limitField] using hnew
