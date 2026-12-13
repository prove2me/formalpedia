-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_seed
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T06:55:20.054156+00:00
-- url     : https://prove2.me/submissions/fbb30080-cb84-4c5f-b756-404c521b96e9

import Definitions.hex_a8.hex_be.Def_DynApproxIdx_Main_NativeGoodGlobalDictionarySeed

open DynApproxIdx.Main
open NativeGoodGlobalDictionarySeed FixedScaleController NumericParsePass
open OrderedNameTable SignatureArena SignatureProvenance RangeTree.RAM

theorem solution : NativeGoodGlobalDictionarySeed.Spec := by
  intro w b power k scale σ z hInit
  rcases hInit with ⟨_, _, hHeader, _, _⟩
  let U := FixedScaleController.arenaSize b power scale
  let top := FixedScaleController.firstSource b scale
  have h8 : (FixedScaleController.observe z).mem (FixedScaleController.header + 8) = top := by
    have h := hHeader ⟨8, by decide⟩
    simpa [U, top, FixedScaleController.header, FixedScaleController.headerWords] using h
  have h9 : (FixedScaleController.observe z).mem (FixedScaleController.header + 9) = 0 := by
    have h := hHeader ⟨9, by decide⟩
    simpa [U, top, FixedScaleController.header, FixedScaleController.headerWords] using h
  have h10 : (FixedScaleController.observe z).mem (FixedScaleController.header + 10) = U := by
    have h := hHeader ⟨10, by decide⟩
    simpa [U, top, FixedScaleController.header, FixedScaleController.headerWords] using h
  refine ⟨h8, h9, h10, ?_, ?_, ?_⟩
  · simpa [SignatureArena.optionPlaced, h9]
  · simp [NumericParsePass.models, OrderedNameTable.valid, OrderedNameTable.count,
      OrderedNameTable.Names, OrderedNameTable.sorted, MeasuredSequence.Sound,
      MeasuredSequence.flatten]
  · simp [SignatureProvenance.optional]
