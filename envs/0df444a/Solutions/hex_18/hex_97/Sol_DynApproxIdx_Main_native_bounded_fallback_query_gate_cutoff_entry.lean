-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_gate_cutoff_entry
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T22:38:22.019845+00:00
-- url     : https://prove2.me/submissions/8a4690c3-b1a1-4f81-81ce-71125b39758e

import Definitions.hex_c9.hex_25.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateCutoffEntry
import Theorems.hex_34.hex_0d.Thm_DynApproxIdx_Main_native_bounded_fallback_query_gate_entry
import Theorems.hex_44.hex_43.Thm_DynApproxIdx_Main_native_bounded_fallback_cutoff_input
import Theorems.hex_34.hex_0d.Thm_DynApproxIdx_Main_native_bounded_fallback_query_gate_entry
import Theorems.hex_44.hex_43.Thm_DynApproxIdx_Main_native_bounded_fallback_cutoff_input

open DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeBoundedFallbackQueryGateCutoffEntry.Spec := by
  intro σ bits frame a b tmp root inv k n κ P tail s R η hard rejected c input cutoff patternLen flag cpc code hmatches hwidth
  obtain ⟨ticks,d,s',tickBound,dEq,pc,input',match',inEq,outEq⟩ :=
    native_bounded_fallback_query_gate_entry σ bits frame a b tmp root inv k n κ P tail s R η hard rejected c
      input cutoff patternLen flag cpc code hmatches hwidth
  exact ⟨ticks,d,s',tickBound,dEq,pc,input',
    native_bounded_fallback_cutoff_input (cap σ) frame a b tmp root inv k n κ P tail s' input',
    match',inEq,outEq⟩
