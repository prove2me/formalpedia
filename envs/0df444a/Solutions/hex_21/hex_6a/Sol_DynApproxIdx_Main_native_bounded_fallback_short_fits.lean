-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_short_fits
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T17:59:18.430557+00:00
-- url     : https://prove2.me/submissions/19668eae-5460-4662-805f-09a5f58b04b2

import Definitions.hex_7b.hex_13.Def_DynApproxIdx_Main_NativeBoundedFallbackShortFits

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (cutoff)

theorem solution : NativeBoundedFallbackShortFits.Spec := by
  intro sc w M N k σ i o bounded κ P op short
  rcases bounded with ⟨index,valid,lengths,letters,query,threshold,width⟩
  subst o
  refine ⟨index,valid,lengths,letters,?_,threshold,width⟩
  intro κ' P' h
  cases h
  rcases query κ P rfl with ⟨values,paths,lengthCut⟩
  refine ⟨?_,values,paths⟩
  apply lengthCut
  have cutLe : cutoff κ (textAt σ i).length k ≤ (textAt σ i).length+k := by
    by_cases hEdit : ShortWindow.canEdit κ <;> simp [cutoff,hEdit] <;> omega
  exact le_trans short cutLe
