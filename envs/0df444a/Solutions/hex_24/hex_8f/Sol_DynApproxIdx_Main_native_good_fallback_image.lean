-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_fallback_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T02:27:31.329038+00:00
-- url     : https://prove2.me/submissions/431fe715-eac3-4dc6-97cf-d1ea068b2a10

import Definitions.hex_64.hex_5f.Def_DynApproxIdx_Main_NativeGoodFallbackImage
import Theorems.hex_32.hex_85.Thm_DynApproxIdx_Main_native_fallback_ledger_stable

open DynApproxIdx.Main
open FixedScaleController (header)
open NativeRejectedHardQuery (flagCell)
open NativeFallbackLedger
open NativeDirectFixedScaleInvariant
open NativeGoodFallbackImage

private theorem raisedAgreement {w : ℕ} (a b : ℕ → BitVec w)
    (agree : ∀j,128 ≤ j → j ≠ header+2 → b j=a j) :
    ∀j,128 ≤ j → j ≠ header+2 →
      Function.update b flagCell 1 j = Function.update a flagCell 1 j := by
  intro j lower counter
  by_cases h : j = flagCell
  · subst j
    simp [flagCell, NativeRejectedHardQuery.flagCell]
  · simp [Function.update_of_ne h, agree j lower counter]

theorem solution : NativeGoodFallbackImage.Spec := by
  intro sc M X E N C w
  constructor
  · intro es ts coins a b ha agree
    rcases ha with ⟨flag, emptyHistory, fallback⟩
    have flagEq := agree flagCell (by norm_num [NativeRejectedHardQuery.flagCell, FixedScaleController.header])
      (by norm_num [NativeRejectedHardQuery.flagCell, FixedScaleController.header])
    have flag' : (b flagCell).toNat=0 := by rw [flagEq]; exact flag
    refine ⟨flag', emptyHistory, ?_⟩
    intro hne
    exact native_fallback_ledger_stable w sc M X E N C es.length ts
      (Function.update a flagCell 1) (Function.update b flagCell 1) (fallback hne)
      (raisedAgreement a b agree)
  · intro b power k s z initialized coins
    rcases initialized with ⟨_, _, headerImage, _, _⟩
    have hflag : (FixedScaleController.observe z).mem (FixedScaleController.header+12)=0 := by
      have := headerImage ⟨12, by decide⟩
      simpa [FixedScaleController.headerAt, FixedScaleController.headerWords,
        FixedScaleController.header] using this
    have hflag' : (z.mem flagCell).toNat=0 := by
      simpa [FixedScaleController.observe, FixedScaleController.header,
        NativeRejectedHardQuery.flagCell] using hflag
    exact ⟨hflag', by intro _; rfl, by intro h; exact False.elim (h rfl)⟩

