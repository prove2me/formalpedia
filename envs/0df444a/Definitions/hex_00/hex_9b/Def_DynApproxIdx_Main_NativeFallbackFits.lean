-- Prove2me | Definitions.hex_00.hex_9b.Def_DynApproxIdx_Main_NativeFallbackFits
-- name    : DynApproxIdx_Main_NativeFallbackFits
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T09:25:38.060268+00:00
-- url     : https://prove2.me/theorems/009ba292-e72f-51c5-9dc0-68d860dc8f32
-- title:
--   Every operation of a restricted sequence fits the fallback mode
-- statement:
--   On a restricted sequence and a word whose size is at least d times the binary logarithm of s+maxLen+maxWord+3, with d at least the width factor of the fallback programs, every operation fits the fallback mode with scale s+maxLen+maxWord, length bound maxLen+maxWord+1 and the sequence length as the operation bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_eb.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedger

namespace DynApproxIdx.Main.NativeFallbackFits
open NativeFallbackImage (Fits)

/-- A word-size factor covering every fallback program of the installed machine. -/
def fallbackWidth : ℕ :=
  8*(NativeRunRejectedEdit.program.degree+1)+8*(FixedScaleDispatch.increment.degree+1)+
    8*((NativeFallbackGate.loadFlag NativeRejectedHardQuery.flagCell).degree+1)+
    8*((NativeFallbackQueryHandler.program NativeFallbackEditFrame.base).degree+1)

/-- On a restricted sequence and a word of at least `d·⌈log₂(s+maxLen+maxWord+3)⌉` bits with
`fallbackWidth ≤ d`, every operation fits the fallback mode with scale `s+maxLen+maxWord`,
length bound `maxLen+maxWord+1` and `N = |σ|`. -/
def Spec : Prop :=
  ∀ (k s : ℕ) (σ : List Op) (w d : ℕ),1 ≤ k → RestrictedSeq k s σ → fallbackWidth ≤ d →
    d*Nat.clog 2 (s+maxLen k σ+maxWord σ+3) ≤ w →
    ∀ i o,σ[i]?=some o → Fits (s+maxLen k σ+maxWord σ) w (maxLen k σ+maxWord σ+1) σ.length k σ i o
end DynApproxIdx.Main.NativeFallbackFits


