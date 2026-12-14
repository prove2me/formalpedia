-- Prove2me | Definitions.hex_ef.hex_80.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateConditionalEntry
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryGateConditionalEntry
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T00:17:00.690801+00:00
-- url     : https://prove2.me/theorems/ef80d88a-5e15-51b8-8b78-356e26951c29
-- title:
--   Conditional bounded query input through the rejected-query gate
-- statement:
--   The rejected-query selector and cutoff gate preserve the bounded reader input and its conditional short-query snapshot callback. This lets the dispatcher enter either bounded route from the actual query-gate destination.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, rejected query dispatch.

import Definitions.hex_5a.hex_5c.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMConditional
import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryGateConditionalEntry
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackQueryRAMConditional (Input)
open NativeRejectedHardQuery (flagCell)

def Spec : Prop :=
  ∀ (σ bits frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind)
    (s : NatState) (R : Program) (η : ℕ → BitVec bits) (hard rejected : ℕ)
    (c : Config bits),
    Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s →
    s.mem flagCell=1 → c.pc=hard →
    At R hard (NativeFallbackGate.code flagCell hard rejected) →
    Matches s (view c) →
    8*((NativeFallbackGate.loadFlag flagCell).degree+1)*Nat.clog 2 (σ+3)≤bits →
    ∃ (ticks : ℕ) (d : Config bits) (s' : NatState),
      ticks≤NativeFallbackGate.allowance flagCell ∧
      d=run R η c ticks ∧ d.pc=rejected ∧
      Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s' ∧
      NativeQueryPatternCutoff.Input (cap σ) T.length k κ s' ∧
      Matches s' (view d) ∧ s'.input=s.input ∧ s'.output=s.output ∧
      ∀j,Outside 64 j → j≠7 → j≠8 → s'.mem j=s.mem j
end DynApproxIdx.Main.NativeBoundedFallbackQueryGateConditionalEntry


