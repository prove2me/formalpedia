-- Prove2me | Definitions.hex_d8.hex_34.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateSafeEntry
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryGateSafeEntry
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:56:44.291089+00:00
-- url     : https://prove2.me/theorems/d8343643-cccc-55d5-9f75-d2d1d45d91fe
-- title:
--   Carry the framed query input through the rejected-query gate
-- statement:
--   The rejected-query gate preserves the high-memory text and parse data while selecting the bounded fallback route. A framed short-query snapshot callback therefore remains valid at the dispatcher entry, together with the bounded reader and cutoff inputs.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9 and Appendix B.

import Definitions.hex_f5.hex_ef.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafe
import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryGateSafeEntry
open DynBrooks
open RangeTree.RAM
open NativeBoundedFallbackQueryRAMSafe (Input)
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
end DynApproxIdx.Main.NativeBoundedFallbackQueryGateSafeEntry


