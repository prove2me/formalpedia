-- Prove2me | Definitions.hex_c9.hex_25.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateCutoffEntry
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryGateCutoffEntry
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:34:41.784372+00:00
-- url     : https://prove2.me/theorems/c925bc53-98cf-5516-b75a-49fca9ac2aac
-- title:
--   Preserve bounded fallback query cutoff data through the rejected-query gate
-- statement:
--   A bounded fallback query input and its pattern cutoff register input remain available after executing the rejected-query gate, allowing the selected bounded streaming route to start with the required machine state.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9 and Appendix B.

import Definitions.hex_10.hex_9e.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateEntry

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryGateCutoffEntry
open DynBrooks
open RangeTree.RAM
open NativeBoundedFallbackQueryInput (Input)

def Spec : Prop :=
  ∀ (σ bits frame a b tmp root inv k n : ℕ) (κ : QKind) (P tail : List ℕ)
    (s : NatState) (R : Program) (η : ℕ → BitVec bits) (hard rejected : ℕ)
    (c : Config bits),
    Input (cap σ) frame a b tmp root inv k n κ P tail s →
    NativeQueryPatternCutoff.Input (cap σ) n k κ s →
    s.mem 0=P.length → s.mem NativeRejectedHardQuery.flagCell=1 →
    c.pc=hard → At R hard (NativeFallbackGate.code NativeRejectedHardQuery.flagCell hard rejected) →
    Matches s (view c) →
    8*((NativeFallbackGate.loadFlag NativeRejectedHardQuery.flagCell).degree+1)*Nat.clog 2 (σ+3)≤bits →
    ∃ (ticks : ℕ) (d : Config bits) (s' : NatState),
      ticks≤NativeFallbackGate.allowance NativeRejectedHardQuery.flagCell ∧
      d=run R η c ticks ∧ d.pc=rejected ∧
      Input (cap σ) frame a b tmp root inv k n κ P tail s' ∧
      NativeQueryPatternCutoff.Input (cap σ) n k κ s' ∧
      Matches s' (view d) ∧ s'.input=s.input ∧ s'.output=s.output
end DynApproxIdx.Main.NativeBoundedFallbackQueryGateCutoffEntry


