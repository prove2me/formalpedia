-- Prove2me | Definitions.hex_b7.hex_1a.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateRAMEntry
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryGateRAMEntry
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:41:27.072538+00:00
-- url     : https://prove2.me/theorems/b71ade91-b3d2-5668-9a94-587d827343a8
-- title:
--   Enter the bounded fallback query dispatcher with its live RAM inputs
-- statement:
--   From a query state selected by the rejected-query gate, the bounded query reader, snapshot-read callback, and pattern-cutoff inputs are all available at the dispatcher entry. The gate preserves the protected memory and query stream needed to reconstruct them.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9 and Appendix B.

import Definitions.hex_5a.hex_9f.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAM
import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryGateRAMEntry
open DynBrooks
open RangeTree.RAM
open NativeBoundedFallbackQueryRAM (Input)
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
end DynApproxIdx.Main.NativeBoundedFallbackQueryGateRAMEntry


