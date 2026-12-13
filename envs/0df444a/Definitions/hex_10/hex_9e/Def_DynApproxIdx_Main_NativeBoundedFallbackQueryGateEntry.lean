-- Prove2me | Definitions.hex_10.hex_9e.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateEntry
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryGateEntry
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:28:03.193132+00:00
-- url     : https://prove2.me/theorems/109e66e2-701a-5ca2-9d7a-ced4a95710fb
-- title:
--   Enter the bounded query dispatcher from the rejected hard-query slot
-- statement:
--   At the hard-query slot of the bounded fixed-scale machine, if the sticky rejection flag is set and the bounded query reader contract holds, the gate reaches the bounded dispatcher entry. It preserves the input stream and output, and the post-gate state still satisfies the reader contract.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3 and 9.

import Definitions.hex_da.hex_03.Def_DynApproxIdx_Main_NativeBoundedFallbackInputGateFrame
import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryGateEntry
open DynBrooks
open RangeTree.RAM
open NativeBoundedFallbackQueryInput (Input)
open NativeRejectedHardQuery (flagCell)

def Spec : Prop :=
  ∀ (σ bits frame a b tmp root inv k n : ℕ) (κ : QKind) (P tail : List ℕ)
    (s : NatState) (R : Program) (η : ℕ → BitVec bits) (hard rejected : ℕ)
    (c : Config bits),
    Input (cap σ) frame a b tmp root inv k n κ P tail s →
    NativeQueryPatternCutoff.Input (cap σ) n k κ s →
    s.mem 0=P.length → s.mem flagCell=1 →
    c.pc=hard → At R hard (NativeFallbackGate.code flagCell hard rejected) →
    Matches s (view c) →
    8*((NativeFallbackGate.loadFlag flagCell).degree+1)*Nat.clog 2 (σ+3)≤bits →
    ∃ (ticks : ℕ) (d : Config bits) (s' : NatState),
      ticks≤NativeFallbackGate.allowance flagCell ∧
      d=run R η c ticks ∧ d.pc=rejected ∧
      Input (cap σ) frame a b tmp root inv k n κ P tail s' ∧
      Matches s' (view d) ∧ s'.input=s.input ∧ s'.output=s.output
end DynApproxIdx.Main.NativeBoundedFallbackQueryGateEntry


