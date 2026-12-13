-- Prove2me | Definitions.hex_66.hex_76.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortPhysical
-- name    : DynApproxIdx_Main_NativeBoundedFallbackDispatchShortPhysical
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T20:07:23.956879+00:00
-- url     : https://prove2.me/theorems/66761dc7-3599-5968-80a9-10e3979eb534
-- title:
--   Run the bounded fallback query inside the assembled dispatcher
-- statement:
--   When execution enters the short-query target of the bounded fallback dispatcher, the established bounded fallback RAM query runs in the assembled machine. Its answer, cost, input consumption, progress, and per-step space bounds transfer to this route.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query input and bounded-space handling for the fixed-scale index.

import Definitions.hex_61.hex_44.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchCode
import Definitions.hex_8c.hex_bc.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryPhysical

namespace DynApproxIdx.Main.NativeBoundedFallbackDispatchShortPhysical
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackQueryRAM (Input fallbackTime)
open NativeBoundedFallbackQueryPhysical (command)
open NativeBoundedFallbackQueryInput (cutoff)
open NativeBoundedFallbackDispatchCode

def Spec : Prop :=
  ∀ (σ bits frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState),
    Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s →
    P.length≤cutoff κ T.length k →
    (8*((command frame).degree+1))*Nat.clog 2 (σ+3)≤bits →
    ∀ (R : Program) (η : ℕ→BitVec bits) (pc commit : ℕ) (c : Config bits),
      c.pc=pc+NativeBoundedFallbackDispatchCode.shortOffset →
      At R pc (NativeBoundedFallbackDispatchCode.code frame pc commit) →
      Matches s (view c) →
      ∃ (ticks : ℕ) (out : List ℕ) (q : NatState),
        ticks≤((command frame).emit.size+2)*(4*P.length+18+
          fallbackTime x P.length T.length k κ) ∧
        AnswerOK k P T out κ ∧
        let d:=run R η c ticks
        d.pc=pc+NativeBoundedFallbackDispatchCode.shortOffset+(command frame).emit.size ∧
        d.input=tail ∧ d.output=c.output++out ∧ Matches q (view d) ∧
        (∀j<ticks,¬IsCompleted R (run R η c j)) ∧
        ∀j≤ticks,(run R η c j).coinPos=c.coinPos ∧
          usedCells (run R η c j)≤usedCells c+j
end DynApproxIdx.Main.NativeBoundedFallbackDispatchShortPhysical


