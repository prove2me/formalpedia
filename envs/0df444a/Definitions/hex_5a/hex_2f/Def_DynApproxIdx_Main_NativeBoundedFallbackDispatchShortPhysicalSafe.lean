-- Prove2me | Definitions.hex_5a.hex_2f.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortPhysicalSafe
-- name    : DynApproxIdx_Main_NativeBoundedFallbackDispatchShortPhysicalSafe
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:55:18.609125+00:00
-- url     : https://prove2.me/theorems/5a2f8b0e-af07-50e0-8ca8-af1699b04ffe
-- title:
--   Short physical route with a framed snapshot callback
-- statement:
--   In the assembled bounded dispatcher, the short route executes the exact fallback query under a framed snapshot callback, returning its answer and preserving the per-step RAM resource bounds.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9 and Appendix B.

import Definitions.hex_61.hex_44.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchCode
import Definitions.hex_50.hex_e0.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryPhysicalSafe

namespace DynApproxIdx.Main.NativeBoundedFallbackDispatchShortPhysicalSafe
open DynBrooks RangeTree.RAM SignatureArena
open NativeBoundedFallbackDispatchCode (code shortOffset shortCommand)

def Spec : Prop :=
  ∀ (σ bits frame B top root inv a b tmp k : ℕ) (x : Option Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState),
    NativeBoundedFallbackQueryRAMSafe.Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s →
    P.length≤NativeBoundedFallbackQueryInput.cutoff κ T.length k →
    (8*((NativeBoundedFallbackQueryPhysicalSafe.command frame).degree+1))*Nat.clog 2 (σ+3)≤bits →
    ∀ (R : Program) (η : ℕ→BitVec bits) (pc commit : ℕ) (c : Config bits),
      c.pc=pc+shortOffset → At R pc (code frame pc commit) → Matches s (view c) →
      ∃ (ticks : ℕ) (out : List ℕ) (q : NatState),
        ticks≤((shortCommand frame).emit.size+2)*(4*P.length+18+
          NativeBoundedFallbackQueryRAMSafe.fallbackTime x P.length T.length k κ) ∧
        AnswerOK k P T out κ ∧
        let d:=run R η c ticks
        d.pc=pc+shortOffset+(shortCommand frame).emit.size ∧ d.input=tail ∧ d.output=c.output++out ∧
        Matches q (view d) ∧
        (∀j<ticks,¬IsCompleted R (run R η c j)) ∧
        ∀j≤ticks,(run R η c j).coinPos=c.coinPos ∧ usedCells (run R η c j)≤usedCells c+j
end DynApproxIdx.Main.NativeBoundedFallbackDispatchShortPhysicalSafe


