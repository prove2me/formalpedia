-- Prove2me | Definitions.hex_8c.hex_bc.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryPhysical
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryPhysical
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T17:31:38.641144+00:00
-- url     : https://prove2.me/theorems/8cbcf258-3b41-5709-8f0a-6994f8c37ab9
-- title:
--   Physical word-RAM correctness and resource bound for fallback queries
-- statement:
--   The command-level fallback query proof lifts to the compiled word-RAM program under the stated word-width bound. Every run consumes the query input, appends the correct answer, advances to the end of the command, does not complete prematurely, preserves the coin position, and uses at most one new cell per machine step. Its time is bounded by the code-size factor times the fallback RAM cost, with no case distinction needed in the physical theorem.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; deterministic command-link theorem.

import Definitions.hex_5a.hex_9f.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAM
import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryPhysical
open DynBrooks
open RangeTree.RAM
open NativeBoundedFallbackQueryRAM (Input)

def command (frame : ℕ) := NativeBoundedFallbackQueryRAM.program frame

def Spec : Prop :=
  ∀ (σ bits frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState),
    Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s →
    (8*((command frame).degree+1))*Nat.clog 2 (σ+3)≤bits →
    ∀ (R : Program) (η : ℕ→BitVec bits) (pc : ℕ) (c : Config bits),
      c.pc=pc → At R pc ((command frame).emit.code pc) → Matches s (view c) →
      ∃ (ticks : ℕ) (out : List ℕ) (q : NatState),
        ticks≤((command frame).emit.size+2)*(4*P.length+18+
          NativeBoundedFallbackQueryRAM.fallbackTime x P.length T.length k κ) ∧
        AnswerOK k P T out κ ∧
        let d:=run R η c ticks
        d.pc=pc+(command frame).emit.size ∧ d.input=tail ∧ d.output=c.output++out ∧
        Matches q (view d) ∧
        (∀j<ticks,¬IsCompleted R (run R η c j)) ∧
        ∀j≤ticks,(run R η c j).coinPos=c.coinPos ∧ usedCells (run R η c j)≤usedCells c+j
end DynApproxIdx.Main.NativeBoundedFallbackQueryPhysical


