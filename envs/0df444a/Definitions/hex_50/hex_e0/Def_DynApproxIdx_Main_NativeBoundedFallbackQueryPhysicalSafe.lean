-- Prove2me | Definitions.hex_50.hex_e0.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryPhysicalSafe
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryPhysicalSafe
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:53:39.356528+00:00
-- url     : https://prove2.me/theorems/50e0ed2f-3fea-5773-b1c1-eddeb38fdd3c
-- title:
--   Physically execute the framed bounded fallback query
-- statement:
--   The bounded fallback query can be run as a physical word-RAM command from an assembled program. It returns an exact answer, consumes the query input and obeys the command-based time and space bounds under the framed snapshot callback.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9 and Appendix B.

import Definitions.hex_f5.hex_ef.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafe
import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryPhysicalSafe
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackQueryRAMSafe (Input)

def command (frame : ℕ) := NativeBoundedFallbackQueryRAMSafe.program frame

def Spec : Prop :=
  ∀ (σ bits frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState),
    Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s →
    (8*((command frame).degree+1))*Nat.clog 2 (σ+3)≤bits →
    ∀ (R : Program) (η : ℕ→BitVec bits) (pc : ℕ) (c : Config bits),
      c.pc=pc → At R pc ((command frame).emit.code pc) → Matches s (view c) →
      ∃ (ticks : ℕ) (out : List ℕ) (q : NatState),
        ticks≤((command frame).emit.size+2)*(4*P.length+18+
          NativeBoundedFallbackQueryRAMSafe.fallbackTime x P.length T.length k κ) ∧
        AnswerOK k P T out κ ∧
        let d:=run R η c ticks
        d.pc=pc+(command frame).emit.size ∧ d.input=tail ∧ d.output=c.output++out ∧
        Matches q (view d) ∧
        (∀j<ticks,¬IsCompleted R (run R η c j)) ∧
        ∀j≤ticks,(run R η c j).coinPos=c.coinPos ∧ usedCells (run R η c j)≤usedCells c+j
end DynApproxIdx.Main.NativeBoundedFallbackQueryPhysicalSafe


