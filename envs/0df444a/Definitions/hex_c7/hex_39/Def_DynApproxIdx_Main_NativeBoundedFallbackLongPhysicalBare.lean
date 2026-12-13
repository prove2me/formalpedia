-- Prove2me | Definitions.hex_c7.hex_39.Def_DynApproxIdx_Main_NativeBoundedFallbackLongPhysicalBare
-- name    : DynApproxIdx_Main_NativeBoundedFallbackLongPhysicalBare
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T18:23:15.96659+00:00
-- url     : https://prove2.me/theorems/c739064c-687b-5b54-bfd9-1fe9a9596ca9
-- title:
--   Physical oversized-query fallback with heap preservation
-- statement:
--   When a query pattern exceeds the cutoff for the bounded fallback buffer, the compiled physical machine drains the input, returns the semantically correct empty answer, preserves the high live heap, reaches the command boundary, and satisfies the inherited time, coin, and space bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; bounded streaming fallback query.

import Definitions.hex_45.hex_0e.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryLongKeepBare
import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink

namespace DynApproxIdx.Main.NativeBoundedFallbackLongPhysicalBare
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackQueryInput (Input cutoff)

def command (frame : ℕ) := NativeBoundedFallbackQueryRAM.program frame

/-- Physical emitted-machine form of the oversized fallback query: it drains the pattern,
answers empty, and preserves the high live heap without snapshot premises. -/
def Spec : Prop :=
  ∀ (σ bits frame a b tmp root inv k n : ℕ) (P T tail : List ℕ) (κ : QKind)
    (s : NatState), Input (cap σ) frame a b tmp root inv k n κ P tail s →
    n=T.length → cutoff κ n k<P.length →
    (8*((command frame).degree+1))*Nat.clog 2 (σ+3)≤bits →
    ∀ (R : Program) (η : ℕ→BitVec bits) (pc : ℕ) (c : Config bits),
      c.pc=pc → At R pc ((command frame).emit.code pc) → Matches s (view c) →
      ∃ (ticks : ℕ),
        ticks≤((command frame).emit.size+2)*(4*P.length+18+
          NativeBoundedFallbackQueryRAM.fallbackTime none P.length T.length k κ) ∧
        AnswerOK k P T [] κ ∧
        let d:=run R η c ticks
        d.pc=pc+(command frame).emit.size ∧ d.input=tail ∧ d.output=c.output ∧
        (∀j,128≤j → (d.mem j).toNat=(c.mem j).toNat) ∧
        (∀j<ticks,¬IsCompleted R (run R η c j)) ∧
        ∀j≤ticks,(run R η c j).coinPos=c.coinPos ∧
          usedCells (run R η c j)≤usedCells c+j
end DynApproxIdx.Main.NativeBoundedFallbackLongPhysicalBare


