-- Prove2me | Definitions.hex_44.hex_d6.Def_DynApproxIdx_Main_NativeStreamingLongFallbackPhysical
-- name    : DynApproxIdx_Main_NativeStreamingLongFallbackPhysical
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T18:59:32.312347+00:00
-- url     : https://prove2.me/theorems/44d6bc90-52cb-5517-9169-097c322ce5c1
-- title:
--   Fixed-space physical oversized-query drain
-- statement:
--   The oversized-query branch drains the input pattern without copying it into heap memory, returns the empty answer justified by the length cutoff, preserves the high heap at every physical step, and uses at most 128 additional cells.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; fixed-space streaming oversized-query branch.

import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput
import Definitions.hex_e1.hex_4f.Def_DynApproxIdx_Main_NativeEmptyAnswerSkip
import Definitions.hex_fd.hex_41.Def_DynApproxIdx_Main_NativeDrainPatternInput
import Definitions.hex_9b.hex_5a.Def_DynApproxIdx_Main_CommandStoreFrame

namespace DynApproxIdx.Main.NativeStreamingLongFallbackPhysical
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackQueryInput (Input)
open NativeDrainPatternInput (scratch)
open NativeEmptyAnswerSkip (cutoff)
open CommandStoreFrame (Safe)

def program := Cmd.seq (.set 58 1) NativeDrainPatternInput.program

def Spec : Prop :=
  ∀ (σ w frame a b tmp root inv k n : ℕ) (P T tail : List ℕ) (κ : QKind)
    (s : NatState), Input (cap σ) frame a b tmp root inv k n κ P tail s →
    n=T.length → NativeBoundedFallbackQueryInput.cutoff κ n k<P.length →
    (8*((program).degree+1))*Nat.clog 2 (σ+3)≤w →
    ∀ (R : Program) (η : ℕ→BitVec w) (pc : ℕ) (c : Config w),
      c.pc=pc → At R pc ((program).emit.code pc) → Matches s (view c) →
      ∃ (ticks : ℕ), ticks≤((program).emit.size+2)*(3*P.length+3) ∧
        AnswerOK k P T [] κ ∧
        let d:=run R η c ticks
        d.pc=pc+(program).emit.size ∧ d.input=tail ∧ d.output=c.output ∧
        (∀j,128≤j → (d.mem j).toNat=(c.mem j).toNat) ∧
        (∀j<ticks,¬IsCompleted R (run R η c j)) ∧
        ∀j≤ticks,(run R η c j).coinPos=c.coinPos ∧
          usedCells (run R η c j)≤usedCells c+128
end DynApproxIdx.Main.NativeStreamingLongFallbackPhysical


