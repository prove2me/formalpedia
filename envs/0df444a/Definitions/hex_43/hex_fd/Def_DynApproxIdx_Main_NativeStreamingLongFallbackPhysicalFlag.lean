-- Prove2me | Definitions.hex_43.hex_fd.Def_DynApproxIdx_Main_NativeStreamingLongFallbackPhysicalFlag
-- name    : DynApproxIdx_Main_NativeStreamingLongFallbackPhysicalFlag
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T19:17:10.206861+00:00
-- url     : https://prove2.me/theorems/43fdd3b0-164d-5e0e-ba16-8e5098a7bfad
-- title:
--   Fixed-space oversized-query branch with flag result
-- statement:
--   The fixed-space physical drain branch consumes an oversized query pattern, preserves high memory, uses at most 128 additional cells, and leaves the oversized flag set for the empty-answer suffix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; streaming oversized-query branch.

import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput
import Definitions.hex_e1.hex_4f.Def_DynApproxIdx_Main_NativeEmptyAnswerSkip
import Definitions.hex_fd.hex_41.Def_DynApproxIdx_Main_NativeDrainPatternInput
import Definitions.hex_9b.hex_5a.Def_DynApproxIdx_Main_CommandStoreFrame

namespace DynApproxIdx.Main.NativeStreamingLongFallbackPhysicalFlag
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
        (d.mem 58).toNat=1 ∧
        (∀j,128≤j → (d.mem j).toNat=(c.mem j).toNat) ∧
        (∀j<ticks,¬IsCompleted R (run R η c j)) ∧
        ∀j≤ticks,(run R η c j).coinPos=c.coinPos ∧
          usedCells (run R η c j)≤usedCells c+128
end DynApproxIdx.Main.NativeStreamingLongFallbackPhysicalFlag


