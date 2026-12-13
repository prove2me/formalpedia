-- Prove2me | Definitions.hex_b2.hex_15.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchLongRun
-- name    : DynApproxIdx_Main_NativeBoundedFallbackDispatchLongRun
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T20:43:29.505908+00:00
-- url     : https://prove2.me/theorems/b2151328-f6a5-5f2d-8e84-ba61734cb4f1
-- title:
--   Run the oversized fallback query through the physical drain
-- statement:
--   The bounded fallback dispatcher first computes whether a query pattern can possibly occur. When it cannot, the assembled machine reaches the streaming drain, consumes the full pattern, returns the empty answer, and preserves the original high heap with fixed additional space.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Concrete bounded-space query routing for the fixed-scale dynamic index.

import Definitions.hex_6e.hex_cd.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchLongEntry
import Definitions.hex_1e.hex_91.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchLongPhysical

namespace DynApproxIdx.Main.NativeBoundedFallbackDispatchLongRun
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackQueryInput (Input cutoff)
open NativeBoundedFallbackDispatchCode (code longOffset longCommand)

def Spec : Prop :=
  ∀ (σ bits frame a b tmp root inv k n : ℕ) (P T tail : List ℕ) (κ : QKind)
    (s : NatState), Input (cap σ) frame a b tmp root inv k n κ P tail s →
    n=T.length → cutoff κ n k<P.length →
    NativeQueryPatternCutoff.Input (cap σ) n k κ s → s.mem 0=P.length →
    (8*((NativeQueryPatternCutoff.program).degree+1))*Nat.clog 2 (σ+3)≤bits →
    (8*((NativeStreamingLongFallbackPhysicalFlag.program).degree+1))*Nat.clog 2 (σ+3)≤bits →
    2*cutoff κ n k<2^bits → 2*P.length<2^bits →
    ∀ (R : Program) (η : ℕ→BitVec bits) (pc commit : ℕ) (c : Config bits),
      c.pc=pc → At R pc (code frame pc commit) → Matches s (view c) →
      ∃ (cutState : NatState) (ticks : ℕ),
        BEval (cap σ) NativeQueryPatternCutoff.program s 2 cutState ∧
        cutState.mem 7=cutoff κ n k ∧ (∀j,j≠7 → cutState.mem j=s.mem j) ∧
        ticks≤(NativeQueryPatternCutoff.program.emit.size+2)*2 ∧
        let c1:=run R η c ticks
        c1.pc=pc+NativeQueryPatternCutoff.program.emit.size ∧
        Matches cutState (view c1) ∧
        let d:=run R η c1 (NativeBranchBoundedUnsigned.ticks (cutoff κ n k) P.length)
        d.pc=pc+longOffset ∧ d.input=s.input ∧ d.output=s.output ∧
        (∀j,j≠8 → d.mem j=c1.mem j) ∧
        (∀j<NativeBranchBoundedUnsigned.ticks (cutoff κ n k) P.length, ¬IsCompleted R (run R η c1 j)) ∧
        (∀j≤NativeBranchBoundedUnsigned.ticks (cutoff κ n k) P.length,
          (run R η c1 j).coinPos=c1.coinPos ∧ usedCells (run R η c1 j)≤usedCells c1+1) ∧
        let s2 : NatState := ⟨fun j=>(d.mem j).toNat,d.input,d.output⟩
        Input (cap σ) frame a b tmp root inv k n κ P tail s2 ∧ Matches s2 (view d) ∧
        ∃ (ticks2 : ℕ), ticks2≤((longCommand).emit.size+2)*(3*P.length+3) ∧
          AnswerOK k P T [] κ ∧
          let e:=run R η d ticks2
          e.pc=pc+longOffset+(longCommand).emit.size ∧ e.input=tail ∧ e.output=c.output ∧
          (e.mem 58).toNat=1 ∧
          (∀j,128≤j → (e.mem j).toNat=(c.mem j).toNat) ∧
          (∀j<ticks2,¬IsCompleted R (run R η d j)) ∧
          ∀j≤ticks2,(run R η d j).coinPos=d.coinPos ∧ usedCells (run R η d j)≤usedCells d+128
end DynApproxIdx.Main.NativeBoundedFallbackDispatchLongRun


