-- Prove2me | Definitions.hex_71.hex_52.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortRunSafe
-- name    : DynApproxIdx_Main_NativeBoundedFallbackDispatchShortRunSafe
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:56:15.269276+00:00
-- url     : https://prove2.me/theorems/715272a6-3a65-519d-8d6d-63510ed39301
-- title:
--   Execute the short route with a framed snapshot callback
-- statement:
--   For a pattern within the cutoff, the bounded dispatcher executes its prefix and then the short query route. The reader frame transports the snapshot callback to the route entry, where the physically assembled query runs with its exact answer and resource bounds.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9 and Appendix B.

import Definitions.hex_95.hex_b7.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortEntrySafe
import Definitions.hex_5a.hex_2f.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortPhysicalSafe

namespace DynApproxIdx.Main.NativeBoundedFallbackDispatchShortRunSafe
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackDispatchCode (code shortOffset shortCommand)
open NativeBoundedFallbackQueryInput (cutoff)

def Spec : Prop :=
  ∀ (σ bits frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState),
    NativeBoundedFallbackQueryRAMSafe.Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s →
    P.length≤cutoff κ T.length k →
    NativeQueryPatternCutoff.Input (cap σ) T.length k κ s → s.mem 0=P.length →
    (8*((NativeQueryPatternCutoff.program).degree+1))*Nat.clog 2 (σ+3)≤bits →
    2*cutoff κ T.length k<2^bits → 2*P.length<2^bits →
    (8*((NativeBoundedFallbackQueryPhysicalSafe.command frame).degree+1))*Nat.clog 2 (σ+3)≤bits →
    ∀ (R : Program) (η : ℕ→BitVec bits) (pc commit : ℕ) (c : Config bits),
      c.pc=pc → At R pc (code frame pc commit) → Matches s (view c) →
      ∃ (cutState : NatState) (ticks : ℕ),
        BEval (cap σ) NativeQueryPatternCutoff.program s 2 cutState ∧
        cutState.mem 7=cutoff κ T.length k ∧ (∀j,j≠7 → cutState.mem j=s.mem j) ∧
        ticks≤(NativeQueryPatternCutoff.program.emit.size+2)*2 ∧
        let c1:=run R η c ticks
        c1.pc=pc+NativeQueryPatternCutoff.program.emit.size ∧ Matches cutState (view c1) ∧
        let d:=run R η c1 (NativeBranchBoundedUnsigned.ticks (cutoff κ T.length k) P.length)
        d.pc=pc+shortOffset ∧ d.input=s.input ∧ d.output=s.output ∧
        (∀j,j≠8 → d.mem j=c1.mem j) ∧
        (∀j<NativeBranchBoundedUnsigned.ticks (cutoff κ T.length k) P.length,¬IsCompleted R (run R η c1 j)) ∧
        (∀j≤NativeBranchBoundedUnsigned.ticks (cutoff κ T.length k) P.length,
          (run R η c1 j).coinPos=c1.coinPos ∧ usedCells (run R η c1 j)≤usedCells c1+1) ∧
        let s2 : NatState := ⟨fun j=>(d.mem j).toNat,d.input,d.output⟩
        NativeBoundedFallbackQueryRAMSafe.Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s2 ∧
        Matches s2 (view d) ∧
        ∃ (ticks2 : ℕ) (out : List ℕ) (q : NatState),
          ticks2≤((shortCommand frame).emit.size+2)*(4*P.length+18+
            NativeBoundedFallbackQueryRAMSafe.fallbackTime x P.length T.length k κ) ∧
          AnswerOK k P T out κ ∧
          let e:=run R η d ticks2
          e.pc=pc+shortOffset+(shortCommand frame).emit.size ∧ e.input=tail ∧
          e.output=c.output++out ∧ Matches q (view e) ∧
          (∀j<ticks2,¬IsCompleted R (run R η d j)) ∧
          ∀j≤ticks2,(run R η d j).coinPos=d.coinPos ∧ usedCells (run R η d j)≤usedCells d+j
end DynApproxIdx.Main.NativeBoundedFallbackDispatchShortRunSafe


