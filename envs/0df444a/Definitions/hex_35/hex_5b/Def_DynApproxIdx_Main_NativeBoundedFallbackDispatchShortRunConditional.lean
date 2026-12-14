-- Prove2me | Definitions.hex_35.hex_5b.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortRunConditional
-- name    : DynApproxIdx_Main_NativeBoundedFallbackDispatchShortRunConditional
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T00:20:58.918274+00:00
-- url     : https://prove2.me/theorems/355bd8e1-0e52-5af7-80d5-530c1fb3e0c9
-- title:
--   Short route execution from conditional query input
-- statement:
--   The short branch of the bounded fallback dispatcher can consume the route-conditional input: its shortness fact supplies the snapshot callback needed by the already verified short-route execution.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, bounded fallback query dispatcher.

import Definitions.hex_95.hex_b7.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortEntrySafe
import Definitions.hex_5a.hex_5c.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMConditional
import Definitions.hex_5a.hex_2f.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortPhysicalSafe

namespace DynApproxIdx.Main.NativeBoundedFallbackDispatchShortRunConditional
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackDispatchCode (code shortOffset shortCommand)
open NativeBoundedFallbackQueryInput (cutoff)

def Spec : Prop :=
  ∀ (σ bits frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState),
    NativeBoundedFallbackQueryRAMConditional.Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s →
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
end DynApproxIdx.Main.NativeBoundedFallbackDispatchShortRunConditional


