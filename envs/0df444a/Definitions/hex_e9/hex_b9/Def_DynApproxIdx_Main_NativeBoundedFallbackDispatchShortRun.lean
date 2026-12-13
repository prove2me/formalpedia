-- Prove2me | Definitions.hex_e9.hex_b9.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortRun
-- name    : DynApproxIdx_Main_NativeBoundedFallbackDispatchShortRun
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T21:02:33.38264+00:00
-- url     : https://prove2.me/theorems/e9b9a63a-65ae-55db-853f-c8c359b54e17
-- title:
--   Execute the bounded fallback short query route
-- statement:
--   When a query pattern fits the text dependent cutoff, the bounded fallback dispatcher executes its prefix, reaches the short route with the snapshot-search inputs intact, and runs the snapshot fallback query to completion. The result is correct, the query is consumed, and the physical trace obeys its stated query-work bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Concrete bounded-space query routing for the fixed-scale dynamic index.

import Definitions.hex_08.hex_d1.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortEntry
import Definitions.hex_66.hex_76.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortPhysical

namespace DynApproxIdx.Main.NativeBoundedFallbackDispatchShortRun
open DynBrooks RangeTree.RAM SignatureArena
open NativeBoundedFallbackDispatchCode (code shortOffset shortCommand)
open NativeBoundedFallbackDispatchShortPhysical (Spec)
open NativeBoundedFallbackQueryInput (cutoff)

def Spec : Prop :=
  ∀ (σ bits frame B top root inv a b tmp k : ℕ) (x : Option Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState),
    NativeBoundedFallbackQueryRAM.Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s →
    P.length≤cutoff κ T.length k →
    NativeQueryPatternCutoff.Input (cap σ) T.length k κ s → s.mem 0=P.length →
    (8*((NativeQueryPatternCutoff.program).degree+1))*Nat.clog 2 (σ+3)≤bits →
    2*cutoff κ T.length k<2^bits → 2*P.length<2^bits →
    (8*((NativeBoundedFallbackQueryPhysical.command frame).degree+1))*Nat.clog 2 (σ+3)≤bits →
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
        NativeBoundedFallbackQueryRAM.Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s2 ∧
        Matches s2 (view d) ∧
        ∃ (ticks2 : ℕ) (out : List ℕ) (q : NatState),
          ticks2≤((shortCommand frame).emit.size+2)*(4*P.length+18+
            NativeBoundedFallbackQueryRAM.fallbackTime x P.length T.length k κ) ∧
          AnswerOK k P T out κ ∧
          let e:=run R η d ticks2
          e.pc=pc+shortOffset+(shortCommand frame).emit.size ∧ e.input=tail ∧
          e.output=c.output++out ∧ Matches q (view e) ∧
          (∀j<ticks2,¬IsCompleted R (run R η d j)) ∧
          ∀j≤ticks2,(run R η d j).coinPos=d.coinPos ∧ usedCells (run R η d j)≤usedCells d+j
end DynApproxIdx.Main.NativeBoundedFallbackDispatchShortRun


