-- Prove2me | Definitions.hex_95.hex_b7.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortEntrySafe
-- name    : DynApproxIdx_Main_NativeBoundedFallbackDispatchShortEntrySafe
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:50:21.105705+00:00
-- url     : https://prove2.me/theorems/95b74986-d806-5cdf-a838-9bb47caf2ef5
-- title:
--   Enter the short fallback route with a framed snapshot callback
-- statement:
--   For a pattern within the cutoff, executing the cutoff computation and branch reaches the bounded short-query route. The reader input and its high-memory framed snapshot callback transfer to that route entry.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9 and Appendix B.

import Definitions.hex_61.hex_44.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchCode
import Definitions.hex_f5.hex_ef.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafe
import Definitions.hex_63.hex_06.Def_DynApproxIdx_Main_NativeQueryPatternCutoff

namespace DynApproxIdx.Main.NativeBoundedFallbackDispatchShortEntrySafe
open DynBrooks RangeTree.RAM SignatureArena
open NativeBoundedFallbackDispatchCode
open NativeBoundedFallbackQueryInput (Input cutoff)

def Spec : Prop :=
  ∀ (σ bits frame B top root inv a b tmp k : ℕ) (x : Option Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : NatState),
    NativeBoundedFallbackQueryRAMSafe.Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s →
    T.length=T.length → P.length≤cutoff κ T.length k →
    NativeQueryPatternCutoff.Input (cap σ) T.length k κ s → s.mem 0=P.length →
    (8*((NativeQueryPatternCutoff.program).degree+1))*Nat.clog 2 (σ+3)≤bits →
    2*cutoff κ T.length k<2^bits → 2*P.length<2^bits →
    ∀ (R : Program) (η : ℕ→BitVec bits) (pc commit : ℕ) (c : Config bits),
      c.pc=pc → At R pc (code frame pc commit) → Matches s (view c) →
      ∃ (cutState : NatState) (ticks : ℕ),
        BEval (cap σ) NativeQueryPatternCutoff.program s 2 cutState ∧
        cutState.mem 7=cutoff κ T.length k ∧ (∀j,j≠7 → cutState.mem j=s.mem j) ∧
        ticks≤(NativeQueryPatternCutoff.program.emit.size+2)*2 ∧
        let c1:=run R η c ticks
        c1.pc=pc+NativeQueryPatternCutoff.program.emit.size ∧ Matches cutState (view c1) ∧
        let d:=run R η c1 (NativeBranchBoundedUnsigned.ticks (cutoff κ T.length k) P.length)
        d.pc=shortPc frame pc ∧ d.input=s.input ∧ d.output=s.output ∧
        (∀j,j≠8 → d.mem j=c1.mem j) ∧
        (∀j<NativeBranchBoundedUnsigned.ticks (cutoff κ T.length k) P.length,¬IsCompleted R (run R η c1 j)) ∧
        (∀j≤NativeBranchBoundedUnsigned.ticks (cutoff κ T.length k) P.length,
          (run R η c1 j).coinPos=c1.coinPos ∧ usedCells (run R η c1 j)≤usedCells c1+1) ∧
        let s2 : NatState := ⟨fun j=>(d.mem j).toNat,d.input,d.output⟩
        NativeBoundedFallbackQueryRAMSafe.Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s2 ∧
        Matches s2 (view d)
end DynApproxIdx.Main.NativeBoundedFallbackDispatchShortEntrySafe


