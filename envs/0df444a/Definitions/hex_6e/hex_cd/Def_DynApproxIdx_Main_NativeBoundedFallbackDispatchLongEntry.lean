-- Prove2me | Definitions.hex_6e.hex_cd.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchLongEntry
-- name    : DynApproxIdx_Main_NativeBoundedFallbackDispatchLongEntry
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T20:34:38.307144+00:00
-- url     : https://prove2.me/theorems/6ecddff8-9b1e-5c77-8b34-2a9133524dfe
-- title:
--   Execute the bounded fallback dispatcher prefix
-- statement:
--   From the residual fallback query entry, the cutoff computation and unsigned route test execute in the assembled dispatcher. For an oversized pattern, execution reaches the streaming-drain route while preserving the original bounded fallback query input invariant, before the drain consumes the pattern.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Concrete bounded-space query routing for the fixed-scale dynamic index.

import Definitions.hex_61.hex_44.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchCode
import Definitions.hex_63.hex_06.Def_DynApproxIdx_Main_NativeQueryPatternCutoff

namespace DynApproxIdx.Main.NativeBoundedFallbackDispatchLongEntry
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackDispatchCode
open NativeBoundedFallbackQueryInput (Input cutoff)

def Spec : Prop :=
  ∀ (σ bits frame a b tmp root inv k n : ℕ) (P T tail : List ℕ) (κ : QKind)
    (s : NatState), Input (cap σ) frame a b tmp root inv k n κ P tail s →
    n=T.length → cutoff κ n k<P.length →
    NativeQueryPatternCutoff.Input (cap σ) n k κ s → s.mem 0=P.length →
    (8*((NativeQueryPatternCutoff.program).degree+1))*Nat.clog 2 (σ+3)≤bits →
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
        d.pc=longPc pc ∧ d.input=s.input ∧ d.output=s.output ∧
        (∀j,j≠8 → d.mem j=c1.mem j) ∧
        (∀j<NativeBranchBoundedUnsigned.ticks (cutoff κ n k) P.length,
          ¬IsCompleted R (run R η c1 j)) ∧
        (∀j≤NativeBranchBoundedUnsigned.ticks (cutoff κ n k) P.length,
          (run R η c1 j).coinPos=c1.coinPos ∧ usedCells (run R η c1 j)≤usedCells c1+1) ∧
        let s2 : NatState := ⟨fun j=>(d.mem j).toNat,d.input,d.output⟩
        Input (cap σ) frame a b tmp root inv k n κ P tail s2 ∧ Matches s2 (view d)
end DynApproxIdx.Main.NativeBoundedFallbackDispatchLongEntry


