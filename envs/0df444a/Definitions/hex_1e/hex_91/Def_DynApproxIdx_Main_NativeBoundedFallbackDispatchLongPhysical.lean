-- Prove2me | Definitions.hex_1e.hex_91.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchLongPhysical
-- name    : DynApproxIdx_Main_NativeBoundedFallbackDispatchLongPhysical
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T19:59:54.434249+00:00
-- url     : https://prove2.me/theorems/1e91f9a1-d63b-5344-b8df-7b6e4714b821
-- title:
--   Run the oversized fallback route inside the assembled dispatcher
-- statement:
--   When execution enters the oversized-query target of the bounded fallback dispatcher, the streaming drain runs in the assembled machine. If the pattern exceeds the Hamming or edit-distance length cutoff, its answer is empty. The physical run consumes the pattern, sets the oversized flag, preserves the high heap, and uses only fixed extra space.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query input and bounded-space handling for the fixed-scale index.

import Definitions.hex_61.hex_44.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchCode
import Definitions.hex_43.hex_fd.Def_DynApproxIdx_Main_NativeStreamingLongFallbackPhysicalFlag

namespace DynApproxIdx.Main.NativeBoundedFallbackDispatchLongPhysical
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackQueryInput (Input cutoff)
open NativeBoundedFallbackDispatchCode
open NativeStreamingLongFallbackPhysicalFlag (program)

def Spec : Prop :=
  ∀ (σ bits frame a b tmp root inv k n : ℕ) (P T tail : List ℕ) (κ : QKind)
    (s : NatState), Input (cap σ) frame a b tmp root inv k n κ P tail s →
    n=T.length → cutoff κ n k<P.length →
    (8*((program).degree+1))*Nat.clog 2 (σ+3)≤bits →
    ∀ (R : Program) (η : ℕ→BitVec bits) (pc commit : ℕ) (c : Config bits),
      c.pc=pc+NativeBoundedFallbackDispatchCode.longOffset →
      At R pc (NativeBoundedFallbackDispatchCode.code frame pc commit) →
      Matches s (view c) →
      ∃ (ticks : ℕ), ticks≤((program).emit.size+2)*(3*P.length+3) ∧
        AnswerOK k P T [] κ ∧
        let d:=run R η c ticks
        d.pc=pc+NativeBoundedFallbackDispatchCode.longOffset+(program).emit.size ∧
        d.input=tail ∧ d.output=c.output ∧ (d.mem 58).toNat=1 ∧
        (∀j,128≤j → (d.mem j).toNat=(c.mem j).toNat) ∧
        (∀j<ticks,¬IsCompleted R (run R η c j)) ∧
        ∀j≤ticks,(run R η c j).coinPos=c.coinPos ∧ usedCells (run R η c j)≤usedCells c+128
end DynApproxIdx.Main.NativeBoundedFallbackDispatchLongPhysical


