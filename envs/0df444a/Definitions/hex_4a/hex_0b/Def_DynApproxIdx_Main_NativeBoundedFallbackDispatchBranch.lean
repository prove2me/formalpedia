-- Prove2me | Definitions.hex_4a.hex_0b.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchBranch
-- name    : DynApproxIdx_Main_NativeBoundedFallbackDispatchBranch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T19:56:23.498808+00:00
-- url     : https://prove2.me/theorems/4a0b1fbe-b899-51c5-a53d-e7a42c42c83f
-- title:
--   The fallback dispatcher selects the route matching the query length
-- statement:
--   After the pattern cutoff has been computed, the dispatcher compares that cutoff with the pattern length. The emitted branch enters the streaming drain exactly when the pattern is too long to have a permitted occurrence; otherwise it enters the bounded fallback route. The comparison is made in an unsigned word by placing both operands in its lower half.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query input and bounded-space handling for the fixed-scale index.

import Definitions.hex_61.hex_44.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchCode

namespace DynApproxIdx.Main.NativeBoundedFallbackDispatchBranch
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackDispatchCode

def Spec : Prop :=
  ∀ (frame pc commit w : ℕ) (R : Program) (η : ℕ→BitVec w)
    (c : Config w) (x y : ℕ),
    c.pc=pc+NativeQueryPatternCutoff.program.emit.size →
    At R pc (code frame pc commit) →
    (c.mem 7).toNat=x → (c.mem 0).toNat=y →
    2*x<2^w → 2*y<2^w →
    let d:=run R η c (NativeBranchBoundedUnsigned.ticks x y)
    d.pc=NativeBranchBoundedUnsigned.target x y (longPc pc) (shortPc frame pc) ∧
    (∀i,i≠8 → d.mem i=c.mem i) ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i<NativeBranchBoundedUnsigned.ticks x y,¬IsCompleted R (run R η c i)) ∧
    ∀i≤NativeBranchBoundedUnsigned.ticks x y,
      (run R η c i).coinPos=c.coinPos ∧ usedCells (run R η c i)≤usedCells c+1
end DynApproxIdx.Main.NativeBoundedFallbackDispatchBranch


