-- Prove2me | Definitions.hex_ea.hex_33.Def_DynApproxIdx_Main_NativeFirstRawEditCommit
-- name    : DynApproxIdx_Main_NativeFirstRawEditCommit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:52:45.625953+00:00
-- url     : https://prove2.me/theorems/ea338ee3-fb16-5cc4-bfe4-f9f08a964c87
-- title:
--   Committing the first insertion in fallback mode
-- statement:
--   The physical raw insertion followed by the fixed-scale commit completes the operation, increments the counter and establishes the fallback ledger for the one-letter text. The execution costs at most the fallback peak bound under the stated entry, code placement and capacity hypotheses.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_32.hex_c7.Def_DynApproxIdx_Main_NativeFirstRawEditLink
import Definitions.hex_3f.hex_62.Def_DynApproxIdx_Main_NativeFirstRawLedger
import Definitions.hex_20.hex_fd.Def_DynApproxIdx_Main_NativeCommitFixedScaleOperation

namespace DynApproxIdx.Main.NativeFirstRawEditCommit
open DynBrooks RangeTree.RAM
open NativeFallbackWindowCapacity (perEdit peak Room)
open NativeFallbackLedger (FallbackAt)
open FixedScaleDispatch (Header increment)
open FixedScaleController (header)
open NativeCellCountFrame (cellsIn)
open NativeFirstRawEditLink (command)
open NativeCommitFixedScaleOperation (allowance)

def commitPc (pc : ℕ) := pc+command.emit.size

def code (pc next : ℕ) :=
  NativeFirstRawEditLink.code pc ++ NativeCommitFixedScaleOperation.code (commitPc pc) next

structure Code (P : Program) (pc next : ℕ) : Prop where
  run : At P pc (NativeFirstRawEditLink.code pc)
  commit : At P (commitPc pc) (NativeCommitFixedScaleOperation.code (commitPc pc) next)
  nextRead : P[next]? = some (.read 0)

/-- Complete the first insertion and transfer the physically verified raw image to
operation one. The caller supplies the initialized or saved header and headroom. -/
def Spec : Prop :=
  ∀ (s sc M N X k a w : ℕ) (P : Program) (η : ℕ → BitVec w) (pc next : ℕ) (c : Config w),
    Room s sc M N → 1 ≤ N → a ≤ sc → s < cap sc → NativeFirstRawEditLink.Input s a c →
    (c.mem header).toNat = k → (c.mem (header+2)).toNat = 0 →
    (∀ A, cellsIn c.mem A + 32 ≤ (X : ℕ∞)) →
    NativeFirstRawEditLink.Width sc w → 8*(increment.degree+1)*Nat.clog 2 (sc+3) ≤ w →
    c.pc = pc → Code P pc next →
    ∃ (cost : ℕ),
      let d := DynBrooks.run P η c cost
      cost ≤ peak s M ∧
      d.pc = next ∧ IsCompleted P d ∧ (∀ j < cost, ¬IsCompleted P (DynBrooks.run P η c j)) ∧
      d.input = [] ∧ d.output = c.output ∧
      Header d k [a].length 1 ∧ (d.mem (header+1)).toNat = s ∧
      FallbackAt sc M X (perEdit s M) N (peak s M) 1 [a] d.mem ∧
      ∀ j ≤ cost, (DynBrooks.run P η c j).coinPos = c.coinPos ∧
        usedCells (DynBrooks.run P η c j) ≤ usedCells c+(peak s M : ℕ)

end DynApproxIdx.Main.NativeFirstRawEditCommit


