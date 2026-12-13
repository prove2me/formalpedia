-- Prove2me | Definitions.hex_c8.hex_38.Def_DynApproxIdx_Main_NativeOversizedFallbackSkip
-- name    : DynApproxIdx_Main_NativeOversizedFallbackSkip
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T16:40:42.384327+00:00
-- url     : https://prove2.me/theorems/c838f7b1-03f9-59a8-ab28-1040d7bf1507
-- title:
--   Skip fallback search for an oversized query pattern
-- statement:
--   When the query parser has consumed a pattern longer than the maximum length that can match the current text under its Hamming or edit mode, the fallback handler follows the oversized flag to an empty branch. This branch skips the snapshot search, emits no output, and its answer is the empty occurrence list.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query handling and length bounds for approximate occurrences.

import Definitions.hex_29.hex_3d.Def_DynApproxIdx_Main_NativeSnapshotFallback

namespace DynApproxIdx.Main.NativeOversizedFallbackSkip
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeRawSearch (Args)

def cutoff (κ : QKind) (n k : ℕ) := if ShortWindow.canEdit κ then n+k else n
def program := Cmd.ifLt 0 (reg 58) .skip NativeSnapshotFallback.program

structure Input (R k : ℕ) (P T : List ℕ) (κ : QKind) (s : NatState) : Prop where
  registers : 64<R
  args : Args s k P.length T.length (reportingKind κ)
  oversized : s.mem 58=1
  cutoff : cutoff κ T.length k<P.length

def Spec : Prop :=
  (∀ (R k : ℕ) (P T : List ℕ) (κ : QKind) (s : NatState), Input R k P T κ s →
    ∃d, BEval R program s 1 d ∧ AnswerOK k P T [] κ ∧ d=s) ∧ program.room
end DynApproxIdx.Main.NativeOversizedFallbackSkip


