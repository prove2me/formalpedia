-- Prove2me | Definitions.hex_14.hex_6b.Def_DynApproxIdx_Main_NativeRunStoredFallback
-- name    : DynApproxIdx_Main_NativeRunStoredFallback
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:03:26.71174+00:00
-- url     : https://prove2.me/theorems/146b1e19-f584-5b36-bcb3-5918e0172c66
-- title:
--   Run exact query fallback after the pattern has already been consumed
-- statement:
--   The word-RAM invokes the exact snapshot and search on the retained raw pattern. It preserves any remaining input and the surrounding heap and returns the precise output for all query kinds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_1d.hex_0e.Def_DynApproxIdx_Main_NativeStoredFallbackArguments
import Definitions.hex_ce.hex_97.Def_DynApproxIdx_Main_NativeReadyRejectedQuery

namespace DynApproxIdx.Main.NativeRunStoredFallback
open DynBrooks RangeTree.RAM
open NativeEnterRejectedMode (pattern snapshot scratch)
open NativeFallbackEditFrame (base)
open NativeSnapshotFallback (snapshotTime)
open NativeNumericFormation (wordsAt)

def control := NativeStoredFallbackArguments.program base
def program := Cmd.seq control NativeSnapshotFallback.program
def entryTime := (control.emit.size+2)*11

structure Input (R U B top inv root k : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (P T : List ℕ) (κ : QKind) (s : NatState) : Prop where
  live : NativeReadyRejectedQuery.Input R U B top inv root k x names P T s.input κ {s with input:=P++s.input}
  raw : wordsAt s.mem (pattern U inv) P

def Spec : Prop :=
  ∀ (σ w U B top inv root k : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (P T : List ℕ) (κ : QKind) (s : NatState),Input (cap σ) U B top inv root k x names P T κ s →
    8*(program.degree+1)*Nat.clog 2 (σ+3)≤w →
    ∀ (R : Program) (η : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At R pc (program.emit.code pc) → Matches s (view c) →
    ∃ (cost : ℕ) (out : List ℕ),cost ≤ entryTime+snapshotTime x T.length+
        (NativeRawSearch.program.emit.size+2)*NativeRawSearch.work P.length T.length k κ ∧
      AnswerOK k P T out κ ∧ let d:=run R η c cost
      d.pc=pc+program.emit.size ∧ d.input=c.input ∧ d.output=c.output++out ∧
      (∀j,128 ≤ j → (j < snapshot U inv ∨ snapshot U inv+T.length ≤ j) →
        j∉NativeRawSearchSpace.workspace (scratch U inv) → d.mem j=c.mem j) ∧
      (∀j < cost,¬IsCompleted R (run R η c j)) ∧ ∀j ≤ cost,(run R η c j).coinPos=c.coinPos ∧
        usedCells (run R η c j)≤usedCells c+(entryTime+snapshotTime x T.length+136 : ℕ)
end DynApproxIdx.Main.NativeRunStoredFallback


