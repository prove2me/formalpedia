-- Prove2me | Definitions.hex_0a.hex_8a.Def_DynApproxIdx_Main_NativeMeasuredQueryReplay
-- name    : DynApproxIdx_Main_NativeMeasuredQueryReplay
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:54:20.702683+00:00
-- url     : https://prove2.me/theorems/0a8a0415-78c7-56d5-be27-d7af1ae4b873
-- title:
--   Retention of the fallback ledger through buffered query replay
-- statement:
--   When the query parse rejects after reading its input, replay from the saved pattern preserves the operation counter, the fallback fields and the protected persistent records. The replay program gives the query answer within the stated time and memory bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_5e.hex_83.Def_DynApproxIdx_Main_NativeFinishEnteredQuery

namespace DynApproxIdx.Main.NativeMeasuredQueryReplay
open DynBrooks RangeTree.RAM
open NativeFinishParsedQuery (Outcome controlTime)
open NativeFinishEnteredQuery (Input load routeAt code copyTime)
open NativeSnapshotFallback (snapshotTime)
open NativePermanentEditLayout (inverse)
open NativeEnterRejectedMode (config pattern)
open NativeRejectedHardQuery (flagCell)
open NativeFallbackEditFrame (base)
open NativeNumericFormation (wordsAt)
open TemporarySideJournal (observe)

/-- On late rejection the sticky flag and fallback frame become live. Every
other cell up through the vocabulary stays unchanged, including the operation
count and the measured text. -/
structure Replay (U H root : ℕ) (s d : NatState) : Prop where
  sticky : d.mem flagCell=1
  frame : wordsAt d.mem base (config U (inverse U H) root)
  permanent : ∀j,128 ≤ j → j < pattern U (inverse U H) → j≠flagCell →
    (j<base ∨ base+8≤j) → d.mem j=s.mem j

def Spec : Prop :=
  ∀ (σ w U H B top root row pop k pc : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (pat text : List ℕ) (κ : QKind) (P : Program) (η : ℕ→BitVec w) (c : Config w) (fast : ℕ→Program),
    Input (cap σ) U H B top root row pop k x names pat text κ (TemporarySideJournal.observe c) →
    0 < w → 8*(load.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    8*(NativeFinishParsedQuery.sealCmd.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    8*((NativeFallbackGate.loadFlag NativeRejectedHardQuery.flagCell).degree+1)*Nat.clog 2 (σ+3) ≤ w →
    8*(NativeRunStoredFallback.program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    c.pc=pc → At P pc (code pc fast) →
    ∃ (cost : ℕ),cost ≤ copyTime pop pat.length+controlTime+(if 1 < pop then NativeRunStoredFallback.entryTime+
      snapshotTime x text.length+(NativeRawSearch.program.emit.size+2)*NativeRawSearch.work pat.length text.length k κ else 0) ∧
      let d:=run P η c cost
      Outcome (routeAt pc) k fast pop pat text κ c d ∧ d.input=c.input ∧
      (1 < pop → Replay U H root (observe c) (observe d)) ∧
      (∀j < cost,¬IsCompleted P (run P η c j)) ∧ ∀j ≤ cost,(run P η c j).coinPos=c.coinPos ∧
        usedCells (run P η c j)≤usedCells c+(copyTime pop pat.length+controlTime+(if 1 < pop then NativeRunStoredFallback.entryTime+
          snapshotTime x text.length+136 else 0) : ℕ)
end DynApproxIdx.Main.NativeMeasuredQueryReplay


