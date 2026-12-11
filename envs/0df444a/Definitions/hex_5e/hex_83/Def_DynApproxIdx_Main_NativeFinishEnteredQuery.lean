-- Prove2me | Definitions.hex_5e.hex_83.Def_DynApproxIdx_Main_NativeFinishEnteredQuery
-- name    : DynApproxIdx_Main_NativeFinishEnteredQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:18:54.865478+00:00
-- url     : https://prove2.me/theorems/5e83a6eb-3035-5358-ac83-6d04693826af
-- title:
--   Dispatch the parsed query from its original retained input buffer
-- statement:
--   The native RAM copies the original pattern only on late rejection and then runs the exact fallback. A successful parse enters the indexed handler with its query image intact.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_af.hex_9c.Def_DynApproxIdx_Main_NativeFinishPreparedQuery
import Definitions.hex_76.hex_cf.Def_DynApproxIdx_Main_NativeCopyLateQueryPattern

namespace DynApproxIdx.Main.NativeFinishEnteredQuery
open DynBrooks RangeTree.RAM
open NativeFinishParsedQuery (goodAt endAt Outcome controlTime)
open NativeSnapshotFallback (snapshotTime)

def load := NativeCopyLateQueryPattern.program
def routeAt (pc : ℕ) := pc+load.emit.size
def code (pc : ℕ) (fast : ℕ→Program) := load.emit.code pc++NativeFinishParsedQuery.code (routeAt pc) fast
def copyTime (pop m : ℕ) := (load.emit.size+2)*(2+(if 1 < pop then 3*m+7 else 0))

structure Input (R U H B top root row pop k : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (pat text : List ℕ) (κ : QKind) (s : NatState) : Prop where
  finish : NativeFinishPreparedQuery.Core R U H B top root row pop k x names pat text κ s
  copy : NativeRetainIngressPattern.Input R U H pat s
  rowAway : row+1 < NativeRetainIngressPattern.stored U H ∨
    NativeRetainIngressPattern.stored U H+pat.length ≤ row+1
  frameAway : row+1≠FixedScaleQueryArena.frame U H+31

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
      (∀j < cost,¬IsCompleted P (run P η c j)) ∧ ∀j ≤ cost,(run P η c j).coinPos=c.coinPos ∧
        usedCells (run P η c j)≤usedCells c+(copyTime pop pat.length+controlTime+(if 1 < pop then NativeRunStoredFallback.entryTime+
          snapshotTime x text.length+136 else 0) : ℕ)
end DynApproxIdx.Main.NativeFinishEnteredQuery


