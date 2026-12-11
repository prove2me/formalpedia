-- Prove2me | Definitions.hex_ca.hex_5d.Def_DynApproxIdx_Main_NativeFinishParsedQuery
-- name    : DynApproxIdx_Main_NativeFinishParsedQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:48:58.935077+00:00
-- url     : https://prove2.me/theorems/ca5df2b0-177a-54a5-b3c5-8249ce6576f1
-- title:
--   Select the ordinary query or exact replay from the terminal pattern row
-- statement:
--   The fixed-scale RAM finishes a transient parse and runs exact fallback on the retained pattern if the actual top row forces rejection.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_93.hex_ef.Def_DynApproxIdx_Main_NativeSealQueryParse
import Definitions.hex_14.hex_6b.Def_DynApproxIdx_Main_NativeRunStoredFallback
import Definitions.hex_6f.hex_87.Def_DynApproxIdx_Main_NativeFallbackGate

namespace DynApproxIdx.Main.NativeFinishParsedQuery
open DynBrooks RangeTree.RAM
open NativePermanentEditLayout (inverse)
open NativeEnterRejectedMode (pattern scratch)
open NativeFallbackEditFrame (base)
open NativeRejectedHardQuery (flagCell)
open NativeNumericFormation (wordsAt)
open NativeLetterIngress (rootAt highAt entries inverseAt)
open NumericParsePass (spells)

def sealCmd := NativeSealQueryParse.program
def routeAt (pc : ℕ) := pc+sealCmd.emit.size
def goodAt (pc : ℕ) := NativeFallbackGate.accepted flagCell (routeAt pc)
def lateAt (pc : ℕ) (fast : ℕ → Program) := goodAt pc+(fast (goodAt pc)).length
def endAt (pc : ℕ) (fast : ℕ → Program) := lateAt pc fast+NativeRunStoredFallback.program.emit.size
def code (pc : ℕ) (fast : ℕ → Program) : Program :=
  sealCmd.emit.code pc ++ NativeFallbackGate.code flagCell (routeAt pc) (lateAt pc fast) ++ fast (goodAt pc) ++
    NativeRunStoredFallback.program.emit.code (lateAt pc fast)
def controlTime := (sealCmd.emit.size+2)*26+NativeFallbackGate.allowance flagCell

structure Input (R U H B top root row pop k : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (pat text : List ℕ) (κ : QKind) (s : NatState) : Prop where
  sealReady : NativeSealQueryParse.Input R U H root row pop pat.length (2+κ.code) text.length k s
  bounds : top ≤ inverse U H ∧ names.length ≤ U ∧ pat.length < U ∧ text.length < U
  paths : NativeApproximatePath.paths (ShortWindow.canEdit κ) k < R
  tree : rootAt B R top s root x
  treeHigh : highAt s root x
  spelling : spells names ((entries x).map Prod.snd) (text.map ParseSymbol.letter)
  vocabulary : inverseAt (inverse U H) s.mem names
  rawWords : (∀j∈pat,j < R) ∧ (∀j∈text,j < R)
  retained : wordsAt s.mem (pattern U (inverse U H)) pat

def Outcome {w : ℕ} (pc k : ℕ) (fast : ℕ → Program) (pop : ℕ) (pat text : List ℕ) (κ : QKind)
    (c d : Config w) :=
  if 1 < pop then d.pc=endAt pc fast ∧ ∃ out, d.output=c.output++out ∧ AnswerOK k pat text out κ
  else d.pc=goodAt pc ∧ d.output=c.output ∧
    ∀i,Outside 64 i → i∉([7,8,38] : List ℕ) → d.mem i=c.mem i

def Spec : Prop :=
  ∀ (σ w U H B top root row pop k pc : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (pat text : List ℕ) (κ : QKind) (P : Program) (η : ℕ → BitVec w) (c : Config w) (fast : ℕ → Program),
    Input (cap σ) U H B top root row pop k x names pat text κ (TemporarySideJournal.observe c) →
    0 < w → 8*(sealCmd.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    8*((NativeFallbackGate.loadFlag flagCell).degree+1)*Nat.clog 2 (σ+3) ≤ w →
    8*(NativeRunStoredFallback.program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    c.pc=pc → At P pc (code pc fast) →
    ∃ (cost : ℕ),cost ≤ controlTime+(if 1 < pop then NativeRunStoredFallback.entryTime+
      NativeSnapshotFallback.snapshotTime x text.length+(NativeRawSearch.program.emit.size+2)*NativeRawSearch.work pat.length text.length k κ else 0) ∧
      let d:=run P η c cost
      Outcome pc k fast pop pat text κ c d ∧ d.input=c.input ∧
      (∀j < cost,¬IsCompleted P (run P η c j)) ∧ ∀j ≤ cost,(run P η c j).coinPos=c.coinPos ∧
        usedCells (run P η c j)≤usedCells c+(controlTime+(if 1 < pop then NativeRunStoredFallback.entryTime+
          NativeSnapshotFallback.snapshotTime x text.length+136 else 0) : ℕ)
end DynApproxIdx.Main.NativeFinishParsedQuery


