-- Prove2me | Definitions.hex_af.hex_9c.Def_DynApproxIdx_Main_NativeFinishPreparedQuery
-- name    : DynApproxIdx_Main_NativeFinishPreparedQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:13:51.114976+00:00
-- url     : https://prove2.me/theorems/af9c2bd1-5b9d-5001-89c1-296c24158842
-- title:
--   Seal the query parse with retained raw input required only on rejection
-- statement:
--   A successful parse enters the indexed handler directly. Only the exact fallback execution needs the retained raw pattern.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ca.hex_5d.Def_DynApproxIdx_Main_NativeFinishParsedQuery

namespace DynApproxIdx.Main.NativeFinishPreparedQuery
open DynBrooks RangeTree.RAM
open NativePermanentEditLayout (inverse)
open NativeEnterRejectedMode (pattern scratch)
open NativeFallbackEditFrame (base)
open NativeRejectedHardQuery (flagCell)
open NativeNumericFormation (wordsAt)
open NativeLetterIngress (rootAt highAt entries inverseAt)
open NumericParsePass (spells)
open NativeFinishParsedQuery (sealCmd routeAt goodAt lateAt endAt code controlTime Outcome)

structure Core (R U H B top root row pop k : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (pat text : List ℕ) (κ : QKind) (s : NatState) : Prop where
  sealReady : NativeSealQueryParse.Input R U H root row pop pat.length (2+κ.code) text.length k s
  bounds : top ≤ inverse U H ∧ names.length ≤ U ∧ pat.length < U ∧ text.length < U
  paths : NativeApproximatePath.paths (ShortWindow.canEdit κ) k < R
  tree : rootAt B R top s root x
  treeHigh : highAt s root x
  spelling : spells names ((entries x).map Prod.snd) (text.map ParseSymbol.letter)
  vocabulary : inverseAt (inverse U H) s.mem names
  rawWords : (∀j∈pat,j < R) ∧ (∀j∈text,j < R)

structure Input (R U H B top root row pop k : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (pat text : List ℕ) (κ : QKind) (s : NatState) : Prop
    extends Core R U H B top root row pop k x names pat text κ s where
  retained : 1 < pop → wordsAt s.mem (pattern U (inverse U H)) pat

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
end DynApproxIdx.Main.NativeFinishPreparedQuery


