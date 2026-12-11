-- Prove2me | Definitions.hex_95.hex_ae.Def_DynApproxIdx_Main_NativeRejectedFixedScaleEdit
-- name    : DynApproxIdx_Main_NativeRejectedFixedScaleEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:03:28.305081+00:00
-- url     : https://prove2.me/theorems/95ae0a45-311b-5bf0-ac1d-8bbe193060d3
-- title:
--   Complete rejected insertions and deletions through the ordinary fixed-scale entry
-- statement:
--   The ordinary decoder passes the actual ordinal and letter to the flag-selected raw edit. The complete operation preserves the live image and coherent fallback frame and returns to the blocked operation read.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f2.hex_72.Def_DynApproxIdx_Main_NativeInstallUpdateHandlers

namespace DynApproxIdx.Main.NativeRejectedFixedScaleEdit
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table)
open NativeLetterIngress (Edit allocated)
open SignatureArena (spliceWords encode)
open NativeRawBaseEditMeaning (replacement)
open NativeRawBaseEdit (ResultImage)
open NativeFallbackEditFrame (base)
open NativeNumericFormation (wordsAt)
open FixedScaleController (header directory observe)
open FixedScaleDispatch (Domain Header overhead)
open NativeRejectedHardQuery (flagCell commitCell gateTime)

structure Input (σ w B top a b tmp wb mid row rb root i k count : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit)
    (old : Table) (T : List ℕ) (c : Config w) : Prop where
  domain : Domain σ w k T.length count (e.operation i)
  current : Header c k T.length count
  supplied : c.input=(e.operation i).words
  rejected : (c.mem flagCell).toNat=1
  width : NativeCommitRejectedEdit.Width σ w ∧ 0 < w ∧
    8*((NativeFallbackGate.loadFlag flagCell).degree+1)*Nat.clog 2 (σ+3)≤w
  memory : 160 < cap σ
  body : ∀u : NatState, u.input=[] → u.mem 4=e.tag → u.mem 45=i → e.rawInput u →
    (∀j,128 ≤ j → u.mem j=(c.mem j).toNat) →
    NativeRunRejectedEdit.Input (cap σ) B top a b tmp wb mid row rb root i t L e old T u

def budget (t : Table) (old : Table) (e : Edit) (i id : ℕ) :=
  overhead+gateTime+NativeCommitRejectedEdit.work t old e i id

def Spec : Prop :=
  ∀ (σ w prob arena B top a b tmp wb mid row rb root i k count : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit)
    (old : Table) (T : List ℕ) (goodEdit goodQuery : ℕ→Program) (η : ℕ→BitVec w) (c : Config w),
      let P:=NativeInstallUpdateHandlers.program prob arena goodEdit goodQuery
      let entry:=FixedScaleDispatch.startPc prob arena
      c.pc=entry → Input σ w B top a b tmp wb mid row rb root i k count t L e old T c →
      ∃ (cost endAt id : ℕ) (L' : List ParseSymbol),cost≤budget t old e i id ∧
        endAt≤top+allocated t e+NativeRawBaseReplacement.used e+spliceWords old (replacement e id) i e.oldLength ∧
        endAt≤wb ∧ L <+: L' ∧ L'.length≤L.length+e.newLength ∧
        let d:=run P η c cost
        d.pc=entry ∧ complete P η c=some d ∧ time P η c=(cost : ℕ∞) ∧ d.input=[] ∧ d.output=c.output ∧
        Header d k ((e.operation i).apply T).length (count+1) ∧ (d.mem flagCell).toNat=1 ∧
        ResultImage (cap σ) B endAt wb rb i id t L' e old T (observe d) ∧
        wordsAt (observe d).mem base [a,b,tmp,(d.mem directory).toNat,rb,wb,mid,row] ∧
        (∀j,128 ≤ j → j≠commitCell → ¬NativeRunRejectedEdit.writes wb rb mid row top endAt id j → d.mem j=c.mem j) ∧
        ∀j≤cost,(run P η c j).coinPos=c.coinPos ∧ usedCells (run P η c j)≤usedCells c+(budget t old e i id : ℕ)
end DynApproxIdx.Main.NativeRejectedFixedScaleEdit


