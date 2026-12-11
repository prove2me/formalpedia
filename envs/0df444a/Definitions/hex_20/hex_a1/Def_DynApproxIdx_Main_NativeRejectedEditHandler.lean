-- Prove2me | Definitions.hex_20.hex_a1.Def_DynApproxIdx_Main_NativeRejectedEditHandler
-- name    : DynApproxIdx_Main_NativeRejectedEditHandler
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T08:18:40.050003+00:00
-- url     : https://prove2.me/theorems/20a180a9-d941-5af4-9c5f-f3d44f91a987
-- title:
--   The fallback edit from the decoded update handoff
-- statement:
--   From the decoded edit at the update slot in the fallback mode, the gate selects the native rejected edit, which applies the edit to the live raw text, commits the operation counter and returns to the reader, within the gate and edit budgets in time and space.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_95.hex_ae.Def_DynApproxIdx_Main_NativeRejectedFixedScaleEdit

namespace DynApproxIdx.Main.NativeRejectedEditHandler
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table)
open NativeLetterIngress (Edit allocated)
open SignatureArena (spliceWords encode)
open NativeRawBaseEditMeaning (replacement)
open NativeRawBaseEdit (ResultImage)
open NativeFallbackEditFrame (base)
open NativeNumericFormation (wordsAt)
open FixedScaleController (header directory observe)
open NativeRejectedHardQuery (flagCell commitCell gateTime)
open FixedScaleDispatch (Domain)

/-- The handoff of a decoded edit to the update slot in the fallback mode. -/
structure Input (σ w B top a b tmp wb mid row rb root i count : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit)
    (old : Table) (T : List ℕ) (c : Config w) : Prop where
  decoded : (c.mem 4).toNat=e.tag ∧ (c.mem 45).toNat=i ∧ e.rawInput (observe c) ∧ c.input=[]
  counter : (c.mem commitCell).toNat=count ∧ count+1<cap σ
  rejected : (c.mem flagCell).toNat=1
  width : NativeCommitRejectedEdit.Width σ w ∧ 0 < w ∧
    8*((NativeFallbackGate.loadFlag flagCell).degree+1)*Nat.clog 2 (σ+3)≤w
  memory : 160 < cap σ
  body : ∀u : NatState, u.input=[] → u.mem 4=e.tag → u.mem 45=i → e.rawInput u →
    (∀j,128 ≤ j → u.mem j=(c.mem j).toNat) →
    NativeRunRejectedEdit.Input (cap σ) B top a b tmp wb mid row rb root i t L e old T u

def budget (t : Table) (old : Table) (e : Edit) (i id : ℕ) :=
  gateTime+NativeCommitRejectedEdit.work t old e i id

/-- From the decoded handoff at the update slot, the gate selects the fallback edit, which
applies the edit to the live raw text, commits the operation and returns to the reader. -/
def Spec : Prop :=
  ∀ (σ w prob arena B top a b tmp wb mid row rb root i count : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit)
    (old : Table) (T : List ℕ) (goodEdit goodQuery : ℕ→Program) (η : ℕ→BitVec w) (c : Config w),
      let P:=NativeInstallUpdateHandlers.program prob arena goodEdit goodQuery
      let next:=FixedScaleDispatch.startPc prob arena
      c.pc=FixedScaleDispatch.endPc next → Input σ w B top a b tmp wb mid row rb root i count t L e old T c →
      ∃ (cost endAt id : ℕ) (L' : List ParseSymbol),cost≤budget t old e i id ∧
        endAt≤top+allocated t e+NativeRawBaseReplacement.used e+spliceWords old (replacement e id) i e.oldLength ∧
        endAt≤wb ∧ L <+: L' ∧ L'.length≤L.length+e.newLength ∧
        let d:=run P η c cost
        d.pc=next ∧ IsCompleted P d ∧ (∀j<cost,¬IsCompleted P (run P η c j)) ∧ d.input=[] ∧ d.output=c.output ∧
        (d.mem commitCell).toNat=count+1 ∧ (d.mem flagCell).toNat=1 ∧
        ResultImage (cap σ) B endAt wb rb i id t L' e old T (observe d) ∧
        wordsAt (observe d).mem base [a,b,tmp,(d.mem directory).toNat,rb,wb,mid,row] ∧
        (∀j,128 ≤ j → j≠commitCell → ¬NativeRunRejectedEdit.writes wb rb mid row top endAt id j → d.mem j=c.mem j) ∧
        ∀j≤cost,(run P η c j).coinPos=c.coinPos ∧ usedCells (run P η c j)≤usedCells c+(budget t old e i id : ℕ)
end DynApproxIdx.Main.NativeRejectedEditHandler


