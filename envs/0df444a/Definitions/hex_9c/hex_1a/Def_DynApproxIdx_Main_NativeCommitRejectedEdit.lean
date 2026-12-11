-- Prove2me | Definitions.hex_9c.hex_1a.Def_DynApproxIdx_Main_NativeCommitRejectedEdit
-- name    : DynApproxIdx_Main_NativeCommitRejectedEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:01:25.531717+00:00
-- url     : https://prove2.me/theorems/9c1ae8e2-e459-5fef-8a56-d71333d25a55
-- title:
--   Link and commit a rejected letter edit on the word RAM
-- statement:
--   The compiled rejected update executes the actual raw edit and branches through the shared commit, publishing the coherent raw state for the next operation with explicit time and peak occupancy.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e9.hex_4d.Def_DynApproxIdx_Main_NativeRunRejectedEdit

namespace DynApproxIdx.Main.NativeCommitRejectedEdit
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table)
open NativeLetterIngress (Edit allocated duration)
open SignatureArena (spliceWords spliceTicks encode)
open NativeRawBaseEditMeaning (replacement)
open NativeRawBaseEdit (ResultImage)
open NativeFallbackEditFrame (base)
open NativeNumericFormation (wordsAt)
open FixedScaleController (header directory)
open NativeRejectedHardQuery (flagCell commitCell commitTime)

def code (pc ret : ℕ) := NativeRunRejectedEdit.program.emit.code pc++[Instr.jmp ret]
def bodyEnd (pc : ℕ) := pc+NativeRunRejectedEdit.program.emit.size
def work (t : Table) (old : Table) (e : Edit) (i id : ℕ) :=
  (NativeRunRejectedEdit.program.emit.size+2)*(duration t (old.map encode) e+35+spliceTicks old (replacement e id) i e.oldLength)+1+commitTime
def Width (σ w : ℕ) :=
  8*(NativeRunRejectedEdit.program.degree+1)*Nat.clog 2 (σ+3)≤w ∧
  8*(FixedScaleDispatch.increment.degree+1)*Nat.clog 2 (σ+3)≤w

structure Code (P : Program) (pc ret next : ℕ) : Prop where
  edit : At P pc (NativeRunRejectedEdit.program.emit.code pc)
  jump : P[bodyEnd pc]?=some (.jmp ret)
  commit : At P ret (NativeCommitFixedScaleOperation.code ret next)
  next : P[next]?=some (.read 0)

def Spec : Prop :=
  ∀ (σ w B top a b tmp wb mid row rb root i count : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit)
    (old : Table) (T : List ℕ) (s : NatState),
    NativeRunRejectedEdit.Input (cap σ) B top a b tmp wb mid row rb root i t L e old T s →
    s.input=[] → s.mem commitCell=count → count+1<cap σ → Width σ w →
    ∀ (P : Program) (η : ℕ→BitVec w) (pc ret next : ℕ) (c : Config w),c.pc=pc → Code P pc ret next →
    Matches s (view c) →
    ∃ (cost endAt id : ℕ) (L' : List ParseSymbol),cost≤work t old e i id ∧
      endAt≤top+allocated t e+NativeRawBaseReplacement.used e+spliceWords old (replacement e id) i e.oldLength ∧
      endAt≤wb ∧ L <+: L' ∧ L'.length≤L.length+e.newLength ∧
      let d:=run P η c cost
      d.pc=next ∧ complete P η c=some d ∧ time P η c=(cost : ℕ∞) ∧ d.input=[] ∧ d.output=c.output ∧
      (d.mem commitCell).toNat=count+1 ∧ (d.mem flagCell).toNat=1 ∧
      ResultImage (cap σ) B endAt wb rb i id t L' e old T (FixedScaleController.observe d) ∧
      wordsAt (FixedScaleController.observe d).mem base [a,b,tmp,(d.mem directory).toNat,rb,wb,mid,row] ∧
      (∀j,128 ≤ j → j≠commitCell → ¬NativeRunRejectedEdit.writes wb rb mid row top endAt id j → d.mem j=c.mem j) ∧
      ∀j≤cost,(run P η c j).coinPos=c.coinPos ∧ usedCells (run P η c j)≤usedCells c+(work t old e i id : ℕ)
end DynApproxIdx.Main.NativeCommitRejectedEdit


