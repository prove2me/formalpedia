-- Prove2me | Definitions.hex_e9.hex_4d.Def_DynApproxIdx_Main_NativeRunRejectedEdit
-- name    : DynApproxIdx_Main_NativeRunRejectedEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:59:53.383638+00:00
-- url     : https://prove2.me/theorems/e94dbe77-7885-56ce-ac87-7bed835ff670
-- title:
--   Edit the live raw text and refresh the exact query frame after rejection
-- statement:
--   A rejected-run letter edit updates the physical raw sequence, dictionary and name planes while preserving the rejection flag and installing the new live root for subsequent exact queries.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_8e.hex_b1.Def_DynApproxIdx_Main_NativeRawBaseEditFrame
import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery

namespace DynApproxIdx.Main.NativeRunRejectedEdit
open RangeTree.RAM
open OrderedNameTable (Table)
open NativeLetterIngress (Edit allocated duration)
open SignatureArena (spliceWords spliceTicks encode)

def spliceScale (n added : ℕ) := Nat.log 2 (n+added+1)+1

open NativeRawBaseEditMeaning (replacement)
open NativeRawBaseEdit (ResultImage)
open NativeFallbackEditFrame (base rootCell bind refresh)
open NativeNumericFormation (wordsAt)
open FixedScaleController (header directory)
open NativeRejectedHardQuery (flagCell)
open NativeRawBasePublish (changed)

def program := Cmd.seq bind (.seq NativeRawBaseEdit.program refresh)

def writes (wb rb mid row top endAt id j : ℕ) : Prop :=
  j∈changed ∨ j=header+9 ∨ j=header+10 ∨ j=wb+id ∨ j=rb+id ∨
    (top ≤ j ∧ j < endAt) ∨ (mid ≤ j ∧ j < mid+3) ∨ (row ≤ j ∧ j < row+6) ∨ j=rootCell

structure Input (R B top a b tmp wb mid row rb root i : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit)
    (old : Table) (T : List ℕ) (s : NatState) : Prop where
  shape : 160 < top ∧ top ≤ wb ∧ wb ≤ mid ∧ mid ≤ row ∧ row ≤ rb ∧ rb < R
  capacity : top+allocated t e+NativeRawBaseReplacement.used e+1100*(spliceScale T.length e.newLength)^2 ≤ wb
  rejected : s.mem flagCell=1
  config : wordsAt s.mem base [a,b,tmp,root,rb,wb,mid,row]
  setup : ∀u, u.mem 48=rb → u.mem 47=wb → u.mem 58=mid → u.mem 59=row →
    (∀j,j∉63::NativeFallbackEditFrame.editRegisters → u.mem j=s.mem j) →
    NativeRawBaseEdit.Setup R B top wb mid row rb root i t L e old T u

def Spec : Prop :=
  (∀ (R B top a b tmp wb mid row rb root i : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit)
    (old : Table) (T : List ℕ) (s : NatState),
    Input R B top a b tmp wb mid row rb root i t L e old T s →
    ∃ (cost endAt id : ℕ) (d : NatState) (L' : List ParseSymbol),
      cost ≤ duration t (old.map encode) e+35+spliceTicks old (replacement e id) i e.oldLength ∧
      endAt ≤ top+allocated t e+NativeRawBaseReplacement.used e+spliceWords old (replacement e id) i e.oldLength ∧
      endAt ≤ wb ∧ d.mem flagCell=1 ∧ BEval R program s cost d ∧ ResultImage R B endAt wb rb i id t L' e old T d ∧
      wordsAt d.mem base [a,b,tmp,d.mem directory,rb,wb,mid,row] ∧
      L <+: L' ∧ L'.length ≤ L.length+e.newLength ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → ¬writes wb rb mid row top endAt id j → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeRunRejectedEdit


