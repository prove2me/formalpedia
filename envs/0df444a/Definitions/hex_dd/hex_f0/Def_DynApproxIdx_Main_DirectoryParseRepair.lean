-- Prove2me | Definitions.hex_dd.hex_f0.Def_DynApproxIdx_Main_DirectoryParseRepair
-- name    : DynApproxIdx_Main_DirectoryParseRepair
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T22:04:54.977367+00:00
-- url     : https://prove2.me/theorems/ddf04a2b-99d8-51ce-85c0-7996f8dceac0
-- title:
--   A physical parse-row update in the shared fixed-scale directory
-- statement:
--   The current pass ordinal, patch bounds, emitted records, arena cursor and per-level side and summary planes determine the concrete arguments. The program builds and installs the new row, reads its physical population and then publishes the new directory root, allocation cursor and next pass ordinal.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_ff.hex_38.Def_DynApproxIdx_Main_NativeCompiledParseEdit
namespace DynApproxIdx.Main.DirectoryParseRepair
open FixedScaleController NativeMeasuredSplice NativeNumericFormation NativeCompiledParseEdit NativeReplacementTree
open OrderedNameTable MeasuredSequence SignatureArena RangeTree.RAM NativeCompanionReplay
open RangeTree.RAM.Expr (reg)

def passCell := 142
def cutCell := 145
def removeCell := 146
def arrayCell := 147
def lengthCell := 148
def loadWord (i : ℕ) := Expr.load (.lit i)
def slotExpr := loadWord (header+4)+5*loadWord passCell
def zeroPlane (U H : ℕ) := (71+H)*U

def args : List (ℕ×Expr) := [(63,slotExpr),(44,.load (reg 63)),(45,loadWord cutCell),(46,.load (reg 63+3)),(47,loadWord removeCell),
  (48,.load (reg 63+4)),(49,loadWord (header+5)),(57,loadWord arrayCell+6*loadWord lengthCell),
  (58,loadWord arrayCell),(59,67*loadWord (header+7)),(6,loadWord (header+8))]
def prepare := Cmd.seq (setAll args) (.ifLt (reg 46) 1 (.set 46 ((71+reg 49)*loadWord (header+7))) .skip)
def countRoot := Cmd.ifLt 0 (reg 54) (.set 55 (.load (reg 54+12))) (.set 55 0)
def publish := Cmd.seq (.set 63 slotExpr) (.seq countRoot (.seq (.store (reg 63) (reg 54))
  (.seq (.store (reg 63+1) (reg 55)) (.seq (.store (.lit (header+8)) (reg 6))
  (.store (.lit passCell) (loadWord passCell+1))))))
def program (mode : Pass) := Cmd.seq prepare (.seq (NativeCompiledParseEdit.program mode) publish)

def sideBase (U H : ℕ) (r : PassRow) := if r.side=0 then zeroPlane U H else r.side

def minSource (D H : ℕ) := D+5*H+32

def before (j H D top U cut remove q count : ℕ) (row : PassRow) (m : ℕ→ℕ) := m passCell=j ∧ m (header+5)=H ∧ m (header+4)=D ∧ m (header+8)=top ∧
  m (header+7)=U ∧ m cutCell=cut ∧ m removeCell=remove ∧ m arrayCell=q ∧ m lengthCell=count ∧ rowAt m D j row

def after (j H D top : ℕ) (row : PassRow) (m : ℕ→ℕ) := m passCell=j+1 ∧ m (header+5)=H ∧ m (header+4)=D ∧ m (header+8)=top ∧ rowAt m D j row

def highReady (cut : ℕ) (done : Finset ℕ) := ∀p∈done,cut ≤ p

structure Input (mode : Pass) (a : Arena) (j H D top U q : ℕ) (row : PassRow) (x : Table) (i n : ℕ)
    (width : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) (old : Finset ℕ) (s : NatState) : Prop where
  control : before j H D top U i n q rs.length row s.mem
  ordinal : j < H
  directory : 160 ≤ D
  floor : minSource D H ≤ top
  heapSize : a.limit=U
  modeCompanion : row.companion=a.C
  heightBudget : H=a.heightBound
  jobs : a.jobs=67*U
  arena : Enough a
  capacity : top+allocated x i n width side rs ≤ a.limit
  bufferBeyond : a.limit ≤ q
  sideBeyond : a.limit ≤ sideBase U H row
  bufFit : q+6*rs.length<a.R
  bitFit : sideBase U H row<a.R
  rowsFit : rs.length+2<a.R
  count : optCount x+rs.length<a.R
  cut : i<a.R
  remove : n<a.R
  text : rawMass (flatten x)+rawMass (rs.map (NativeReplacementTree.entry width side))<a.R
  height : 2*Nat.log 2 (optCount x+rs.length+1) ≤ a.heightBound
  sourceKind : ∀e∈flatten x,labelAllowed e.1
  sound : Sound orderOps x
  tree : optionPlaced a.B a.R top s (rowAddress D j) x
  ready : Healthy mode a top s.mem old
  root : rootReady s.mem old (rowAddress D j) x
  oldHigh : highReady (minSource D H) old
  entries : ∀r∈rs,readyAt a.R a.B (sideBase U H row) width side r
  bits : bitPlane (sideBase U H row) side s.mem rs
  inputWords : NativeNumericFormation.wordsAt s.mem q (buffer width rs)

/-- The selected row is published with the population in the resulting source
root. All preceding and following rows keep their original representation. -/
def Output (mode : Pass) (a : Arena) (j H D top words : ℕ) (row : PassRow) (x : Table)
    (old done : Finset ℕ) (s d : NatState) :=
  old ⊆ done ∧ highReady (minSource D H) done ∧ d.input=s.input ∧ d.output=s.output ∧
  after j H D (top+words) {row with source:=d.mem 54,population:=(flatten x).length} d.mem ∧ NativeMeasuredSplice.Result mode a top words x done d ∧
  (∀l < H,l≠j → ∀r,rowAt s.mem D l r → rowAt d.mem D l r) ∧
  ∀t,128 ≤ t → t≠passCell → t≠header+8 → t≠rowAddress D j → t≠rowAddress D j+1 → ¬NativeCompiledParseEdit.changed a top (top+words) t → d.mem t=s.mem t

end DynApproxIdx.Main.DirectoryParseRepair


