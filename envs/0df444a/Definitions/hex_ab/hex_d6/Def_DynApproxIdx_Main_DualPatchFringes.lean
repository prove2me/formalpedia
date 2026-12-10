-- Prove2me | Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes
-- name    : DynApproxIdx_Main_DualPatchFringes
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T09:30:42.39438+00:00
-- url     : https://prove2.me/theorems/abd6749a-01cd-54dd-b740-8590a7f1effb
-- title:
--   Old and new compact patch buffers on the measured directory
-- statement:
--   Consider the pass row of a signature parse, a cut, and two disjoint buffers containing the removed and inserted identifier sequences. A single word-RAM routine reads both unchanged contexts of that row, selects the optional boundary identifiers and their run multiplicities, and extends both buffers with the exact three-word records required for the next parse pass. The work is at most 96(h+1)+82 bounded commands, where h is the stored tree height, independently of the middle lengths and of the external run multiplicities. Memory outside the specified bands, span headers and context scratch is preserved. The linked binary runs within a fixed constant factor, consuming no coin words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5 and 7, local reparsing of a substitution, insertion or removal.

import Definitions.hex_dd.hex_f0.Def_DynApproxIdx_Main_DirectoryParseRepair
import Definitions.hex_75.hex_64.Def_DynApproxIdx_Main_PreparedParseContexts
import Definitions.hex_29.hex_c7.Def_DynApproxIdx_Main_NativeEditFringes
namespace DynApproxIdx.Main.DualPatchFringes
open FixedScaleController DirectoryParseRepair NativeEditFringes NativeNumericFormation NativeRunBoundaries
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable MeasuredParseEndpoints
open RangeTree.RAM.Expr (reg)

def oldMiddle := 149
def newMiddle := 150
def oldSpan := 151
def newSpan := 153
def scratch (U : ℕ) := 69*U
def scratchExpr := 69*loadWord (header+7)
def widths (U : ℕ) := 68*U

def contextArgs := setAll [(63,slotExpr),(36,.load (reg 63+4)),(37,scratchExpr+16),(38,.load (reg 63)),(39,loadWord cutCell),
  (46,scratchExpr+48),(47,loadWord removeCell)]
def tables := Cmd.seq (setAll [(40,slotExpr),(51,68*loadWord (header+7)),(52,.load (reg 40+3))])
  (.ifLt (reg 52) 1 (.set 52 ((71+loadWord (header+5))*loadWord (header+7))) .skip)
def oneSide (mid len dst : ℕ) := Cmd.seq (.set 58 (loadWord mid)) (.seq (.set 57 (reg 58+3*loadWord len))
  (.seq surround (.seq (.store (.lit dst) (reg 58)) (.store (.lit (dst+1)) (reg 57)))))
def program (mode : Pass) := Cmd.seq contextArgs (.seq (NativeEditFringes.program mode) (.seq tables
  (.seq (oneSide oldMiddle removeCell oldSpan) (oneSide newMiddle lengthCell newSpan))))

def Band (R idx : ℕ) (xs : List ℕ) := 131 ≤ idx ∧ idx+3*xs.length+3<R
def active (idx m addr : ℕ) := idx-3 ≤ addr ∧ addr < idx+3*m+3
def edgeCells (R wb sb ix m : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (s : NatState) (a b : Edge) :=
  ∀id∈one a++one b,id+1<R ∧ w id<R ∧ wb+id<R ∧ sb+id<R ∧ ¬active ix m (wb+id) ∧ ¬active ix m (sb+id) ∧
    s.mem (wb+id)=w id ∧ s.mem (sb+id)=(if side id then 1 else 0)

def span (m : ℕ→ℕ) (field idx : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (a b : Edge) (xs : List ℕ) :=
  m field=idx-3*a.toList.length ∧ m (field+1)=idx+3*xs.length+3*b.toList.length ∧
  wordsAt m (idx-3*a.toList.length) (source w side (narrow a b xs))

def windowData (U : ℕ) (row : PassRow) (D j H i m c bo bn : ℕ) (v : ℕ→ℕ) := v (header+4)=D ∧ v (header+5)=H ∧ v (header+7)=U ∧ v passCell=j ∧
  v cutCell=i ∧ v removeCell=m ∧ v lengthCell=c ∧ v oldMiddle=bo ∧ v newMiddle=bn ∧ rowAt v D j row

def kept (U bo bn mo mn i : ℕ) := 128 ≤ i ∧ (i < oldSpan ∨ newSpan+2 ≤ i) ∧ (i < scratch U+26 ∨ scratch U+35 ≤ i) ∧
  (i < scratch U+58 ∨ scratch U+67 ≤ i) ∧ ¬active bo mo i ∧ ¬active bn mn i

def form (t : Table) := t.map SignatureArena.encode

/-- The selected directory row is in the physical ready set. The two middle
buffers and per-ID planes are disjoint from the context scratch and remain
valid while either side of the edit is prepared. -/
structure Input (op : FragmentPass) (a : Arena) (D j H top U : ℕ) (row : PassRow) (x : Table) (done : Finset ℕ)
    (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (i bo bn : ℕ) (before after : List ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (s : NatState) : Prop where
  control : windowData U row D j H i before.length after.length bo bn s.mem
  arena : Enough a
  ordinal : j < H
  directory : 160 ≤ D
  sourceFloor : minSource D H ≤ top
  sourceCapacity : top ≤ a.limit
  heapLimit : a.limit=U
  height : H=a.heightBound
  plane : row.companion=a.C
  levelFit : i<a.R
  oldFit : before.length<a.R
  newFit : after.length<a.R
  extent : scratch U+67<a.R
  planeGap : MeasuredSpliceCompanion.base a.C a.limit+32 ≤ scratch U+16
  upperBits : sideBase U H row<a.R
  bottomBits : scratch U+67 ≤ sideBase U H row
  dictionary : SignatureArena.optionPlaced a.B a.R top s (rowAddress D j) x
  tree : Healthy (NativeParseInfo.kind op) a top s.mem done
  ready : rootReady s.mem done (rowAddress D j) x
  measured : lookupReady (NativeParseInfo.kind op) a s.mem (rowAddress D j) x
  faithful : ∀t∈x,PreparedParseContexts.faithful op dec name (SignatureArena.encode t)
  oldWindow : Band a.R bo before
  newWindow : Band a.R bn after
  oldBeyond : scratch U+67 ≤ bo-3
  newBeyond : scratch U+67 ≤ bn-3
  disjoint : ∀z,active bo before.length z → ¬active bn after.length z
  oldWords : wordsAt s.mem bo (source w side before)
  newWords : wordsAt s.mem bn (source w side after)
  controls : let xs:=NativeEditFringes.sequence dec (form x);let l:=NativeEditFringes.left op name (xs.take i);let r:=NativeEditFringes.right op name (xs.drop (i+before.length))
    edgeCells a.R (widths U) (sideBase U H row) bo before.length w side s l r ∧ edgeCells a.R (widths U) (sideBase U H row) bn after.length w side s l r ∧
    ∀id∈one l++one r,widths U+id < scratch U

def Output (op : FragmentPass) (U i bo bn : ℕ) (x : Table) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ)
    (before after : List ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (s d : NatState) : Prop :=
  let xs:=NativeEditFringes.sequence dec (form x)
  let pre:=xs.take i
  let suf:=xs.drop (i+before.length)
  let l:=NativeEditFringes.left op name pre
  let r:=NativeEditFringes.right op name suf
  d.input=s.input ∧ d.output=s.output ∧ Record op name pre suf d ∧ span d.mem oldSpan bo w side l r before ∧
    span d.mem newSpan bn w side l r after ∧ ∀z,kept U bo bn before.length after.length z → d.mem z=s.mem z

end DynApproxIdx.Main.DualPatchFringes


