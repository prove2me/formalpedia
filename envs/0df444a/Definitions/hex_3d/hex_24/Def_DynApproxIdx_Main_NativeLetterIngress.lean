-- Prove2me | Definitions.hex_3d.hex_24.Def_DynApproxIdx_Main_NativeLetterIngress
-- name    : DynApproxIdx_Main_NativeLetterIngress
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:46:08.196966+00:00
-- url     : https://prove2.me/theorems/3d240d49-4cee-5a3b-8d72-575269782a4b
-- title:
--   Physical base-edit ingress, ordinal access, and canonical-to-raw letter lookup
-- statement:
--   On a source tree of binary height h, the word RAM retrieves the canonical leaf handle in at most 4h+2 command steps. One more instruction reads the original numeric alphabet word from its persistent inverse table. The timing is independent of the alphabet word, all input and output streams are preserved, and all memory outside the four named registers is framed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, ordered fragment comparisons and the level-zero terminal sequence.

import Definitions.hex_07.hex_bb.Def_DynApproxIdx_Main_NativePatchRelay
import Definitions.hex_61.hex_55.Def_DynApproxIdx_Main_LocalParseSplice
import Definitions.hex_89.hex_dd.Def_DynApproxIdx_Main_NativeSpliceProvenance
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

namespace DynApproxIdx.Main.NativeLetterIngress
open MeasuredSequence OrderedNameTable NativeOrderedLookup SignatureArena NumericParsePass NativeNumericFormation NativePatchRelay RangeTree.RAM
open RangeTree.RAM.Expr (reg)

inductive Edit where | insertion (letter : ℕ) | deletion

def Edit.tag : Edit → ℕ | .insertion _ => 0 | .deletion => 1
def Edit.operation (i : ℕ) : Edit → DynApproxIdx.Main.Op | .insertion a => .ins i a | .deletion => .del i
def Edit.oldLength : Edit → ℕ | .insertion _ => 0 | .deletion => 1
def Edit.newLength : Edit → ℕ | .insertion _ => 1 | .deletion => 0
def Edit.dictionary (t : Table) : Edit → Table | .insertion a => (intern t (.letter a)).2 | .deletion => t
def Edit.radix (B : ℕ) : Edit → ℕ | .insertion a => max B (a+1) | .deletion => B
def Edit.rawInput (s : NatState) : Edit → Prop | .insertion a => s.mem 46=a | .deletion => True
def Cut (e : Edit) (i a : ℕ) : LocalParseSplice.Patch :=
  ⟨i,List.replicate e.oldLength (.letter a),List.replicate e.newLength (.letter a)⟩
def editLetter (e : Edit) (T : List ℕ) (i : ℕ) := match e with | .insertion x => x | .deletion => T[i]?.getD 0

def entries : Option Bin → List Entry | none => [] | some t => t.raw.entries
def rootAt (B R top : ℕ) (s : NatState) (p : ℕ) : Option Bin→Prop | none => p=0 | some b=>placed B R top s.mem p b
def highAt (s : NatState) (p : ℕ) : Option Bin→Prop
  | none => True | some t => ∀j∈SignatureProvenance.roots s.mem p t,160<j
def depth : Bin→ℕ | .tip _ _=>0 | .fork _ a b=>1+max (depth a) (depth b)
def treeDepth (x : Option Bin) := (x.map depth).getD 0

def rankBranch := Cmd.ifLt (reg 39) (cell 38 1) (.set 38 (cell 38 5))
  (.seq (.set 39 (reg 39-cell 38 1)) (.set 38 (cell 38 6)))
def rankPath := Cmd.whileLt 0 (cell 38 0) rankBranch
def ordinal := Cmd.seq rankPath (.set 56 (cell 38 1))

def inverseAt (rb : ℕ) (m : ℕ→ℕ) (L : List ParseSymbol) := ∀id a,L[id]?=some (.letter a) → m (rb+id)=a
def rawRead := Cmd.set 46 (.load (reg 48+reg 56))
def rawOrdinal := Cmd.seq ordinal rawRead

def NativeRawOrdinalSpec : Prop :=
  (∀ (R B top p i rb a : ℕ) (x : Bin) (s : NatState) (L : List ParseSymbol) (T : List ℕ),top<R →
    spells L (x.raw.entries.map Prod.snd) (T.map ParseSymbol.letter) → T.length<R → T[i]?=some a → a<R →
    s.mem 38=p → s.mem 39=i → s.mem 48=rb → 128≤rb → rb+L.length<R → inverseAt rb s.mem L →
    placed B R top s.mem p x →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 4*depth x+3 ∧ BEval R rawOrdinal s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ (x.raw.entries.map Prod.snd)[i]?=some (d.mem 56) ∧
      L[d.mem 56]?=some (.letter a) ∧ d.mem 46=a ∧ ∀j,j≠38 → j≠39 → j≠46 → j≠56 → d.mem j=s.mem j) ∧ rawOrdinal.room

def NativeOrdinalLeafSpec : Prop :=
  (∀ (R B top p i : ℕ) (x : Bin) (s : NatState),top<R → x.raw.entries.length<R → i<x.raw.entries.length →
    s.mem 38=p → s.mem 39=i → placed B R top s.mem p x →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 4*depth x+2 ∧ BEval R ordinal s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ (x.raw.entries.map Prod.snd)[i]?=some (d.mem 56) ∧ d.mem 56<R ∧
      ∀j,j≠38 → j≠39 → j≠56 → d.mem j=s.mem j) ∧ ordinal.room

/-- All base-letter triples have unit spelling width and are on the run input. -/
def tokenRow (id : ℕ) := [id,1,0]
def retainedRow (id : ℕ) := [3,id,0,1,1,id]
def prepare := Cmd.seq (.set 6 (.load 136)) (.seq (.set 50 (.load 137)) (.set 1 (.load 138)))
def widen := Cmd.ifLt (reg 46) (reg 1) .skip (.set 1 (reg 46+1))
def newLetter := Cmd.seq widen (.seq (.set 7 0) (.seq (.set 8 (reg 46)) (.seq (.set 9 0)
  (.seq nativeIntern (.seq (.set 60 0) (.set 61 1))))))
def oldLetter := Cmd.seq (.set 38 (.load 160)) (.seq (.set 39 (reg 45)) (.seq rawOrdinal
  (.seq (.set 54 (reg 50)) (.seq (.set 60 1) (.set 61 0)))))
def choose := Cmd.ifLt (reg 4) 1 newLetter oldLetter
def tokenFields : List Expr := [reg 56,1,0]
def retainedFields : List Expr := [3,reg 56,0,1,1,reg 56]
def finish := Cmd.seq (.store 136 (reg 6)) (.seq (.store 137 (reg 54)) (.seq (.store 138 (reg 1))
  (.seq (.store (reg 47+reg 56) 1) (.seq (.store (reg 48+reg 56) (reg 46)) (.seq (emitFields 58 0 tokenFields) (emitFields 59 0 retainedFields))))))
def program := Cmd.seq prepare (.seq choose finish)
def allocated (t : Table) : Edit→ℕ | .insertion _ => 1120*(nameLog t)^2 | .deletion=>0
def duration (t : Table) (x : Option Bin) : Edit→ℕ | .insertion _ => 1800*(nameLog t)^2+30 | .deletion=>4*treeDepth x+30

/-- The caller reserves a source arena below a width plane and two disjoint
scratch buffers. Only a single old or new letter is present on a base edit. -/
structure Layout (R B top wb mid row rb : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit) : Prop where
  headerLo : 160<top
  radixLo : 3≤B
  radixHi : (e.radix B)^3<R
  sourceEnd : top+allocated t e≤wb
  widthEnd : wb+L.length+1≤ mid
  midEnd : mid+3≤row
  rowEnd : row+6≤rb
  rawEnd : rb+L.length+1<R

structure Input (R B top wb mid row rb p i : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit)
    (base : Option Bin) (T : List ℕ) (s : NatState) : Prop where
  limits : Layout R B top wb mid row rb t L e
  dict : rootAt B R top s (s.mem 137) (t.map encode)
  dictHigh : highAt s (s.mem 137) (t.map encode)
  model : models t L
  baseRoot : rootAt B R top s p base
  baseSlot : s.mem 160=p
  baseSpells : spells L ((entries base).map Prod.snd) (T.map ParseSymbol.letter)
  valid : (e.operation i).Valid T
  below : T.length<R
  position : s.mem 45=i
  inputTag : s.mem 4=e.tag
  raw : e.rawInput s
  cursor : s.mem 136=top
  radix : s.mem 138=B
  width : s.mem 47=wb
  midPtr : s.mem 58=mid
  rowPtr : s.mem 59=row
  rawPtr : s.mem 48=rb
  rawBound : ∀a∈T,a<R
  inverse : inverseAt rb s.mem L
  widths : widthPlane wb s.mem L

structure Result (R B top wb mid row rb i : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit) (T : List ℕ)
    (s d : NatState) (words : ℕ) (L' : List ParseSymbol) : Prop where
  sourceEnd : d.mem 136=top+words
  radix : d.mem 138=e.radix B
  dictionary : rootAt (e.radix B) R (top+words) d (d.mem 137) ((e.dictionary t).map encode)
  dictHigh : highAt d (d.mem 137) ((e.dictionary t).map encode)
  extendsNames : L <+: L'
  model : models (e.dictionary t) L'
  named : L'[d.mem 56]?=some (.letter (editLetter e T i))
  bound : L'.length≤L.length+e.newLength
  rawPtr : d.mem 48=rb
  letter : d.mem 46=editLetter e T i
  inverse : inverseAt rb d.mem L'
  widths : widthPlane wb d.mem L'
  edit : LocalParseSplice.applies (Cut e i (editLetter e T i)) (T.map ParseSymbol.letter) (((e.operation i).apply T).map ParseSymbol.letter)
  rank : d.mem 45=i
  oldLength : d.mem 60=e.oldLength
  newLength : d.mem 61=e.newLength
  middle : d.mem 58=mid ∧ wordsAt d.mem mid (tokenRow (d.mem 56))
  descriptor : d.mem 59=row ∧ wordsAt d.mem row (retainedRow (d.mem 56))
  width : d.mem 47=wb
  heap : ∀j,128≤j → j≠136 → j≠137 → j≠138 → j≠wb+d.mem 56 → j≠rb+d.mem 56 →
    (j<top ∨ top+words≤j) → (j< mid ∨ mid+3≤j) → (j<row ∨ row+6≤j) → d.mem j=s.mem j

def NativeEditIngressSpec : Prop :=
  (∀ (R B top wb mid row rb p i : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit) (base : Option Bin) (T : List ℕ) (s : NatState),
    Input R B top wb mid row rb p i t L e base T s →
    ∃ (cost words : ℕ) (d : NatState) (L' : List ParseSymbol),cost≤duration t base e ∧ words≤allocated t e ∧
      BEval R program s cost d ∧ d.input=s.input ∧ d.output=s.output ∧ Result R B top wb mid row rb i t L e T s d words L') ∧ program.room

end DynApproxIdx.Main.NativeLetterIngress


