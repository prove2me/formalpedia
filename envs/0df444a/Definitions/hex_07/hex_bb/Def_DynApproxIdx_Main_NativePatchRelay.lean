-- Prove2me | Definitions.hex_07.hex_bb.Def_DynApproxIdx_Main_NativePatchRelay
-- name    : DynApproxIdx_Main_NativePatchRelay
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:33:19.72294+00:00
-- url     : https://prove2.me/theorems/07bbe308-00c0-56f0-badb-3db65159764c
-- title:
--   Physical transfer of compact parse-patch records and persistent canonical spelling widths
-- statement:
--   The word RAM turns the emitted record of each changed parent into the canonical token ID, raw spelling width and next-round side bit consumed by the following parse level. It uses exactly 10m+3 command steps on m records. The persistent width table covers every ID in the enlarged vocabulary. Repeated parent tokens receive the same width, old names keep their correct values, and every new vocabulary ID occurs in one of the emitted records. All other heap locations outside the specified output and width cells are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, propagation of locally changed canonical parent tokens across recompression levels.

import Definitions.hex_c7.hex_98.Def_DynApproxIdx_Main_NativeReplacementTree
import Definitions.hex_c6.hex_c9.Def_DynApproxIdx_Main_NativeInternedParsePass

namespace DynApproxIdx.Main.NativePatchRelay
open MeasuredSequence OrderedNameTable NativeOrderedLookup SignatureArena NumericParsePass NativeNumericFormation NativeNumericBatch NativeReplacementTree NativeInternedParsePass RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def sep (a n b k : ℕ) := a+n ≤ b ∨ b+k ≤ a
structure Layout (R src dst wb sb n N : ℕ) : Prop where
  sourceLo : 128 ≤ src
  targetLo : 128 ≤ dst
  widthLo : 128 ≤ wb
  bitsLo : 128 ≤ sb
  sourceHi : src+6*n<R
  targetHi : dst+3*n<R
  widthHi : wb+N<R
  bitsHi : sb+N<R
  inputOutput : sep src (6*n) dst (3*n)
  inputWidth : sep src (6*n) wb N
  outputWidth : sep dst (3*n) wb N
  outputBits : sep dst (3*n) sb N
  widthBits : sep wb N sb N

def ids (rs : List Row) := rs.map Prod.snd
def span (w : ℕ→ℕ) (r : Row) := (descriptor w r.1)[4]!
def spelling (L : List ParseSymbol) (id : ℕ) := (L[id]?).elim 0 (fun x=>x.spell.length)
def bit (side : ℕ→Bool) (id : ℕ) : ℕ := if side id then 1 else 0
def widthPlane (wb : ℕ) (m : ℕ→ℕ) (L : List ParseSymbol) := ∀i x,L[i]?=some x → m (wb+i)=x.spell.length

def slot (r : ℕ) := reg r+reg 55
def tripleAt (r : ℕ) := emitFields r 0 [reg 55,reg 15,reg 16]
def relay := Cmd.seq (.set 55 (cell 59 5)) (.seq (.set 15 (cell 59 4)) (.seq (.set 16 (.load (slot 46)))
  (.seq (.store (slot 47) (reg 15)) (.seq (tripleAt 57) (.seq (.set 59 (reg 59+6)) (.set 57 (reg 57+3)))))))
def loop := Cmd.whileLt (reg 59) (reg 60) relay
def program := Cmd.seq (.set 59 (reg 61)) (.seq (.set 57 (reg 58)) loop)
def regs : Finset ℕ := {15,16,55,57,59}

def Kept (wb dst : ℕ) (rs : List Row) (s d : NatState) := ∀j,j∉regs → (j<dst ∨ dst+3*rs.length ≤ j) →
  (∀id∈ids rs,j≠wb+id) → d.mem j=s.mem j

def NativePatchRelaySpec : Prop :=
  (∀ (R src dst wb sb N : ℕ) (w width : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) (s : NatState),
    Layout R src dst wb sb rs.length N → (∀r∈rs,r.2<N ∧ span w r=width r.2 ∧ width r.2<R) →
    bitPlane sb side s.mem rs → wordsAt s.mem src (buffer w rs) → s.mem 46=sb → s.mem 47=wb → s.mem 58=dst → s.mem 60=src+6*rs.length → s.mem 61=src →
    ∃ d : NatState,BEval R program s (10*rs.length+3) d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 57=dst+3*rs.length ∧ d.mem 58=dst ∧
      d.mem 59=src+6*rs.length ∧ wordsAt d.mem dst (source width side (ids rs)) ∧ (∀id∈ids rs,d.mem (wb+id)=width id) ∧ Kept wb dst rs s d) ∧ program.room

/-- The updated width table covers every name in the vocabulary returned by the
interning pass. Repeated IDs agree even if they were emitted by several rows. -/
def NativeVocabularyRelaySpec : Prop :=
  ∀ (R src dst wb sb : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (t : Table) (rows : List Item) (L L' symbols : List ParseSymbol) (s : NatState),
    let out:=pack t rows
    models t L → L <+: L' → models out.2 L' → spells L' out.1 symbols → spans w rows symbols →
    Layout R src dst wb sb rows.length L'.length → (∀x∈symbols,x.spell.length<R) →
    widthPlane wb s.mem L → (∀i∈out.1,s.mem (sb+i)=bit side i) → wordsAt s.mem src (named w t rows) →
    s.mem 46=sb → s.mem 47=wb → s.mem 58=dst → s.mem 60=src+6*rows.length → s.mem 61=src →
    ∃ d : NatState,BEval R program s (10*rows.length+3) d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 57=dst+3*rows.length ∧ d.mem 58=dst ∧
      d.mem 59=src+6*rows.length ∧ wordsAt d.mem dst (source (spelling L') side out.1) ∧ widthPlane wb d.mem L' ∧ Kept wb dst (namedRows t rows) s d

end DynApproxIdx.Main.NativePatchRelay


