-- Prove2me | Definitions.hex_34.hex_ab.Def_DynApproxIdx_Main_NativeErrataBucketCopies
-- name    : DynApproxIdx_Main_NativeErrataBucketCopies
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:21:11.56229+00:00
-- url     : https://prove2.me/theorems/34abb050-139f-5fbd-a8cc-2d71eebb1799
-- title:
--   Build all packed lower-budget divergence copies for a catalog group
-- statement:
--   The RAM scans the physical ordered references, runs the exact divergence dispatcher for each key, and packs the resulting descriptors and references with no gaps.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d2.hex_e9.Def_DynApproxIdx_Main_NativeErrataPayloadRowInput

namespace DynApproxIdx.Main.NativeErrataBucketCopies
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayload (Form pieces tasks)
open NativeErrataDivergenceEntries (rowAt vectorAt makeEntry forms)
open NativeNumericFormation (wordsAt)

def depth (back : Bool) (ref : Key) (x : Entry) :=
  ErrataDivergence.lcp (ref.text back) (x.key.text back)
def recipe (back edit : Bool) (ref : Key) (x : Entry) :=
  forms edit (depth back ref x) (ref.text back).length (x.key.text back).length
def contents (back edit : Bool) (ref : Key) (db : List Entry) :=
  db.flatMap fun x=>(recipe back edit ref x).map fun f=>(x,f)

def init := cmds [.set 49 0,.set 50 0]
def iteration (back : Bool) :=
  Cmd.seq NativeErrataPayloadRowInput.prepare (.seq (NativeErrataDivergenceEntries.program back) NativeErrataPayloadRowInput.advance)
def loop (back : Bool) := Cmd.whileLt (reg 49) (reg 39) (iteration back)
def program (back : Bool) := Cmd.seq init (loop back)
def scratch := insert 49 (insert 50 (NativeErrataPayloadRowInput.scratch ∪ NativeErrataDivergenceEntries.scratch))

def Frame (rows links vectors stride scratchTable total written : ℕ) (s d : NatState) : Prop :=
  ∀ j,j∉scratch → (j < rowAt rows written ∨ rowAt rows total ≤ j) → (j < links+written ∨ links+total ≤ j) →
    (j < vectorAt vectors stride written ∨ vectorAt vectors stride total ≤ j) →
    (j < scratchTable ∨ scratchTable+12 ≤ j) → d.mem j=s.mem j

structure Layout (R rows links vectors stride table size : ℕ) : Prop where
  low : 128 ≤ rows ∧ 128 ≤ links ∧ 128 ≤ vectors ∧ 128 ≤ table
  high : rowAt rows (3*size) < R ∧ links+3*size < R ∧ vectorAt vectors stride (3*size) < R ∧ stride < R
  separate : (rowAt rows (3*size) ≤ links ∨ links+3*size ≤ rows) ∧
    (rowAt rows (3*size) ≤ vectors ∨ vectorAt vectors stride (3*size) ≤ rows) ∧
    (links+3*size ≤ vectors ∨ vectorAt vectors stride (3*size) ≤ links)
  scratchApart : (table+12 ≤ rows ∨ rowAt rows (3*size) ≤ table) ∧
    (table+12 ≤ links ∨ links+3*size ≤ table) ∧
    (table+12 ≤ vectors ∨ vectorAt vectors stride (3*size) ≤ table)

def ReadyRow (written rows links vectors stride : ℕ) (x : Entry) (u v : NatState) : Prop :=
  v.mem 33=x.key.descriptor ∧ v.mem 41=rowAt rows written ∧ v.mem 42=links+written ∧
  v.mem 43=vectorAt vectors stride written ∧ v.mem 44=stride ∧
  ∀j,j∉NativeErrataPayloadRowInput.scratch → v.mem j=u.mem j

structure Input (back edit : Bool) (R ordered parent rows links vectors stride table : ℕ) (ref : Key)
    (db : List Entry) (I : NatState→Prop) (s : NatState) : Prop where
  layout : Layout R rows links vectors stride table db.length
  valid : I s
  stable : ∀u d,I u → Frame rows links vectors stride table (3*db.length) 0 u d → I d
  size : ∀u,I u → u.mem 39=db.length
  decode : ∀u,I u → ∀ i w x,db[i]?=some x → w+3*(db.length-i) ≤ 3*db.length →
    u.mem 49=i → u.mem 50=w → ∃ id,
    NativeErrataPayloadRowInput.Input R ordered parent i id w rows links vectors stride x u ∧
    ∀v,ReadyRow w rows links vectors stride x u v →
      ∃ J : NatState→Prop,
      NativeErrataDivergenceEntries.Input back edit R table (depth back ref x)
        (rowAt rows w) (links+w) (vectorAt vectors stride w) stride ref x J v

def Recorded (back : Bool) (ref : Key) (rows links vectors stride i : ℕ) (x : Entry) (f : Form) (s : NatState) : Prop :=
  let entry:=makeEntry back ref x (depth back ref x) rows vectors stride i f
  s.mem (links+i)=entry.key.descriptor ∧ wordsAt s.mem entry.key.descriptor (entry.descriptor back) ∧
    wordsAt s.mem entry.key.vector (NativeCatalogSliceWindow.data entry.key.slices)

def labels (back : Bool) (ref : Key) (x : Entry) (f : Form) :=
  (x.owner,NativeCatalogSliceWindow.spell back (NativeErrataPayload.material back ref x.key (depth back ref x) f))

def Semantic : Prop :=
  ∀ (back edit : Bool) (ref : Key) (db : List Entry),
    NativeErrataSliceCopies.valid back ref.slices → (∀x∈db,NativeErrataSliceCopies.valid back x.key.slices) →
    (contents back edit ref db).map (fun p=>labels back ref p.1 p.2) =
      BatchedErrata.transform (if edit then ErrataDivergence.copies (ref.text back)
        else SubstitutionErrata.corrected (ref.text back)) (db.map fun x=>(x.owner,x.key.text back))

def Spec : Prop :=
  (∀ (back edit : Bool) (R ordered parent rows links vectors stride table : ℕ) (ref : Key)
    (db : List Entry) (I : NatState→Prop) (s : NatState),
    Input back edit R ordered parent rows links vectors stride table ref db I s →
    let out:=contents back edit ref db
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*stride+64)+12)*db.length+3 ∧ BEval R (program back) s cost d ∧
      d.mem 50=out.length ∧ wordsAt d.mem links ((List.range out.length).map (rowAt rows)) ∧ (∀i x f,out[i]?=some (x,f) → Recorded back ref rows links vectors stride i x f d) ∧
      I d ∧ d.input=s.input ∧ d.output=s.output ∧ Frame rows links vectors stride table (3*db.length) 0 s d) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataBucketCopies


