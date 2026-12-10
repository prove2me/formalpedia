-- Prove2me | Definitions.hex_1a.hex_49.Def_DynApproxIdx_Main_NativeErrataDivergenceEntries
-- name    : DynApproxIdx_Main_NativeErrataDivergenceEntries
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:02:36.503025+00:00
-- url     : https://prove2.me/theorems/1a49fdb1-4749-5ed6-a1cb-57fa8337abc3
-- title:
--   Emit the correct Hamming or edit records at a physical divergence
-- statement:
--   The RAM reads the actual lengths and distance mode, emits zero, one, or three child entries, and stores the number emitted. The materialized words agree with the exact recurrence for both distances.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_36.hex_48.Def_DynApproxIdx_Main_NativeConstructErrataEntry
import Definitions.hex_71.hex_89.Def_DynApproxIdx_Main_SubstitutionErrata

namespace DynApproxIdx.Main.NativeErrataDivergenceEntries
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayload (Form pieces tasks material)
open NativeCatalogSliceBatch (capacity)
open NativeNumericFormation (wordsAt)

def forms (edit : Bool) (depth refLength keyLength : ℕ) : List Form :=
  if edit then NativeErrataPayload.forms depth refLength keyLength
  else if depth < refLength ∧ depth < keyLength then [.substitution] else []

def rowAt (rows i : ℕ) := rows+4*i
def vectorAt (vectors stride i : ℕ) := vectors+stride*i
def makeEntry (back : Bool) (ref : Key) (src : Entry) (depth rows vectors stride i : ℕ) (f : Form) : Entry :=
  ⟨⟨rowAt rows i,vectorAt vectors stride i,material back ref src.key depth f⟩,src.owner⟩

def prepare (i : ℕ) :=
  cmds [.set 14 (reg 41+Expr.lit (4*i)),.set 16 (reg 42+Expr.lit i),.set 10 (reg 43+reg 44*Expr.lit i)]
def emit (back : Bool) : ℕ → List Form → Cmd
  | i,[] => .set 36 (Expr.lit i)
  | i,f::fs => Cmd.seq (prepare i) (Cmd.seq (NativeConstructErrataEntry.program back f) (emit back (i+1) fs))
def editOnly (yes no : Cmd) := Cmd.ifLt 0 (reg 35) yes no
def program (back : Bool) :=
  Cmd.ifLt (reg 34) (NativeCatalogSliceTask.member 32 2)
    (Cmd.ifLt (reg 34) (NativeCatalogSliceTask.member 33 2)
      (editOnly (emit back 0 [.insertion,.deletion,.substitution]) (emit back 0 [.substitution]))
      (editOnly (emit back 0 [.insertion]) (emit back 0 [])))
    (emit back 0 [])

def scratch := insert 36 (insert 10 (insert 14 (insert 16 NativeConstructErrataEntry.scratch)))
def Frame (rows links vectors stride table : ℕ) (s d : NatState) : Prop :=
  ∀ j,j∉scratch → (j < rows ∨ rows+12 ≤ j) → (j < links ∨ links+3 ≤ j) →
    (j < vectors ∨ vectors+3*stride ≤ j) → (j < table ∨ table+12 ≤ j) → d.mem j=s.mem j

structure Layout (R rows links vectors stride : ℕ) (s : NatState) : Prop where
  low : 128 ≤ rows ∧ 128 ≤ links ∧ 128 ≤ vectors
  high : rows+12 < R ∧ links+3 < R ∧ vectors+3*stride < R ∧ stride < R
  separate : (rows+12 ≤ links ∨ links+3 ≤ rows) ∧ (rows+12 ≤ vectors ∨ vectors+3*stride ≤ rows) ∧
    (links+3 ≤ vectors ∨ vectors+3*stride ≤ links)
  registers : s.mem 41=rows ∧ s.mem 42=links ∧ s.mem 43=vectors ∧ s.mem 44=stride

def prepared (rows links vectors stride i : ℕ) (s : NatState) :=
  ((s.put 14 (rowAt rows i)).put 16 (links+i)).put 10 (vectorAt vectors stride i)

structure Input (back edit : Bool) (R table depth rows links vectors stride : ℕ) (ref : Key) (src : Entry)
    (I : NatState→Prop) (s : NatState) : Prop where
  layout : Layout R rows links vectors stride s
  depthFit : depth < R
  refFit : 128 ≤ ref.descriptor ∧ ref.descriptor+3 < R ∧ (ref.text back).length < R
  srcFit : 128 ≤ src.key.descriptor ∧ src.key.descriptor+3 < R ∧ (src.key.text back).length < R
  fields : s.mem 32=ref.descriptor ∧ s.mem 33=src.key.descriptor ∧ s.mem 34=depth ∧ s.mem 35=(if edit then 1 else 0)
  lengths : s.mem (ref.descriptor+2)=(ref.text back).length ∧ s.mem (src.key.descriptor+2)=(src.key.text back).length
  valid : I s
  stable : ∀u d,I u → Frame rows links vectors stride table u d → I d
  tableSafe : 128 ≤ table ∧
    (table+12 ≤ rows ∨ rows+12 ≤ table) ∧ (table+12 ≤ links ∨ links+3 ≤ table) ∧
    (table+12 ≤ vectors ∨ vectors+3*stride ≤ table)
  decode : ∀u,I u → ∀ i f,(forms edit depth (ref.text back).length (src.key.text back).length)[i]?=some f →
    6*capacity (tasks back ref src.key depth (pieces f)) ≤ stride ∧
    NativeConstructErrataEntry.Input back R table (vectorAt vectors stride i) depth
      (rowAt rows i) (links+i) ref src f (prepared rows links vectors stride i u)

def Semantic : Prop :=
  ∀ (back edit : Bool) (ref key : Key),NativeErrataSliceCopies.valid back ref.slices → NativeErrataSliceCopies.valid back key.slices →
    let d:=ErrataDivergence.lcp (ref.text back) (key.text back)
    let fs:=forms edit d (ref.text back).length (key.text back).length
    (fs.map (material back ref key d)).map (NativeCatalogSliceWindow.spell back) =
      if edit then ErrataDivergence.copies (ref.text back) (key.text back)
      else SubstitutionErrata.corrected (ref.text back) (key.text back)

def Spec : Prop :=
  (∀ (back edit : Bool) (R table depth rows links vectors stride : ℕ) (ref : Key) (src : Entry)
    (I : NatState→Prop) (s : NatState),
    Input back edit R table depth rows links vectors stride ref src I s →
    let fs:=forms edit depth (ref.text back).length (src.key.text back).length
    ∃ (cost : ℕ) (d : NatState),cost ≤ (18*stride+64)*fs.length+4 ∧ BEval R (program back) s cost d ∧
      d.mem 36=fs.length ∧
      (∀i f,fs[i]?=some f →
        let x:=makeEntry back ref src depth rows vectors stride i f
        d.mem (links+i)=x.key.descriptor ∧ wordsAt d.mem x.key.descriptor (x.descriptor back) ∧
        wordsAt d.mem x.key.vector (NativeCatalogSliceWindow.data x.key.slices)) ∧
      I d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j∉scratch → (j < rows ∨ rows+12 ≤ j) → (j < links ∨ links+3 ≤ j) →
        (j < vectors ∨ vectors+3*stride ≤ j) → (j < table ∨ table+12 ≤ j) → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataDivergenceEntries


