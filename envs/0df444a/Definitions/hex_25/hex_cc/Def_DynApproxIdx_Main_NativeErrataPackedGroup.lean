-- Prove2me | Definitions.hex_25.hex_cc.Def_DynApproxIdx_Main_NativeErrataPackedGroup
-- name    : DynApproxIdx_Main_NativeErrataPackedGroup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:24:22.437133+00:00
-- url     : https://prove2.me/theorems/25cc6e93-29de-51ed-be88-855576fb342e
-- title:
--   Pack a catalog group through any verified bounded payload recipe
-- statement:
--   The same physical row loop can run a checked recipe that emits up to three child rows. Its output is a contiguous reference vector with the exact emitted row descriptors.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_34.hex_ab.Def_DynApproxIdx_Main_NativeErrataBucketCopies

namespace DynApproxIdx.Main.NativeErrataPackedGroup
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayload (Form material)
open NativeErrataDivergenceEntries (rowAt vectorAt makeEntry)
open NativeErrataBucketCopies (init Frame Layout scratch ReadyRow)
open NativeNumericFormation (wordsAt)

structure Recipe where
  program : Cmd
  depth : Entry → ℕ
  forms : Entry → List Form

def contents (plan : Recipe) (db : List Entry) :=
  db.flatMap fun x=>(plan.forms x).map fun f=>(x,f)

def iteration (plan : Recipe) :=
  Cmd.seq NativeErrataPayloadRowInput.prepare (.seq plan.program NativeErrataPayloadRowInput.advance)
def loop (plan : Recipe) := Cmd.whileLt (reg 49) (reg 39) (iteration plan)
def program (plan : Recipe) := Cmd.seq init (loop plan)

def Recorded (back : Bool) (ref : Key) (plan : Recipe) (rows links vectors stride i : ℕ) (x : Entry) (f : Form) (s : NatState) : Prop :=
  let entry:=makeEntry back ref x (plan.depth x) rows vectors stride i f
  s.mem (links+i)=entry.key.descriptor ∧ wordsAt s.mem entry.key.descriptor (entry.descriptor back) ∧
    wordsAt s.mem entry.key.vector (NativeCatalogSliceWindow.data entry.key.slices)

def Step (back : Bool) (R table rows links vectors stride : ℕ) (ref : Key) (plan : Recipe)
    (x : Entry) (u : NatState) : Prop :=
  let forms:=plan.forms x
  ∃ (cost : ℕ) (d : NatState),cost ≤ (18*stride+64)*forms.length+4 ∧ BEval R plan.program u cost d ∧
    d.mem 36=forms.length ∧
    (∀ i f,forms[i]?=some f →
      Recorded back ref plan rows links vectors stride i x f d ∧
      6*(material back ref x.key (plan.depth x) f).length ≤ stride) ∧
    d.input=u.input ∧ d.output=u.output ∧
    ∀ j,j∉NativeErrataDivergenceEntries.scratch → (j < rows ∨ rows+12 ≤ j) → (j < links ∨ links+3 ≤ j) →
      (j < vectors ∨ vectors+3*stride ≤ j) → (j < table ∨ table+12 ≤ j) → d.mem j=u.mem j

structure Input (back : Bool) (R ordered parent rows links vectors stride table : ℕ) (ref : Key) (plan : Recipe)
    (db : List Entry) (I : NatState→Prop) (s : NatState) : Prop where
  layout : Layout R rows links vectors stride table db.length
  valid : I s
  stable : ∀u d,I u → Frame rows links vectors stride table (3*db.length) 0 u d → I d
  size : ∀u,I u → u.mem 39=db.length
  shape : ∀ x∈db,(plan.forms x).length ≤ 3
  decode : ∀u,I u → ∀ i w x,db[i]?=some x → w+3*(db.length-i) ≤ 3*db.length →
    u.mem 49=i → u.mem 50=w → ∃ id,
    NativeErrataPayloadRowInput.Input R ordered parent i id w rows links vectors stride x u ∧
    ∀v,ReadyRow w rows links vectors stride x u v →
      Step back R table (rowAt rows w) (links+w) (vectorAt vectors stride w) stride ref plan x v

def Spec : Prop :=
  (∀ (back : Bool) (R ordered parent rows links vectors stride table : ℕ) (ref : Key) (plan : Recipe)
    (db : List Entry) (I : NatState→Prop) (s : NatState),
    Input back R ordered parent rows links vectors stride table ref plan db I s →
    let out:=contents plan db
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*stride+64)+12)*db.length+3 ∧ BEval R (program plan) s cost d ∧
      d.mem 50=out.length ∧ wordsAt d.mem links ((List.range out.length).map (rowAt rows)) ∧
      (∀i x f,out[i]?=some (x,f) → Recorded back ref plan rows links vectors stride i x f d) ∧
      I d ∧ d.input=s.input ∧ d.output=s.output ∧ Frame rows links vectors stride table (3*db.length) 0 s d) ∧
  ∀plan,plan.program.room → (program plan).room
end DynApproxIdx.Main.NativeErrataPackedGroup


