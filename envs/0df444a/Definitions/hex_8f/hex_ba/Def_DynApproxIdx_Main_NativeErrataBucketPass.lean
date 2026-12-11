-- Prove2me | Definitions.hex_8f.hex_ba.Def_DynApproxIdx_Main_NativeErrataBucketPass
-- name    : DynApproxIdx_Main_NativeErrataBucketPass
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:43:42.658537+00:00
-- url     : https://prove2.me/theorems/8fbad2d6-05c9-59ee-986e-379d21375076
-- title:
--   Transform every depth bucket into one physical corrected catalog bank
-- statement:
--   The native loop installs every corrected bucket and its exact output references and owner descriptors. Append-only placement preserves all earlier buckets and their payloads.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f1.hex_73.Def_DynApproxIdx_Main_NativeErrataBucketPassStep

namespace DynApproxIdx.Main.NativeErrataBucketPass
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeErrataBucketPassStep (Cursor Outside)
open NativeErrataPayloadCommit (record)
open NativeErrataBucketCopies (contents labels Recorded depth)
open NativeErrataDivergenceEntries (rowAt vectorAt)
open NativeNumericFormation (wordsAt)
open WeightedGroups (Item)

def program (back : Bool) := Cmd.whileLt (reg 41) (reg 44) (NativeErrataBucketPassStep.program back)

def out (back edit : Bool) (ref : Key) (dbs : List (List Entry)) (i : ℕ) := contents back edit ref dbs[i]!
def counts (back edit : Bool) (ref : Key) (dbs : List (List Entry)) := dbs.map fun db=>(contents back edit ref db).length
def written (back edit : Bool) (ref : Key) (dbs : List (List Entry)) (i : ℕ) := ((counts back edit ref dbs).take i).sum

def current (h : Header) (n : ℕ) : Header := {h with written:=n}

def Materialized (back edit : Bool) (frame table : ℕ) (h : Header) (bs : List Item) (ref : Key)
    (dbs : List (List Entry)) (i : ℕ) (s : NatState) : Prop :=
  s.mem (frame+20)=written back edit ref dbs i ∧ ∀ j < i,
    let h:=current h (written back edit ref dbs j)
    let rows:=rowAt h.rows h.written
    let links:=h.links+h.written
    let vectors:=vectorAt h.vectors h.stride h.written
    let copies:=out back edit ref dbs j
    wordsAt s.mem (record table j) [bs[j]!.1,links,copies.length] ∧
    wordsAt s.mem links ((List.range copies.length).map (rowAt rows)) ∧
    ∀ (k : ℕ) (x : Entry) (f : NativeErrataPayload.Form),copies[k]?=some (x,f) →
      Recorded back ref rows links vectors h.stride k x f s

def capacity (dbs : List (List Entry)) := 3*(dbs.map List.length).sum

structure Input (back edit : Bool) (R frame table inTable start bank : ℕ) (h : Header)
    (bs : List Item) (ids : List ℕ) (ref : Key) (dbs : List (List Entry)) (V : NatState→Prop) (s : NatState) : Prop where
  finite : bs.length < R
  sizes : dbs.length=bs.length
  cursor : Cursor frame inTable 0 start bank bs.length s
  zero : s.mem (frame+20)=0
  valid : V s
  low : 128 ≤ frame
  frameBefore : frame+24 ≤ table ∧ frame+24 ≤ h.rows ∧ frame+24 ≤ h.links ∧ frame+24 ≤ h.vectors
  recordsBefore : record table bs.length ≤ h.rows ∧ record table bs.length ≤ h.links ∧ record table bs.length ≤ h.vectors
  scratchBefore : h.scratch+12 ≤ table ∧ h.scratch+12 ≤ h.rows ∧ h.scratch+12 ≤ h.links ∧ h.scratch+12 ≤ h.vectors
  packed : rowAt h.rows (capacity dbs) ≤ h.links ∧ h.links+capacity dbs ≤ h.vectors
  enough : ∀ i < bs.length, written back edit ref dbs i+3*dbs[i]!.length ≤ capacity dbs
  fitsVectors : ∀j < bs.length,∀ (k : ℕ) (x : Entry) (f : NativeErrataPayload.Form),
    (out back edit ref dbs j)[k]?=some (x,f) →
    (NativeCatalogSliceWindow.data (NativeErrataPayload.material back ref x.key (depth back ref x) f)).length ≤ h.stride
  stable : ∀ i u v,V u →
    (∀j,128 ≤ j → Outside frame (record table i) (current h (written back edit ref dbs i)) dbs[i]!.length j → v.mem j=u.mem j) → V v
  decode : ∀ i < bs.length,∀u,Cursor frame inTable i start bank bs.length u → V u →
    Materialized back edit frame table h bs ref dbs i u → ∃ I : NatState→Prop,
      NativeErrataBucketPassStep.Input back edit R frame table i inTable start bank (current h (written back edit ref dbs i))
        bs ids ref dbs[i]! I u

def budget (h : Header) (db : List Entry) := (3*(18*h.stride+64)+12)*db.length+44

def Spec : Prop :=
  (∀ (back edit : Bool) (R frame table inTable start bank : ℕ) (h : Header)
    (bs : List Item) (ids : List ℕ) (ref : Key) (dbs : List (List Entry)) (V : NatState→Prop) (s : NatState),
    Input back edit R frame table inTable start bank h bs ids ref dbs V s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ (dbs.map (budget h)).sum+1 ∧ BEval R (program back) s cost d ∧
      Cursor frame inTable bs.length start bank bs.length d ∧ Materialized back edit frame table h bs ref dbs bs.length d ∧
      V d ∧ d.input=s.input ∧ d.output=s.output) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataBucketPass


