-- Prove2me | Definitions.hex_52.hex_38.Def_DynApproxIdx_Main_NativeErrataPreparedFamilyRoot
-- name    : DynApproxIdx_Main_NativeErrataPreparedFamilyRoot
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:47:46.916578+00:00
-- url     : https://prove2.me/theorems/5238d94c-5f0a-5861-8196-f8217df73b24
-- title:
--   Build both physical depth banks of a recursive errata family
-- statement:
--   The machine recovers its active caller frame after stable depth routing and materializes the corrected bank from the actual original routing.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_33.hex_7e.Def_DynApproxIdx_Main_NativeErrataRootFromReferences
import Definitions.hex_59.hex_16.Def_DynApproxIdx_Main_NativeErrataCorrectDepthRoot
import Definitions.hex_ff.hex_87.Def_DynApproxIdx_Main_NativeErrataWithFrame

namespace DynApproxIdx.Main.NativeErrataPreparedFamilyRoot
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeNumericFormation (wordsAt)
open NativeCompactMajorityStep (rawKeys)
open NativePackedSymbolRouting (arenaEnd buckets model nodes other projection queue ranks tags)
open NativeErrataRoutingBuild (Job)
open NativeMergeCatalog (Model)
open WeightedGroups (Item mass)

structure Layout where
  σ : ℕ
  frame : ℕ
  spill : ℕ
  g : ℕ
  h : ℕ
  q : ℕ
  src : ℕ
  dst : ℕ
  table : ℕ
  pieces : ℕ
  depth : ℕ
  allowance : ℕ
  parts : ℕ
  refVector : ℕ
  refRow : ℕ
  refLink : ℕ
  correctedTable : ℕ

def program (back : Bool) (x : Layout) (cmp : Cmd) :=
  Cmd.seq (NativeErrataWithFrame.program x.spill (NativeErrataRootFromReferences.program back cmp))
    (NativeErrataCorrectDepthRoot.program back)

def majority (back : Bool) (xs : List Key) := MajorityReference.heavy (rawKeys back xs).toList
def depths (back : Bool) (xs : List Key) := xs.map fun k=>ErrataDivergence.lcp (majority back xs) (k.text back)
def rootWork (back : Bool) (x : Layout) (lex : Model) (xs : List Key) :=
  let n:=xs.length
  let m:=model (cap x.σ) x.g (depths back xs)
  (3*n+5+NativeSortCatalog.Rate lex n*Nat.clog 2 (max 1 n))+
    NativeCompactMajorityControl.work n x.pieces x.parts x.allowance+4+NativeErrataDepthTags.work n x.pieces x.parts+
    28+6*n+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n

def Held (x : Layout) (lex : Model) (n j : ℕ) :=
  128 ≤ j ∧ (j < x.g ∨ arenaEnd x.g n ≤ j) ∧ NativeCompactMajorityStep.Held x.g x.h x.q j ∧
  NativeErrataDepthTags.Held x.g x.h x.q (tags x.g) n j ∧
  j≠x.g+24 ∧ j≠x.g+25 ∧ j≠x.g+20 ∧ j≠x.table+n ∧ NativeErrataLexicalView.Protected lex x.src x.dst n j

structure Image (back : Bool) (x : Layout) (xs : List Key) (u : NatState) where
  tableBank : ℕ
  keep : ℕ
  key : Key
  order : List ℕ
  trace : List Job
  bucketsOf : List Item
  majorityKey : (key.text back).take keep=majority back xs
  tagsExact : order=NativeStableTagRanks.rankOrder (depths back xs)
  tagBuckets : bucketsOf=NativeGroupNumericTags.buckets (NativeTagProjection.values (depths back xs) order)
  bucketValid : NativeErrataBuckets.Good bucketsOf
  controls : u.mem (x.g+20)=xs.length ∧ u.mem (x.g+22)=keep ∧ u.mem (x.g+24)=x.table ∧ u.mem (x.g+13)=tableBank
  bankChoice : tableBank=ranks x.g xs.length ∨ tableBank=other x.g xs.length
  stableOrder : order.Perm (List.range xs.length)
  sortedIndices : wordsAt u.mem tableBank order
  tagged : NativeErrataBuckets.tags bucketsOf=NativeTagProjection.values (depths back xs) order
  records : wordsAt u.mem (buckets x.g xs.length) (NativeErrataBuckets.records (projection x.g xs.length) bucketsOf)
  tree : wordsAt u.mem (nodes x.g xs.length) (NativeErrataRouting.image (nodes x.g xs.length) (NativeErrataRoutingBuild.target bucketsOf))
  visits : NativeErrataRoutingLog.Visits (projection x.g xs.length) bucketsOf
    [(NativeErrataRoutingBuild.rootTask bucketsOf (nodes x.g xs.length),NativeErrataRoutingBuild.target bucketsOf)] trace
  traceLength : trace.length=2*bucketsOf.length+1
  tracePerm : trace.Perm
    (NativeErrataRoutingLog.jobs (NativeErrataRoutingBuild.rootTask bucketsOf (nodes x.g xs.length)) (NativeErrataRoutingBuild.target bucketsOf))
  traceWords : wordsAt u.mem (queue x.g xs.length) (NativeErrataRoutingBuild.data trace)
  shapes : ∀j∈trace,NativeErrataRoutingShape.Shape (projection x.g xs.length) bucketsOf j.1 j.2

structure Input (back edit : Bool) (x : Layout) (lex : Model) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (xs : List Key) (decode : ℕ→Key) (h : Header) (dbs : ∀ {u},Image back x xs u → List (List Entry))
    (V : ∀u,Image back x xs u→NatState→Prop) (s : NatState) : Prop where
  frame : x.frame < cap x.σ ∧ s.mem 63=x.frame
  spill : x.spill < cap x.σ ∧ Held x lex xs.length x.spill
  gLow : 128 ≤ x.g
  route : ∀u,u.mem x.spill=x.frame → (∀j,j≠x.spill → u.mem j=s.mem j) →
    NativeErrataRootFromReferences.Input back x.σ x.g x.h x.q x.src x.dst x.table x.pieces x.depth
      x.allowance x.parts lex name inv xs decode u
  correct : ∀u (im : Image back x xs u),u.mem 63=x.frame →
    (∀j,Held x lex xs.length j → j≠x.spill → u.mem j=s.mem j) →
    NativeErrataCorrectDepthRoot.Input back edit (cap x.σ) x.frame x.g xs.length im.tableBank x.table xs.length
      im.keep x.refVector x.refRow x.refLink x.correctedTable im.bucketsOf im.trace im.order im.key h
      (dbs im) (V u im) u

def Spec : Prop :=
  (∀ (back edit : Bool) (x : Layout) (lex : Model) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (xs : List Key) (decode : ℕ→Key) (h : Header) (dbs : ∀ {u},Image back x xs u → List (List Entry))
    (V : ∀u,Image back x xs u→NatState→Prop) (s : NatState),
    Input back edit x lex name inv xs decode h (@dbs) V s →
    ∃ (cost : ℕ) (u d : NatState) (im : Image back x xs u),
      let ref:=(NativeErrataCorrectDepthRoot.material back x.refRow x.refVector im.keep im.key).key
      let corrected:=NativeErrataPackedCorrectedBank.items back edit ref im.bucketsOf (dbs im)
      cost ≤ rootWork back x lex xs+2+(18*im.key.slices.length+32+((dbs im).map (NativeErrataBucketPass.budget h)).sum) ∧
      BEval (cap x.σ) (program back x lex.compare) s cost d ∧ u.mem 63=x.frame ∧ ref.text back=majority back xs ∧
      (ref.text back).length=im.keep ∧
      NativeErrataBucketPass.Materialized back edit x.frame x.correctedTable h im.bucketsOf ref (dbs im) im.bucketsOf.length d ∧
      V u im d ∧ corrected.map Prod.fst=im.bucketsOf.map Prod.fst ∧
      wordsAt d.mem x.correctedTable (NativeErrataBuckets.records h.links corrected) ∧
      wordsAt d.mem h.links (NativeErrataPackedCorrectedBank.references h.rows (mass corrected)) ∧ d.mem (x.frame+20)=mass corrected ∧
      d.input=s.input ∧ d.output=s.output) ∧
  ∀back x cmp,cmp.room→(program back x cmp).room
end DynApproxIdx.Main.NativeErrataPreparedFamilyRoot


