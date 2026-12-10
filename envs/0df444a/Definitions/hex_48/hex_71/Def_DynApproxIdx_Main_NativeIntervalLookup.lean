-- Prove2me | Definitions.hex_48.hex_71.Def_DynApproxIdx_Main_NativeIntervalLookup
-- name    : DynApproxIdx_Main_NativeIntervalLookup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T10:32:28.60212+00:00
-- url     : https://prove2.me/theorems/48719095-d725-52e8-a520-44c4aea4ea8c
-- title:
--   Physical arrays and code for an interval occurrence test
-- statement:
--   Given a sorted array of seed positions, the pattern cuts, the local edge coordinates, and the named parse directory, the word RAM computes the indexed interval test. It uses one binary search on the seed array. A negative probe tests at most the product of the cut count, the edge count and four times the error budget plus one, followed by at most twice the budget plus one terminal starts. Both distance functions are supported. The input, output and stored directory are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, approximate occurrence reporting using clipped fragments and global anchors.

import Definitions.hex_02.hex_38.Def_DynApproxIdx_Main_NativeDirectCandidate
import Definitions.hex_33.hex_19.Def_DynApproxIdx_Main_NativeSeedProbe
namespace DynApproxIdx.Main.NativeIntervalLookup
open NativeLiteralSliceEqual NativeApproximateStart NativeApproximatePath NativeFragmentSplit RangeTree.RAM
open RangeTree.RAM.Expr (reg)

structure Catalog where
  cuts : List ℕ
  edges : List ℕ
  seeds : Array ℕ
  cutBase : ℕ
  edgeBase : ℕ
  seedBase : ℕ

def spread (k : ℕ) := 4*k+1
def border (c : Catalog) (k : ℕ) := c.edges.length*c.cuts.length*spread k
def count (c : Catalog) (k : ℕ) := border c k+(2*k+1)
def position (c : Catalog) (k lo hi j : ℕ) :=
  if j < border c k then
    let row:=j/spread k
    lo+AnchorRect.searchLo (c.cuts[row%c.cuts.length]!) (c.edges[row/c.cuts.length]!) k+j%spread k
  else hi-2*k+(j-border c k)
def accept (κ : QKind) (P T : List ℕ) (k lo hi a : ℕ) :=
  decide (lo ≤ a ∧ a ≤ hi) && NativeDirectCandidate.verdict κ P T k a
def seen (c : Catalog) (κ : QKind) (P T : List ℕ) (k lo hi j : ℕ) :=
  (List.range j).any fun i=>accept κ P T k lo hi (position c k lo hi i)

def fields (c : Catalog) (k m n : ℕ) :=
  [k,m,n,c.cutBase,c.cuts.length,c.edgeBase,c.edges.length,c.seedBase,c.seeds.size]
def arrayAt (base : ℕ) (xs : List ℕ) (m : ℕ→ℕ) := ∀ j (h : j<xs.length),m (base+j)=xs[j]
def data (c : Catalog) (q k m n : ℕ) (v : ℕ→ℕ) :=
  arrayAt (q+40) (fields c k m n) v ∧ arrayAt c.cutBase c.cuts v ∧ arrayAt c.edgeBase c.edges v ∧ NativeSeedProbe.stored c.seedBase c.seeds v

def deg := 4*get 40+1
def splitEnd := get 46*get 44*deg
def stopAt := splitEnd+(2*get 40+1)
def index := get 52
def cut := Expr.load (get 43+(reg 19%get 44))
def edge := Expr.load (get 45+(reg 19/get 44))
def selectPos := Cmd.ifLt index splitEnd (.seq (.set 19 (index/deg)) (.set 20 (get 50+(edge-(cut+get 40))+index%deg)))
  (.set 20 (get 51-2*get 40+(index-splitEnd)))
def call := Cmd.seq (cmds [.set 60 (get 40),.set 62 (get 41),.set 63 (get 42)])
  (.seq NativeDirectCandidate.program (.ifLt 0 (reg 22) (NativeApproximateStart.put 53 1) .skip))
def consider := Cmd.ifLt (reg 20) (get 50) .skip (.ifLt (get 51) (reg 20) .skip call)
def step := Cmd.seq selectPos (.seq consider (NativeApproximateStart.put 52 (index+1)))
def loop := Cmd.whileLt index stopAt step
def localSearch := Cmd.seq (stores [(52,0),(53,0)]) (.seq loop (.set 22 (get 53)))
def prep := cmds [NativeApproximateStart.put 50 (reg 50),NativeApproximateStart.put 51 (reg 51),.set 48 (get 47),.set 49 (get 48)]
def program := Cmd.seq prep (.seq NativeSeedProbe.program (.ifLt 0 (reg 22) .skip localSearch))
def scratch := NativeApproximatePath.scratch ∪ ({22,48,49,60,61,62,63} : Finset ℕ)
def outside (q a : ℕ) := (a<q+10 ∨ q+28 ≤ a) ∧ (a<q+50 ∨ q+54 ≤ a)
def frame (q : ℕ) (s d : NatState) := ∀j,j∉scratch → outside q j → d.mem j=s.mem j
structure Fits (R q k m n lo hi : ℕ) (c : Catalog) : Prop where
  floor : 128 ≤ q
  upper : q+54<R
  numbers : k<R ∧ m<R ∧ n<R ∧ lo<R ∧ hi<R
  extent : count c k<R
  cutRange : 128 ≤ c.cutBase ∧ c.cutBase+c.cuts.length ≤ q
  edgeRange : 128 ≤ c.edgeBase ∧ c.edgeBase+c.edges.length ≤ q
  seedRange : 128 ≤ c.seedBase ∧ c.seedBase+c.seeds.size ≤ q
  cutValues : ∀x∈c.cuts,x<R
  edgeValues : ∀x∈c.edges,x<R
  seedValues : ∀x∈c.seeds.toList,x<R
  starts : ∀j,j<count c k → position c k lo hi j<R
structure Query where
  catalog : Catalog
  P : List ℕ
  T : List ℕ
  k : ℕ
  lo : ℕ
  hi : ℕ
  q : ℕ
  da : ℕ
  db : ℕ
  ta : ℕ
  tb : ℕ
  rows : List Round
  name : ParseSymbol→ℕ
  inv : ℕ→ParseSymbol
  kind : QKind

def Query.edit (a : Query) := ShortWindow.canEdit a.kind
def Query.valid (a : Query) (R : ℕ) := Fits R a.q a.k a.P.length a.T.length a.lo a.hi a.catalog ∧
  a.da<R ∧ a.db<R ∧ a.rows.length<R ∧ paths a.edit a.k<R
structure Context (a : Query) (R : ℕ) (s : NatState) : Prop where
  values : data a.catalog a.q a.k a.P.length a.T.length s.mem
  roots : Directory R a.q a.ta a.tb a.name a.inv s.mem a.da a.db (a.P.map ParseSymbol.letter) (a.T.map ParseSymbol.letter) a.rows
  anchor : Anchor s a.da a.db a.q a.ta a.tb a.rows.length a.edit
def Query.work (a : Query) := 18+8*Nat.clog 2 (a.catalog.seeds.size+1)+
  count a.catalog a.k*(NativeApproximateStart.work a.P.length a.k a.rows a.edit+18)
def Query.answer (a : Query) := (ReportingIntervals.seedProbe a.catalog.seeds a.lo a.hi).1 ||
  (ReportingIntervals.nearby a.catalog.cuts a.catalog.edges a.k a.lo a.hi).any (accept a.kind a.P a.T a.k a.lo a.hi)
def LookupSpec : Prop := ∀ (σ : ℕ) (a : Query) (s : NatState), a.valid (cap σ) → Context a (cap σ) s →
  s.mem 50=a.lo → s.mem 51=a.hi →
  ∃ n d, n ≤ a.work ∧ BEval (cap σ) program s n d ∧ d.mem 22=(if a.answer then 1 else 0) ∧ Context a (cap σ) d ∧
    frame a.q s d ∧ d.input=s.input ∧ d.output=s.output ∧
    ∀ (w pc : ℕ) (st : DynBrooks.Config w) (P : DynBrooks.Program) (ω : ℕ→BitVec w),
      (8*(program.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (program.emit.code pc) →
      Matches s (view st) → ∃ j,j ≤ (program.emit.size+2)*n ∧ (DynBrooks.run P ω st j).pc=pc+program.emit.size ∧
        Matches d (view (DynBrooks.run P ω st j)) ∧ (∀i<j,¬DynBrooks.IsCompleted P (DynBrooks.run P ω st i)) ∧
        ∀i ≤ j,(DynBrooks.run P ω st i).coinPos=st.coinPos ∧ usedCells (DynBrooks.run P ω st i) ≤ usedCells st+i
def IndexedLookupSpec : Prop := ∀ (a : Query) (ops : List FragmentPass) (names : List ParseSymbol),
  let pi:=IndexedFragmentKeys.build (a.P.map ParseSymbol.letter) ops
  let ti:=IndexedFragmentKeys.build (a.T.map ParseSymbol.letter) ops
  (∀x∈NamedFragmentLCE.symbols pi,x∈names) → (∀x∈NamedFragmentLCE.symbols ti,x∈names) →
  ReportingIntervals.checkEdges a.kind (NamedFragmentLCE.encode names pi) (NamedFragmentLCE.encode names ti) a.P.length a.T.length a.catalog.seeds a.catalog.cuts a.catalog.edges a.k a.lo a.hi=a.answer
end DynApproxIdx.Main.NativeIntervalLookup


