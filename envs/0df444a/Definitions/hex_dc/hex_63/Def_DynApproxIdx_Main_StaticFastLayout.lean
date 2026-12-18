-- Prove2me | Definitions.hex_dc.hex_63.Def_DynApproxIdx_Main_StaticFastLayout
-- name    : DynApproxIdx_Main_StaticFastLayout
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T10:32:30.558049+00:00
-- url     : https://prove2.me/theorems/dc6396e0-9932-5280-a875-af11578bd074
-- title:
--   Weighted two-level static errata layout
-- statement:
--   Recursive error-budget search with a second weighted next-letter tree in the terminal LCP bin, its immutable label arrays, and the associated abstract work and storage measures.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_6e.hex_a5.Def_DynApproxIdx_Main_StaticIntervalLayout
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter

def depth (n : ℕ) := Nat.log 2 n + 1

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

def ref (db : List Entry) := heavy (db.map Prod.snd)
def off (db : List Entry) (e : Entry) := lcp (ref db) e.2
def groups (db : List Entry) := bins (off db) db
def cut (db : List Entry) (p : Word) := lcp (ref db) p
def outer (db : List Entry) (p : Word) := ErrataBuckets.splitAt (groups db) (cut db p)
def eqRows (db : List Entry) (p : Word) := middle (groups db) (outer db p)
def higher (db : List Entry) (p : Word) :=
  (outer db p).upper.flatMap (pieceRows (groups db))

structure Tie where
  kids : List State
  next : State
  steps : ℕ

def tie (edit : Bool) (db : List Entry) (p : Word) : Tie :=
  match p.drop (cut db p) with
  | [] => ⟨[],([],[]),0⟩
  | x::xs =>
    if cut db p = (ref db).length then
      let rows := terminalRows db
      let z := dispatch edit x xs rows
      ⟨z.1,z.2,(ErrataBuckets.splitAt (bins tag rows) (x+1)).steps⟩
    else
      ⟨[],(x::xs,dropRows (cut db p) (eqRows db p)),0⟩

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

def primary (db : List Entry) (p : Word) : List Interval :=
  if cut db p = p.length then
    let w := seek (cut db p) (index (groups db))
    intervals w.start w.count ++ intervals (w.start+w.count) (db.length-(w.start+w.count))
  else []

def inside (rs : List Interval) (labels : List ℕ) : Prop :=
  ∀ q ∈ rs, q.1 ≤ q.2 ∧ q.2 < labels.length

def outside (edit : Bool) (db : List Entry) (p : Word) :=
  children edit (ref db) p (groups db) (outer db p)

def lower (edit : Bool) (db : List Entry) (p : Word) :=
  outside edit db p ++ (tie edit db p).kids

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

def outsidePrice (a k : ℕ) (edit : Bool) (db : List Entry) (p : Word) :=
  (outer db p).steps + ((outside edit db p).map (allocation a k)).sum

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

def tiePrice (a k : ℕ) (edit : Bool) (db : List Entry) (p : Word) :=
  let t := tie edit db p
  t.steps + (t.kids.map (allocation a k)).sum + allocation a (k+1) t.next

def steps (edit : Bool) (db : List Entry) (p : Word) :=
  (outer db p).steps + (tie edit db p).steps

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

abbrev Batch := List ℕ × List Interval

def hits (id : ℕ) (b : Batch) := cnt b.2 b.1 id

def validBatch (b : Batch) := inside b.2 b.1

structure Trace where
  out : List Batch
  work : ℕ
  calls : ℕ

def Trace.answer (t : Trace) (id : ℕ) := (t.out.map (hits id)).sum

def Trace.size (t : Trace) := (t.out.map (fun b => b.2.length)).sum

def Trace.ok (t : Trace) : Prop :=
  (∀ b ∈ t.out, validBatch b) ∧ t.size ≤ 2*t.work ∧ t.calls ≤ 7*t.work

def Trace.add (t u : Trace) : Trace := ⟨t.out ++ u.out,t.work+u.work,t.calls+u.calls⟩

def blank : Trace := ⟨[],0,0⟩

def gatherTrace (child : State → Trace) (xs : List State) : Trace :=
  xs.foldr (fun s t => (child s).add t) blank

def initial (edit : Bool) (db : List Entry) (p : Word) : Trace :=
  ⟨[(terminal (groups db),primary db p)], steps edit db p, (lower edit db p).length + 1⟩

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

def Good (a : ℕ) (edit : Bool) (k : ℕ) (s : State) (t : Trace) : Prop :=
  t.ok ∧ t.work ≤ allocation a k s ∧ ∀ id, t.answer id = eval edit k id s

def exactLayer (s : State) : Trace :=
  if s.2 = [] then blank else ⟨[(zeroLabD s.2,zeroEmitD s.1 s.2)],1,0⟩

def visit (edit : Bool) (prev next : State → Trace) (s : State) : Trace :=
  ((initial edit s.2 s.1).add (gatherTrace prev (lower edit s.2 s.1))).add
    (next (tie edit s.2 s.1).next)

def walk (edit : Bool) (prev : State → Trace) : ℕ → State → Trace
  | 0,_ => blank
  | f+1,s => if s.2 = [] then blank else visit edit prev (walk edit prev f) s

def query (edit : Bool) : ℕ → State → Trace
  | 0,s => exactLayer s
  | k+1,s => walk edit (query edit k) (depth s.2.length) s

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

abbrev Tables := List (List ℕ)
abbrev Catalog := List Entry → Tables

def backed (tabs : Tables) (t : Trace) := ∀ b ∈ t.out, b.1 ∈ tabs
def serves (make : Catalog) (run : State → Trace) := ∀ s, backed (make s.2) (run s)
def vacant (run : State → Trace) := ∀ p, (run (p,[])).out = []

def inventory (pack : Piece → Tables) (leaf : Item → Tables) : Tree → Tables
  | .empty => pack (.sub .empty)
  | .node a x b =>
    pack (.sub (.node a x b)) ++ pack (.one x) ++ leaf x ++
      inventory pack leaf a ++ inventory pack leaf b

def innerPack (prev : Catalog) (rows : List Entry) (z : Piece) : Tables :=
  let ys := pieceRows (bins tag rows) z
  prev ys ++ prev (peel ys)
def innerLeaf (next : Catalog) (rows : List Entry) (i : Item) : Tables :=
  if i.1 = 0 then [] else next (peel (contentsOf (bins tag rows) i.1))
def innerTable (prev next : Catalog) (rows : List Entry) : Tables :=
  inventory (innerPack prev rows) (innerLeaf next rows) (routeTree (bins tag rows))

def sidePack (edit : Bool) (prev : Catalog) (db : List Entry) (z : Piece) : Tables :=
  let ys := pieceRows (groups db) z
  prev (expand edit (ref db) ys) ++ prev ys

def branchLeaf (prev next : Catalog) (db : List Entry) (i : Item) : Tables :=
  let ys := dropRows i.1 (contentsOf (groups db) i.1)
  if i.1 = (ref db).length then innerTable prev next ys else next ys

def treeTable (edit : Bool) (prev next : Catalog) (db : List Entry) : Tables :=
  inventory (sidePack edit prev db) (branchLeaf prev next db) (routeTree (groups db))

def catalogStep (edit : Bool) (prev next : Catalog) (db : List Entry) : Tables :=
  terminal (groups db) :: treeTable edit prev next db

def tableWalk (edit : Bool) (prev : Catalog) : ℕ → Catalog
  | 0,_ => []
  | f+1,db => if db = [] then [] else catalogStep edit prev (tableWalk edit prev f) db

def tables (edit : Bool) : ℕ → Catalog
  | 0,db => if db = [] then [] else [zeroLabD db]
  | k+1,db => tableWalk edit (tables edit k) (depth db.length) db

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

def locate (labels : List ℕ) : Tables → ℕ
  | [] => 0
  | l::ls => if labels = l then 0 else l.length + locate labels ls

def emit (tabs : Tables) (t : Trace) :=
  t.out.flatMap fun b => shiftBy (locate b.1 tabs) b.2

def labels (edit : Bool) (k : ℕ) (db : List Entry) := (tables edit k db).flatten

def intervalsFor (edit : Bool) (k : ℕ) (p : Word) (db : List Entry) :=
  emit (tables edit k db) (query edit k (p,db))

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

def units (w : ℕ → ℕ) (db : List Entry) : ℕ := ((db.map Prod.fst).map w).sum
def space (w : ℕ → ℕ) (ts : Tables) : ℕ := (ts.flatten.map w).sum
def load (w : ℕ → ℕ) (bs : List Bucket) (xs : List Item) := units w (grouped bs xs)

def spaceBound (a k : ℕ) (w : ℕ → ℕ) (prev : Catalog) : Prop :=
  ∀ db, space w (prev db) ≤ s3b_bud a (depth db.length) k * units w db

def packBound (a k : ℕ) (w : ℕ → ℕ) (bs : List Bucket) (pack : Piece → Tables) :=
  ∀ (z : Piece) (d : ℕ), (∀ i ∈ members z, i ∈ weights bs) → mass (members z) < 2^d →
    space w (pack z) ≤ (4 * s3b_bud a (d+2) k) * load w bs (members z)

def leafBound (a k : ℕ) (w : ℕ → ℕ) (bs : List Bucket) (leaf : Item → Tables) :=
  ∀ i ∈ weights bs, space w (leaf i) ≤ s3b_bud a (depth i.2) (k+1) * load w bs [i]

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
def overflow (a f k : ℕ) := s3b_bud a f (k+1) + 8 * s3b_bud a (f+2) k

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

def pivotOK (a k R : ℕ) (w : ℕ → ℕ) (bs : List Bucket) (leaf : Item → Tables) (i : Item) :=
  let d := depth (mass (weights bs))
  let x := load w bs [i]
  space w (leaf i) ≤ s3b_bud a (depth i.2) (k+1)*x ∧
    space w (leaf i) + (8+R)*s3b_bud a (d+2) k*x ≤ s3b_bud a d (k+1)*x

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles

end DynApproxIdx.Main.StaticErrataOracleIndex.Fast


