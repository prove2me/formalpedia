-- Prove2me | Definitions.hex_bd.hex_e3.Def_DynApproxIdx_Main_StaticErrataLayer
-- name    : DynApproxIdx_Main_StaticErrataLayer
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T08:41:17.381274+00:00
-- url     : https://prove2.me/theorems/bde3c25d-e4e5-52d4-b5e6-b9b98e5ecb40
-- title:
--   Terminal counts for the first static errata layer
-- statement:
--   The dictionary is grouped by divergence depth from a fixed reference. The raw program must realize terminal multiplicities given by weighted routing, correcting the earlier divergence, and equal-depth recursion. At budget zero the response is exact prefix search. The oracle machine, encoding, time and heap contracts are unchanged.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_33.hex_db.Def_DynApproxIdx_Main_StaticErrataOracleIndex
import Definitions.hex_12.hex_2e.Def_DynApproxIdx_Main_StaticErrataBuckets

namespace DynApproxIdx.Main.HammingDispatch
open ErrataDivergence

/-- Successful Hamming branches per dictionary occurrence. -/
def hits : ℕ → Word → Word → ℕ
  | _,[],_ => 1
  | _,_::_,[] => 0
  | k,x::xs,y::ys => if x=y then hits k xs ys else match k with
    | 0 => 0
    | k+1 => hits k xs ys
termination_by _ p _ => p.length

/-- Only substitutions are allowed, so exhausted strings have no corrected copy. -/
def corrected (r w : Word) : List Word :=
  let d := lcp r w
  match r.drop d,w.drop d with
  | x::_,_::ws => [w.take d ++ x::ws]
  | _,_ => []

def tiedHits (k : ℕ) (ps ss : Word) : ℕ :=
  match ps,ss with
  | [],_ => 1
  | _::_,[] => 0
  | x::p,y::s => if x=y then hits (k+1) p s else hits k p s

def route (k : ℕ) (r p s : Word) : ℕ :=
  let dp := lcp r p
  let ds := lcp r s
  if ds < dp then ((corrected r s).map (hits k p)).sum
  else if dp < ds then
    if dp = p.length then 1 else ((corrected r p).map (fun q => hits k q s)).sum
  else tiedHits k (p.drop dp) (s.drop ds)
end DynApproxIdx.Main.HammingDispatch

namespace DynApproxIdx.Main.StaticErrataOracleIndex
open DynBrooks ErrataDivergence ErrataBuckets GreedyPrefix PairedStaticRectangles PairedResources
/-- Per-row multiplicity predicted by the first static decomposition, with exact search at budget 0. -/
def branches (edit : Bool) (r p s : Word) : ℕ → ℕ
  | 0 => if edit then reports 0 p s else HammingDispatch.hits 0 p s
  | k+1 => if edit then dispatch k r p s else HammingDispatch.route k r p s

/-- Count labels after summing all dispatch branches for a dictionary row. -/
def countRows (f : ℕ → ℕ) (id : ℕ) (db : Dictionary) :=
  (db.map fun row => if row.1 = id then f row.2 else 0).sum

/-- A static catalog stores the depth partition for one reference path. -/
def entries (corpus : Corpus) (db : Dictionary) : List Entry :=
  db.map fun row => (row.1,wordAt corpus row.2)

def catalog (r : Word) (corpus : Corpus) (db : Dictionary) :=
  bins (fun e => lcp r e.2) (entries corpus db)

/-- Responses on the three types of child subproblem. -/
def beforeQuery (edit : Bool) (k : ℕ) (r p s : Word) :=
  if edit then ((copies r s).map (reports k p)).sum
  else ((HammingDispatch.corrected r s).map (HammingDispatch.hits k p)).sum

def afterQuery (edit : Bool) (k : ℕ) (r p s : Word) :=
  if lcp r p = p.length then 1
  else if edit then ((patterns r p).map (fun q => reports k q s)).sum
  else ((HammingDispatch.corrected r p).map (fun q => HammingDispatch.hits k q s)).sum

def atQuery (edit : Bool) (k : ℕ) (r p s : Word) :=
  if edit then tied k (p.drop (lcp r p)) (s.drop (lcp r p))
  else HammingDispatch.tiedHits k (p.drop (lcp r p)) (s.drop (lcp r p))

def tally (id : ℕ) (f : Word → ℕ) (xs : List Entry) :=
  (xs.map fun row => if row.1 = id then f row.2 else 0).sum

/-- Query one layer. The two outside sets consist of entire weighted groups.
The middle group is passed to the equal-depth search. -/
def layer (edit : Bool) (k : ℕ) (r p : Word) (bs : List Bucket) (id : ℕ) : ℕ :=
  let g := ErrataBuckets.splitAt bs (lcp r p)
  let payload := fun parts : List GroupRouting.Piece => parts.flatMap fun part =>
    grouped bs (GroupRouting.members part)
  let equal := g.equal.toList.flatMap fun item => contentsOf bs item.1
  tally id (beforeQuery edit k r p) (payload g.lower) +
  tally id (atQuery edit k r p) equal +
  tally id (afterQuery edit k r p) (payload g.upper)


/-- Representation invariant for one query. The interval output must realize the
number of visits to each label in the static decomposition. -/
def LayerOutput (edit : Bool) (k : ℕ) (r p : Word) (corpus : Corpus) (db : Dictionary)
    (labels : List ℕ) (ranges : List Interval) : Prop :=
  (∀ q ∈ ranges, q.1 ≤ q.2 ∧ q.2 < labels.length) ∧
  ∀ id, (selected ranges (terminalRanks labels id)).length =
    match k with
    | 0 => countRows (fun i => branches edit r p (wordAt corpus i) 0) id db
    | j+1 => layer edit j r p (catalog r corpus db) id

def LayerQuery (r : Word) (P : OracleProgram) (corpus : Corpus) (db : Dictionary) (k : ℕ) (edit : Bool)
    {w : ℕ} (ready : Config w) (S B : ℝ) : Prop :=
  ∀ h < corpus.size, ∀ x : Config w, x.pc = ready.pc → x.input = [] →
    (∀ j ≥ 128, x.mem j = ready.mem j) →
    let start := feed x [h]
    ∃ t ranges, CompletesAt P corpus start t ∧ (t : ℝ) ≤ B ∧ (ranges.length : ℝ) ≤ B ∧
      (∀ j ≤ t, LeReal (usedCells (run P corpus start j)) S) ∧
      let y := run P corpus start t
      y.pc = ready.pc ∧ y.output = x.output ++ encode ranges ∧
      (∀ j ≥ 128, y.mem j = ready.mem j) ∧
      LayerOutput edit k r (wordAt corpus h) corpus db (terminalTable ready) ranges

/-- Uniform static construction and repeated queries on the resulting
readonly heap, with actual oracle-machine step and occupied-cell bounds. -/
def LayerProgram (P : OracleProgram) (c A : ℝ) (e d : ℕ) : Prop :=
  1 ≤ c ∧ 0 < A ∧ 1 ≤ d ∧
  ∀ (N alphabet k : ℕ) (edit : Bool) (corpus : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N alphabet corpus db →
    ∀ w : ℕ, d * Nat.clog 2 (N+alphabet+3) ≤ w →
    let L := Real.logb 2 N
    let B := A * F c L k * L^e
    let S := (db.length+1 : ℕ) * B
    let init := initConfig w (buildInput N k edit db)
    ∃ t, CompletesAt P corpus init t ∧ (t : ℝ) ≤ S ∧
      (∀ j ≤ t, LeReal (usedCells (run P corpus init j)) S) ∧
      let ready := run P corpus init t
      ready.output = [] ∧
      (∀ id ∈ terminalTable ready, ∃ h, (id,h) ∈ db) ∧
      (∀ id, ((terminalRanks (terminalTable ready) id).length : ℝ) ≤ B) ∧
      ∃ r : Word, LayerQuery r P corpus db k edit ready S B

end DynApproxIdx.Main.StaticErrataOracleIndex


