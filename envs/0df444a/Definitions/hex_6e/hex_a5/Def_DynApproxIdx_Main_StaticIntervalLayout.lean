-- Prove2me | Definitions.hex_6e.hex_a5.Def_DynApproxIdx_Main_StaticIntervalLayout
-- name    : DynApproxIdx_Main_StaticIntervalLayout
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T09:28:49.167787+00:00
-- url     : https://prove2.me/theorems/6ea58f48-d6d6-5ad2-bcfa-054f507a09a5
-- title:
--   Static errata interval layout and next-letter routing
-- statement:
--   Recursive query-independent labels, weighted child layouts, zero-budget sorted rows, equal-depth emission and terminal next-letter routing for both metrics.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_bd.hex_e3.Def_DynApproxIdx_Main_StaticErrataLayer
set_option autoImplicit false
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.GreedyPrefix

namespace Hamming

open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.HammingDispatch
open DynApproxIdx.Main PMEdits.Main HammingSumset729.Approximation

end Hamming
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence PairedStaticRectangles PairedResources GreedyPrefix

def GreedyLaw : Prop := ∀ (k : ℕ) (p s : List ℕ),
    (0 < reports k p s ↔ ∃ t ≤ s.length, PMEdits.Main.ed p (s.take t) ≤ k) ∧
    reports k p s ≤ 3^k ∧ 2*calls k p s + 1 ≤ 3^(k+1)

end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence ErrataBuckets GreedyPrefix PairedStaticRectangles

def BucketLaw : Prop := ∀ (tag : Entry → ℕ) (db : List Entry) (key : ℕ),
    let bs := bins tag db
    let g := ErrataBuckets.splitAt bs key
    let payload := fun parts : List GroupRouting.Piece => parts.flatMap fun part =>
      grouped bs (GroupRouting.members part)
    let equal := g.equal.toList.flatMap fun item => contentsOf bs item.1
    (payload g.lower).Perm (db.filter fun entry => decide (tag entry < key)) ∧
    equal.Perm (db.filter fun entry => decide (tag entry = key)) ∧
    (payload g.upper).Perm (db.filter fun entry => decide (key < tag entry)) ∧
    g.steps ≤ Nat.log 2 db.length+1 ∧ g.lower.length+g.upper.length ≤ 2*g.steps

end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting

def score (edit : Bool) (k : ℕ) (p s : Word) :=
  if edit then reports k p s else HammingDispatch.hits k p s

def dc (edit : Bool) (r s : Word) :=
  if edit then copies r s else HammingDispatch.corrected r s
def pc (edit : Bool) (r p : Word) :=
  if edit then patterns r p else HammingDispatch.corrected r p

def expand (edit : Bool) (r : Word) (xs : List Entry) :=
  xs.flatMap fun x => (dc edit r x.2).map fun t => (x.1,t)

abbrev State := Word × List Entry
def children (edit : Bool) (r p : Word) (bs : List Bucket) (g : Route) : List State :=
  g.lower.map (fun t => (p,expand edit r (grouped bs (members t)))) ++
    if lcp r p = p.length then [] else
      g.upper.flatMap fun t => (pc edit r p).map fun v => (v,grouped bs (members t))

def direct (edit : Bool) (k id : ℕ) (r p : Word) (bs : List Bucket) (g : Route) :=
  tally id (atQuery edit k r p) (g.equal.toList.flatMap fun i => contentsOf bs i.1) +
    if lcp r p = p.length then
      tally id (fun _ => 1) (g.upper.flatMap fun t => grouped bs (members t)) else 0

def search (edit : Bool) (id : ℕ) : ℕ → Word → List Entry → ℕ
  | 0,p,xs => tally id (score edit 0 p) xs
  | k+1,p,xs =>
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    direct edit k id r p bs g +
      ((children edit r p bs g).map (fun z => search edit id k z.1 z.2)).sum

end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting

end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataBuckets ErrataDivergence GroupRouting

def routeWork (edit : Bool) : ℕ → Word → List Entry → ℕ
  | 0,_,_ => 1
  | k+1,p,xs =>
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    g.steps + ((children edit r p bs g).map fun z => routeWork edit k z.1 z.2).sum

end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence PairedStaticRectangles

end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting

end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting

def payload (ps : List Piece) := ps.flatMap members

end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.ErrataBuckets
open WeightedGroups GroupRouting

def good (tag : Entry → ℕ) (bs : List Bucket) :=
  bs.Pairwise (fun a b => a.1 < b.1) ∧
  ∀ b ∈ bs, b.2 ≠ [] ∧ ∀ x ∈ b.2, tag x = b.1

end DynApproxIdx.Main.ErrataBuckets

namespace DynApproxIdx.Main.StaticRank
open WeightedGroups GroupRouting ErrataBuckets PairedStaticRectangles StaticErrataOracleIndex

end DynApproxIdx.Main.StaticRank
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting

def budget (d k : ℕ) := 7^k * (d+3*k).choose k

def charges (lo hi : Piece → ℕ) (g : Route) :=
  g.steps + (g.lower.map lo).sum + (g.upper.map hi).sum

end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open WeightedGroups GroupRouting ErrataBuckets ErrataDivergence

end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.WeightedGroups

end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open WeightedGroups ErrataBuckets ErrataDivergence

end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticRank
open GroupRouting WeightedGroups

inductive Ranked
  | empty
  | node (left : Ranked) (leftCount : ℕ) (pivot : Item) (right : Ranked)

def annotate : Tree → Ranked
  | .empty => .empty
  | .node a t b => .node (annotate a) (mass (contents a)) t (annotate b)

structure Window where
  start : ℕ
  count : ℕ
  steps : ℕ

def seek (q : ℕ) : Ranked → Window
  | .empty => ⟨0,0,0⟩
  | .node a n t b =>
    if q < t.1 then
      let u := seek q a
      ⟨u.start,u.count,u.steps+1⟩
    else if t.1 < q then
      let u := seek q b
      ⟨n+t.2+u.start,u.count,u.steps+1⟩
    else ⟨n,t.2,1⟩

end DynApproxIdx.Main.StaticRank

namespace DynApproxIdx.Main.StaticRank
open PairedStaticRectangles StaticErrataOracleIndex

def intervals (start count : ℕ) : List Interval :=
  if count = 0 then [] else [(start,start+count-1)]

end DynApproxIdx.Main.StaticRank

namespace DynApproxIdx.Main.StaticRank
open WeightedGroups GroupRouting ErrataBuckets PairedStaticRectangles StaticErrataOracleIndex

def index (bs : List Bucket) :=
  annotate (build (Nat.log 2 (mass (weights bs))+1) (weights bs))

def terminal (bs : List Bucket) := (bs.flatMap Prod.snd).map Prod.fst

end DynApproxIdx.Main.StaticRank

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix

def tails (c : ℕ) (ys : List Entry) : List Entry :=
  ys.filterMap fun e => match e.2 with
    | [] => none
    | z::zs => if z = c then some (e.1,zs) else none

def withHead (c : ℕ) (ys : List Entry) : List Entry :=
  ys.filter fun e => e.2.head? = some c

def emptyRows (ys : List Entry) : List Entry := ys.filter fun e => e.2.isEmpty

def Alpha (L : List ℕ) (ys : List Entry) : Prop := ∀ e ∈ ys, ∀ a ∈ e.2, a ∈ L

def tailFn (c : ℕ) (f : Word → ℕ) : Word → ℕ
  | [] => 0
  | z::zs => if z = c then f zs else 0

def headFn (c : ℕ) (f : Word → ℕ) (w : Word) : ℕ := if w.head? = some c then f w else 0

def dropRows (d : ℕ) (ys : List Entry) : List Entry := ys.map fun e => (e.1, e.2.drop d)

def alphabetOf (ys : List Entry) : List ℕ := (ys.flatMap fun e => e.2).dedup

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix

def zeroLevel (id : ℕ) : Word → List Entry → ℕ
  | [], ys => tally id (fun _ => 1) ys
  | x::xs, ys => zeroLevel id xs (tails x ys)

def stepLevel (id : ℕ) (L : List ℕ) (k : ℕ) (prev : Word → List Entry → ℕ) :
    Word → List Entry → ℕ
  | [], ys => tally id (fun _ => 1) ys
  | x::xs, ys =>
    stepLevel id L k prev xs (tails x ys) +
    tally id (fun _ => reports k xs []) (emptyRows ys) +
    ((L.filter fun y => y ≠ x).map fun y =>
      prev xs (withHead y ys) + prev (x::xs) (tails y ys) + prev xs (tails y ys)).sum

def gr (id : ℕ) (L : List ℕ) : ℕ → Word → List Entry → ℕ
  | 0 => zeroLevel id
  | k+1 => stepLevel id L k (gr id L k)

def misRow (k x : ℕ) (xs : Word) (y : ℕ) : Word → ℕ
  | [] => 0
  | z::zs => if z = y then reports k xs (z::zs) + reports k (x::xs) zs + reports k xs zs else 0

def grH (id : ℕ) (L : List ℕ) : Word → ℕ → List Entry → ℕ
  | [], _, ys => tally id (fun _ => 1) ys
  | x::xs, 0, ys => grH id L xs 0 (tails x ys)
  | x::xs, k+1, ys => grH id L xs (k+1) (tails x ys) +
      ((L.filter fun y => y ≠ x).map fun y => grH id L xs k (tails y ys)).sum

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting

def eqCountE (k id : ℕ) (r p : Word) (E : List Entry) : ℕ :=
  gr id (alphabetOf (dropRows (lcp r p) E)) (k+1) (p.drop (lcp r p)) (dropRows (lcp r p) E)

def eqCountH (k id : ℕ) (r p : Word) (E : List Entry) : ℕ :=
  grH id (alphabetOf (dropRows (lcp r p) E)) (p.drop (lcp r p)) (k+1) (dropRows (lcp r p) E)

def eqCount (edit : Bool) (k id : ℕ) (r p : Word) (E : List Entry) : ℕ :=
  if edit then eqCountE k id r p E else eqCountH k id r p E

def direct2 (edit : Bool) (k id : ℕ) (r p : Word) (bs : List Bucket) (g : Route) :=
  eqCount edit k id r p (g.equal.toList.flatMap fun i => contentsOf bs i.1) +
    if lcp r p = p.length then
      tally id (fun _ => 1) (g.upper.flatMap fun t => grouped bs (members t)) else 0

def search2 (edit : Bool) (id : ℕ) : ℕ → Word → List Entry → ℕ
  | 0,p,xs => tally id (score edit 0 p) xs
  | k+1,p,xs =>
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    direct2 edit k id r p bs g +
      ((children edit r p bs g).map (fun z => search2 edit id k z.1 z.2)).sum

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix

def zeroWork : Word → ℕ
  | [] => 1
  | _::xs => 1 + zeroWork xs

def stepWork (L : List ℕ) (prev : Word → ℕ) : Word → ℕ
  | [] => 1
  | x::xs => 1 + stepWork L prev xs +
      ((L.filter fun y => y ≠ x).map fun _ => 1 + prev xs + prev (x::xs) + prev xs).sum

def grWork (L : List ℕ) : ℕ → Word → ℕ
  | 0 => zeroWork
  | k+1 => stepWork L (grWork L k)

def Wstep (σ : ℕ) (prev : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => 1 + Wstep σ prev m + σ * (1 + prev m + prev (m+1) + prev m)

def W (σ : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun m => m+1
  | k+1 => Wstep σ (W σ k)

def grHWork (L : List ℕ) : Word → ℕ → ℕ
  | [], _ => 1
  | _::xs, 0 => 1 + grHWork L xs 0
  | x::xs, k+1 => 1 + grHWork L xs (k+1) +
      ((L.filter fun y => y ≠ x).map fun _ => 1 + grHWork L xs k).sum

def WH (σ : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, m+1 => 1 + WH σ 0 m
  | k+1, m+1 => 1 + WH σ (k+1) m + σ * (1 + WH σ k m)

def eqWork (edit : Bool) (k : ℕ) (r p : Word) (E : List Entry) : ℕ :=
  if edit then grWork (alphabetOf (dropRows (lcp r p) E)) (k+1) (p.drop (lcp r p))
  else grHWork (alphabetOf (dropRows (lcp r p) E)) (p.drop (lcp r p)) (k+1)

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix

abbrev Leaf := ℕ × List Entry

def leafSum (id : ℕ) (lv : List Leaf) : ℕ :=
  (lv.map fun z => z.1 * tally id (fun _ => 1) z.2).sum

def zeroLeaves : Word → List Entry → List Leaf
  | [], ys => [(1, ys)]
  | x::xs, ys => zeroLeaves xs (tails x ys)

def stepLeaves (L : List ℕ) (k : ℕ) (prev : Word → List Entry → List Leaf) :
    Word → List Entry → List Leaf
  | [], ys => [(1, ys)]
  | x::xs, ys =>
    stepLeaves L k prev xs (tails x ys) ++ [(reports k xs [], emptyRows ys)] ++
    (L.filter fun y => y ≠ x).flatMap fun y =>
      prev xs (withHead y ys) ++ prev (x::xs) (tails y ys) ++ prev xs (tails y ys)

def grLeaves (L : List ℕ) : ℕ → Word → List Entry → List Leaf
  | 0 => zeroLeaves
  | k+1 => stepLeaves L k (grLeaves L k)

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2
open PairedStaticRectangles WeightedGroups GroupRouting

def shiftBy (o : ℕ) (rs : List Interval) : List Interval :=
  rs.map fun q => (o + q.1, o + q.2)

def cnt (rs : List Interval) (labels : List ℕ) (id : ℕ) : ℕ :=
  (selected rs (terminalRanks labels id)).length

structure Kids where
  lo : List Item → List ℕ
  up : List Item → List ℕ
  loE : List Item → List Interval
  upE : List Item → List Interval

def Kids.blk (K : Kids) (xs : List Item) : List ℕ := K.lo xs ++ K.up xs

def region (K : Kids) : Tree → List ℕ
  | .empty => []
  | .node a t b =>
    K.blk [t] ++ K.blk (contents a) ++ K.blk (contents b) ++ region K a ++ region K b

def emitRoute (K : Kids) (q : ℕ) : Tree → List Interval
  | .empty => []
  | .node a t b =>
    if q < t.1 then
      shiftBy (K.blk [t] ++ K.blk (contents a) ++ K.blk (contents b)).length (emitRoute K q a) ++
      shiftBy (K.lo [t]).length (K.upE [t]) ++
      shiftBy (K.blk [t] ++ K.blk (contents a) ++ K.lo (contents b)).length (K.upE (contents b))
    else if t.1 < q then
      shiftBy (K.blk [t]).length (K.loE (contents a)) ++
      shiftBy 0 (K.loE [t]) ++
      shiftBy (K.blk [t] ++ K.blk (contents a) ++ K.blk (contents b) ++ region K a).length
        (emitRoute K q b)
    else
      shiftBy (K.blk [t]).length (K.loE (contents a)) ++
      shiftBy (K.blk [t] ++ K.blk (contents a) ++ K.lo (contents b)).length (K.upE (contents b))

structure KidsSpec (K : Kids) (id : ℕ) (lo up : List Item → ℕ) : Prop where
  loValid : ∀ xs, ∀ q ∈ K.loE xs, q.1 ≤ q.2 ∧ q.2 < (K.lo xs).length
  upValid : ∀ xs, ∀ q ∈ K.upE xs, q.1 ≤ q.2 ∧ q.2 < (K.up xs).length
  loCnt : ∀ xs, cnt (K.loE xs) (K.lo xs) id = lo xs
  upCnt : ∀ xs, cnt (K.upE xs) (K.up xs) id = up xs

end DynApproxIdx.Main.StaticErrataOracleIndex.S2

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting WeightedGroups PairedStaticRectangles

def loCount (edit : Bool) (k id : ℕ) (r p : Word) (bs : List Bucket) (xs : List Item) : ℕ :=
  search edit id k p (expand edit r (grouped bs xs))

def upCount (edit : Bool) (k id : ℕ) (r p : Word) (bs : List Bucket) (xs : List Item) : ℕ :=
  if lcp r p = p.length then 0
  else ((pc edit r p).map fun v => search edit id k v (grouped bs xs)).sum

end DynApproxIdx.Main.StaticErrataOracleIndex.S2

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting WeightedGroups
  PairedStaticRectangles StaticRank

structure Hooks where
  zeroLab : List Entry → List ℕ
  zeroEmit : Word → List Entry → List Interval
  eqLab : ℕ → Word → List Entry → List ℕ
  eqEmit : ℕ → Word → Word → List Entry → List Interval

def ZeroSpec (edit : Bool) (H : Hooks) : Prop :=
  ∀ (p : Word) (xs : List Entry),
    (∀ q ∈ H.zeroEmit p xs, q.1 ≤ q.2 ∧ q.2 < (H.zeroLab xs).length) ∧
    ∀ id, cnt (H.zeroEmit p xs) (H.zeroLab xs) id = tally id (score edit 0 p) xs

def EqualDepthSpec (edit : Bool) (H : Hooks) : Prop :=
  ∀ (k : ℕ) (p : Word) (xs : List Entry),
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    (∀ q ∈ H.eqEmit k r p xs, q.1 ≤ q.2 ∧ q.2 < (H.eqLab k r xs).length) ∧
    ∀ id, cnt (H.eqEmit k r p xs) (H.eqLab k r xs) id =
      tally id (atQuery edit k r p) (g.equal.toList.flatMap fun i => contentsOf bs i.1)

def kidsOf (edit : Bool) (prevL : List Entry → List ℕ)
    (prevE : Word → List Entry → List Interval) (r p : Word) (bs : List Bucket) : Kids where
  lo ys := prevL (expand edit r (grouped bs ys))
  up ys := prevL (grouped bs ys)
  loE ys := prevE p (expand edit r (grouped bs ys))
  upE ys := if lcp r p = p.length then []
    else (pc edit r p).flatMap fun v => prevE v (grouped bs ys)

def routeTree (bs : List Bucket) : Tree :=
  build (Nat.log 2 (mass (weights bs)) + 1) (weights bs)

def labelsCore (edit : Bool) (H : Hooks) (prevL : List Entry → List ℕ) (k : ℕ)
    (xs : List Entry) (r : Word) (bs : List Bucket) : List ℕ :=
  terminal bs ++ H.eqLab k r xs ++
    region (kidsOf edit prevL (fun _ _ => []) r [] bs) (routeTree bs)

def emitCore (edit : Bool) (H : Hooks) (prevL : List Entry → List ℕ)
    (prevE : Word → List Entry → List Interval) (k : ℕ) (p : Word) (xs : List Entry)
    (r : Word) (bs : List Bucket) : List Interval :=
  (if lcp r p = p.length then
      intervals ((seek (lcp r p) (index bs)).start + (seek (lcp r p) (index bs)).count)
        (xs.length - ((seek (lcp r p) (index bs)).start + (seek (lcp r p) (index bs)).count))
    else []) ++
  shiftBy (terminal bs).length (H.eqEmit k r p xs) ++
  shiftBy (terminal bs ++ H.eqLab k r xs).length
    (emitRoute (kidsOf edit prevL prevE r p bs) (lcp r p) (routeTree bs))

def labelsK (edit : Bool) (H : Hooks) : ℕ → List Entry → List ℕ
  | 0 => H.zeroLab
  | k + 1 => fun xs =>
      labelsCore edit H (labelsK edit H k) k xs (MajorityReference.heavy (xs.map Prod.snd))
        (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs)

def emitK (edit : Bool) (H : Hooks) : ℕ → Word → List Entry → List Interval
  | 0 => H.zeroEmit
  | k + 1 => fun p xs =>
      emitCore edit H (labelsK edit H k) (emitK edit H k) k p xs
        (MajorityReference.heavy (xs.map Prod.snd))
        (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs)

def emitWork (edit : Bool) (Ceq Cz : ℕ) : ℕ → Word → List Entry → ℕ
  | 0, _, _ => Cz
  | k + 1, p, xs =>
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    (1 + Ceq) + ((children edit r p bs g).map fun z => emitWork edit Ceq Cz k z.1 z.2).sum

end DynApproxIdx.Main.StaticErrataOracleIndex.S2

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataDivergence

def lexLe : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => if a < b then true else if a = b then lexLe s t else false

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataDivergence

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.S2

def isPre : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => decide (a = b) && isPre p s

def cls (p s : Word) : ℕ := if isPre p s then 1 else if lexLe s p then 0 else 2

def fBlk (f : Entry → ℕ) (c : ℕ) (L : List Entry) : List Entry :=
  L.filter fun e => decide (f e = c)

def clsBlk (p : Word) (c : ℕ) (L : List Entry) : List Entry := fBlk (fun e => cls p e.2) c L

def sortRows (xs : List Entry) : List Entry := xs.mergeSort fun a b => lexLe a.2 b.2

def zeroLabD (xs : List Entry) : List ℕ := (sortRows xs).map Prod.fst

def zeroEmitD (p : Word) (xs : List Entry) : List Interval :=
  intervals (clsBlk p 0 (sortRows xs)).length (clsBlk p 1 (sortRows xs)).length

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence PairedStaticRectangles StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.S2

def eqCls (π s : Word) : ℕ := if lexLe s π then (if lexLe π s then 1 else 0) else 2

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence PairedStaticRectangles GroupRouting
open DynApproxIdx.Main.StaticErrataOracleIndex.S2

def EqLayoutSpec (edit : Bool) (H : Hooks) : Prop :=
  ∀ (k : ℕ) (p : Word) (xs : List Entry),
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    (∀ q ∈ H.eqEmit k r p xs, q.1 ≤ q.2 ∧ q.2 < (H.eqLab k r xs).length) ∧
    ∀ id, cnt (H.eqEmit k r p xs) (H.eqLab k r xs) id =
      EqualDepth.eqCount edit k id r p (g.equal.toList.flatMap fun i => contentsOf bs i.1)

def EqLeafSpec (H : Hooks) : Prop :=
  ∀ (k : ℕ) (p : Word) (xs : List Entry),
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    let E := g.equal.toList.flatMap fun i => contentsOf bs i.1
    (∀ q ∈ H.eqEmit k r p xs, q.1 ≤ q.2 ∧ q.2 < (H.eqLab k r xs).length) ∧
    ∀ id, cnt (H.eqEmit k r p xs) (H.eqLab k r xs) id =
      EqualDepth.leafSum id
        (EqualDepth.grLeaves (EqualDepth.alphabetOf (EqualDepth.dropRows (lcp r p) E)) (k + 1)
          (p.drop (lcp r p)) (EqualDepth.dropRows (lcp r p) E))

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles

def Short (n : ℕ) (ys : List Entry) : Prop := ∀ e ∈ ys, e.2.length ≤ n

def layL (L : List ℕ) : ℕ → List Entry → List ℕ
  | 0, ys => (emptyRows ys).map Prod.fst
  | n+1, ys => (emptyRows ys).map Prod.fst ++ L.flatMap fun c => layL L n (tails c ys)

def Blk (T : List ℕ) (s : ℕ) (G : List ℕ) : Prop := ∃ pre post, T = pre ++ G ++ post ∧ pre.length = s

def starts (L0 : List ℕ) (n : ℕ) (ys : List Entry) : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | c::L, off => (c, off) :: starts L0 n ys L (off + (layL L0 n (tails c ys)).length)

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles

def blockIv (s m : ℕ) : List Interval := if m = 0 then [] else [(s, s+m-1)]

def zeroEm (L : List ℕ) : Word → ℕ → ℕ → List Entry → List Interval
  | [], n, s, ys => blockIv s (layL L n ys).length
  | _::_, 0, _, _ => []
  | x::xs, n+1, s, ys =>
      ((starts L n ys L (s + (emptyRows ys).length)).filter fun z => z.1 = x).flatMap fun z =>
        zeroEm L xs n z.2 (tails z.1 ys)

def stepEm (L : List ℕ) (k : ℕ) (prev : Word → ℕ → ℕ → List Entry → List Interval) :
    Word → ℕ → ℕ → List Entry → List Interval
  | [], n, s, ys => blockIv s (layL L n ys).length
  | _::xs, 0, s, ys => if xs.length ≤ k then blockIv s (emptyRows ys).length else []
  | x::xs, n+1, s, ys =>
      (starts L n ys L (s + (emptyRows ys).length)).flatMap (fun z =>
        if z.1 = x then stepEm L k prev xs n z.2 (tails z.1 ys)
        else prev xs (n+1) z.2 (withHead z.1 ys) ++ prev (x::xs) n z.2 (tails z.1 ys) ++
          prev xs n z.2 (tails z.1 ys)) ++
      (if xs.length ≤ k then blockIv s (emptyRows ys).length else [])

def grEm (L : List ℕ) : ℕ → Word → ℕ → ℕ → List Entry → List Interval
  | 0 => zeroEm L
  | k+1 => stepEm L k (grEm L k)

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles

def Vstep (id : ℕ) (L : List ℕ) (k x : ℕ) (xs : Word) (ys : List Entry) (c : ℕ) : ℕ :=
  if c = x then gr id L (k+1) xs (tails c ys) else
    gr id L k xs (withHead c ys) + gr id L k (x::xs) (tails c ys) + gr id L k xs (tails c ys)

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles

def hEm (L : List ℕ) : Word → ℕ → ℕ → ℕ → List Entry → List Interval
  | [], _, n, s, ys => blockIv s (layL L n ys).length
  | _::_, _, 0, _, _ => []
  | x::xs, 0, n+1, s, ys =>
      ((starts L n ys L (s + (emptyRows ys).length)).filter fun z => z.1 = x).flatMap fun z =>
        hEm L xs 0 n z.2 (tails z.1 ys)
  | x::xs, k+1, n+1, s, ys =>
      (starts L n ys L (s + (emptyRows ys).length)).flatMap fun z =>
        if z.1 = x then hEm L xs (k+1) n z.2 (tails z.1 ys) else hEm L xs k n z.2 (tails z.1 ys)

def VstepH (id : ℕ) (L : List ℕ) (k x : ℕ) (xs : Word) (ys : List Entry) (c : ℕ) : ℕ :=
  if c = x then grH id L xs (k+1) (tails c ys) else grH id L xs k (tails c ys)

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles GroupRouting

def fuelOf (ys : List Entry) : ℕ := (ys.map fun e => e.2.length).sum

def bucketLab (b : Bucket) : List ℕ :=
  layL (alphabetOf (dropRows b.1 b.2)) (fuelOf (dropRows b.1 b.2)) (dropRows b.1 b.2)

def bstarts : List Bucket → ℕ → List (Bucket × ℕ)
  | [], _ => []
  | b::bs, off => (b, off) :: bstarts bs (off + (bucketLab b).length)

def bucketEm (edit : Bool) (k : ℕ) (r p : Word) (off : ℕ) (rows : List Entry) : List Interval :=
  let Y := dropRows (lcp r p) rows
  if edit then grEm (alphabetOf Y) (k+1) (p.drop (lcp r p)) (fuelOf Y) off Y
  else hEm (alphabetOf Y) (p.drop (lcp r p)) (k+1) (fuelOf Y) off Y

def eqLabS1 (_k : ℕ) (r : Word) (xs : List Entry) : List ℕ :=
  (bins (fun x => lcp r x.2) xs).flatMap bucketLab

def eqEmitS1 (edit : Bool) (k : ℕ) (r p : Word) (xs : List Entry) : List Interval :=
  ((bstarts (bins (fun x => lcp r x.2) xs) 0).flatMap fun z =>
    if z.1.1 = lcp r p then bucketEm edit k r p z.2 z.1.2 else [])

def EqRowsLaw (r p : Word) (xs : List Entry) : Prop :=
  let bs := bins (fun x => lcp r x.2) xs
  (ErrataBuckets.splitAt bs (lcp r p)).equal.toList.flatMap (fun i => contentsOf bs i.1) =
    contentsOf bs (lcp r p)

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix

def grHLeaves (L : List ℕ) : Word → ℕ → List Entry → List Leaf
  | [], _, ys => [(1, ys)]
  | x::xs, 0, ys => grHLeaves L xs 0 (tails x ys)
  | x::xs, k+1, ys => grHLeaves L xs (k+1) (tails x ys) ++
      (L.filter fun y => y ≠ x).flatMap fun y => grHLeaves L xs k (tails y ys)

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles GroupRouting

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
open WeightedGroups GroupRouting ErrataBuckets ErrataDivergence PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence PairedStaticRectangles GroupRouting S2 EqualDepth
def concreteHooks (edit : Bool) : Hooks :=
  ⟨zeroLabD, zeroEmitD, eqLabS1, eqEmitS1 edit⟩

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.MajorityReference
open ErrataDivergence ErrataBuckets WeightedGroups

end DynApproxIdx.Main.MajorityReference
namespace DynApproxIdx.Main.ErrataCosts
open PairedResources

def s3b_bud (a d k : ℕ) : ℕ := a^k * (d + 3*k).choose k

end DynApproxIdx.Main.ErrataCosts
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting

end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence PairedStaticRectangles GroupRouting WeightedGroups S2 EqualDepth

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth

def tag : Entry → ℕ
  | (_,[]) => 0
  | (_,x::_) => x+1

def rest (r : Word) (ks : List Word) :=
  (ks.filter (fun w => lcp r w = r.length)).map (fun w => w.drop r.length)

def terminalRows (db : List Entry) : List Entry :=
  let r := heavy (db.map Prod.snd)
  let bs := bins (fun e => lcp r e.2) db
  dropRows r.length (contentsOf bs r.length)

end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter

namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth S2b

def peel (rows : List Entry) : List Entry :=
  rows.filterMap fun e => match e.2 with
    | [] => none
    | _::w => some (e.1,w)

def misses (edit : Bool) (x : ℕ) (p : Word) (rows : List Entry) : List State :=
  if edit then [(p,rows),(x::p,peel rows),(p,peel rows)] else [(p,peel rows)]

def eval (edit : Bool) (k id : ℕ) (s : State) : ℕ := tally id (score edit k s.1) s.2

def pieceRows (bs : List Bucket) (t : Piece) := grouped bs (members t)

def side (edit : Bool) (x : ℕ) (p : Word) (bs : List Bucket) (ts : List Piece) :=
  ts.flatMap fun t => misses edit x p (pieceRows bs t)

def middle (bs : List Bucket) (g : Route) := grouped bs g.equal.toList

def dispatch (edit : Bool) (x : ℕ) (p : Word) (rows : List Entry) :=
  let bs := bins tag rows
  let g := ErrataBuckets.splitAt bs (x+1)
  (side edit x p bs g.lower ++ side edit x p bs g.upper, (p,peel (middle bs g)))

end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter

namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth S2b

def terminalSearch (edit : Bool) (k id : ℕ) (p : Word) (rows : List Entry) : ℕ :=
  match p with
  | [] => tally id (fun _ => 1) rows
  | x::xs =>
    let z := dispatch edit x xs rows
    (z.1.map (eval edit k id)).sum + eval edit (k+1) id z.2

end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter

namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts

def piecePrice (edit : Bool) (x : ℕ) (p : Word) (rows : List Entry) (price : State → ℕ) (t : Piece) :=
  ((misses edit x p (pieceRows (bins tag rows) t)).map price).sum

end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter

namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts

def allocation (a k : ℕ) (s : State) :=
  if s.2 = [] then 0 else s3b_bud a (Nat.log 2 s.2.length + 1) k

def terminalCharge (a k : ℕ) (edit : Bool) (x : ℕ) (p : Word) (db : List Entry) :=
  let rows := terminalRows db
  let g := ErrataBuckets.splitAt (bins tag rows) (x+1)
  let z := dispatch edit x p rows
  g.steps + (z.1.map (allocation a k)).sum + allocation a (k+1) z.2

end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter


