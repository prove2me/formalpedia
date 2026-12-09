-- Prove2me | Definitions.hex_55.hex_8c.Def_DynApproxIdx_Main_StaticTerminalCatalogs
-- name    : DynApproxIdx_Main_StaticTerminalCatalogs
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:12:07.64085+00:00
-- url     : https://prove2.me/theorems/558cf866-357a-5bdc-8277-e4795a36456f
-- title:
--   Offline catalogs for all reference-depth and symbol-group searches
-- statement:
--   From the input labeled words, a budget and a maximum pattern length, construct a finite family of terminal catalogs before seeing any query. Every catalog used in every terminal interval returned by the grouped recursive search on any admissible query belongs to this precomputed family.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, construction of the static terminal collections used in range reporting.

import Definitions.hex_08.hex_90.Def_DynApproxIdx_Main_ErrataTerminalQueries
namespace DynApproxIdx.Main.StaticCatalogs
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting BatchedErrata ErrataQueries

/-- All subtree and singleton handles in the static weighted hierarchy. -/
def handles : Tree → List Piece
  | .empty => [.sub .empty]
  | .node a t b => [.sub (.node a t b),.one t] ++ handles a ++ handles b

def hierarchy (bs : List Bucket) := build (Nat.log 2 (mass (weights bs))+1) (weights bs)
def groups (bs : List Bucket) := payloads bs (handles (hierarchy bs))

def depthCatalogs (r : Word) (db : List Entry) :=
  bins (fun e => lcp r e.2) db

def depthSuffixes (bs : List Bucket) :=
  (contents (hierarchy bs)).map fun i => suffixes i.1 (contentsOf bs i.1)

def symbolBins (db : List Entry) := bins (fun e => nextKey e.2) db

/-- Distinguish the three possible purposes of an already built catalog. -/
structure Family where
  direct : List (List Entry)
  lower : List (List Entry)
  child : List (List Entry)

def family (r : Word) (db : List Entry) : Family :=
  let depths := depthCatalogs r db
  let ds := groups depths
  let ss := depthSuffixes depths
  let syms := ss.flatMap (fun x => groups (symbolBins x))
  let rawChildren := ss.flatMap fun x =>
    let bs := symbolBins x
    (contents (hierarchy bs)).map fun i => contentsOf bs i.1
  ⟨ds++ss,ds.map (transform (copies r)) ++ ds ++ syms ++ syms.map (transform tails),
   rawChildren.map (transform tails)⟩

def Supports (f : Family) : Call → Prop
  | .all db => db∈f.direct
  | .less _ db => db∈f.lower
  | .same _ db => db∈f.child

/-- Finite catalogs installed before any query, for each fixed initial budget and
maximum pattern length. Query-dependent words never occur as dictionary keys here. -/
def prepareLayer (lower : List Entry → List (List Entry)) : ℕ → List Entry → List (List Entry)
  | 0,db => [db]
  | m+1,db =>
    let f := family (MajorityReference.heavy (db.map Prod.snd)) db
    [db] ++ f.direct ++ f.lower.flatMap lower ++ f.child.flatMap (prepareLayer lower m)

def prepare : ℕ → ℕ → List Entry → List (List Entry)
  | 0,_,db => [db.mergeSort fun x y => x.2 ≤ y.2]
  | k+1,m,db => prepareLayer (prepare k (m+1)) m db
end DynApproxIdx.Main.StaticCatalogs


