-- Prove2me | Definitions.hex_71.hex_89.Def_DynApproxIdx_Main_SubstitutionErrata
-- name    : DynApproxIdx_Main_SubstitutionErrata
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:22:39.100435+00:00
-- url     : https://prove2.me/theorems/71895dba-bd90-56a8-9eab-15fe5236bdcc
-- title:
--   Substitution-only static errata queries and rank intervals
-- statement:
--   The substitution-only specialization returns explicit terminal slices for exactly those dictionary entries whose prefix of the pattern length has published Hamming distance at most k. A uniquely assigned identifier occurs at most once in the entire output, even across many queried catalogs. With repeated input identifiers the bound is their input multiplicity.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, substitution-only queries and the single-report guarantee.

import Definitions.hex_08.hex_90.Def_DynApproxIdx_Main_ErrataTerminalQueries
namespace DynApproxIdx.Main.SubstitutionErrata
open ErrataDivergence ErrataBuckets ErrataQueries BatchedErrata GroupRouting

def hits : ℕ → Word → Word → ℕ
  | _,[],_ => 1
  | _,_::_,[] => 0
  | k,x::xs,y::ys => if x=y then hits k xs ys else match k with
    | 0 => 0
    | k+1 => hits k xs ys
termination_by _ p _ => p.length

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

def first (r p : Word) (db : List Entry) := Call.less p (transform (corrected r) db)
def last (r p : Word) (db : List Entry) : List Call :=
  if lcp r p=p.length then [.all db] else (corrected r p).map (fun q => .less q db)

def equalDepth (p : Word) (db : List Entry) : List Call :=
  match p with
  | [] => [.all db]
  | x::ps =>
    let bs := bins (fun e => nextKey e.2) db
    let r := splitAt bs (x+1)
    (payloads bs r.lower ++ payloads bs r.upper).map (fun ys => .less ps (transform tails ys)) ++
      (r.equal.toList.map fun i => .same ps (transform tails (contentsOf bs i.1)))

def requests (r p : Word) (db : List Entry) : List Call :=
  let d := lcp r p
  let bs := bins (fun e => lcp r e.2) db
  let g := splitAt bs d
  (payloads bs g.lower).map (first r p) ++
    (payloads bs g.upper).flatMap (last r p) ++
    g.equal.toList.flatMap (fun i => equalDepth (p.drop d) (suffixes i.1 (contentsOf bs i.1)))

def resultH (k id : ℕ) : Call → ℕ
  | .all db => tally (fun _ => 1) id db
  | .less p db => tally (hits k p) id db
  | .same p db => tally (hits (k+1) p) id db

def layerH (lower : Word → List Entry → List Slice) : ℕ → Word → List Entry → List Slice
  | 0,_,db => [entire db]
  | f+1,p,db =>
    let r := MajorityReference.heavy (db.map Prod.snd)
    (requests r p db).flatMap fun c => match c with
      | .all xs => [entire xs]
      | .less q xs => lower q xs
      | .same q xs => layerH lower f q xs

def locateH : ℕ → Word → List Entry → List Slice
  | 0,p,db => [base p db]
  | k+1,p,db => layerH (locateH k) p.length p db
end DynApproxIdx.Main.SubstitutionErrata


