-- Prove2me | Definitions.hex_f3.hex_b2.Def_DynApproxIdx_Main_NativePackedRoutePlan
-- name    : DynApproxIdx_Main_NativePackedRoutePlan
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:48:31.532048+00:00
-- url     : https://prove2.me/theorems/f3b2974d-4d8d-5694-b579-6fef2fde442d
-- title:
--   Associate each routing outcome with its exact subtree and pivot handles
-- statement:
--   The preorder route entries identify the real node and pivot handles and resolve to the original lower, equal and upper routing pieces. Their vector sizes have an exact depth bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_80.hex_72.Def_DynApproxIdx_Main_NativeErrataRouteRecord

namespace DynApproxIdx.Main.NativePackedRoutePlan
open WeightedGroups (Tree Item)
open GroupRouting (Piece Route)
open NativeErrataRouting (words catalog)

structure Handle where
  node : ℕ
  pivot : Bool
  deriving DecidableEq

def subtree (node : ℕ) : Handle := ⟨node,false⟩
def singleton (node : ℕ) : Handle := ⟨node,true⟩

structure Entry where
  address : ℕ
  lower : List Handle
  middle : Option Handle
  upper : List Handle

structure Seen where
  lower : List (Handle×Piece)
  upper : List (Handle×Piece)
  depth : ℕ

def Seen.empty : Seen := ⟨[],[],0⟩
def Seen.left (s : Seen) (p r : Handle×Piece) : Seen := ⟨s.lower,p::r::s.upper,s.depth+1⟩
def Seen.right (s : Seen) (l p : Handle×Piece) : Seen := ⟨s.lower++[l,p],s.upper,s.depth+1⟩

def decorate (s : Seen) (g : Route) : Route :=
  ⟨s.lower.map Prod.snd++g.lower,g.equal,g.upper++s.upper.map Prod.snd,g.steps+s.depth⟩

def rows (addr : ℕ) (s : Seen) : Tree → List (Entry×Route)
  | .empty =>
    [(⟨addr,s.lower.map Prod.fst,none,s.upper.map Prod.fst⟩,decorate s ⟨[],none,[],0⟩)]
  | .node a x b =>
    let l:=addr+4
    let r:=addr+4+words a
    let lh:=(subtree l,Piece.sub a)
    let ph:=(singleton addr,Piece.one x)
    let rh:=(subtree r,Piece.sub b)
    [(⟨addr,s.lower.map Prod.fst++[lh.1],some ph.1,rh.1::s.upper.map Prod.fst⟩,
      decorate s ⟨[lh.2],some x,[rh.2],1⟩)] ++
      rows l (s.left ph rh) a ++ rows r (s.right lh ph) b

def Entry.total (e : Entry) := e.lower.length+e.upper.length
def budget (s : Seen) := s.lower.length+s.upper.length

def agrees (resolve : Handle→Piece) (xs : List (Handle×Piece)) := ∀x∈xs,resolve x.1=x.2

def registry (resolve : Handle→Piece) (addr : ℕ) : Tree → Prop
  | .empty => resolve (subtree addr)=.sub .empty
  | .node a x b =>
    resolve (subtree addr)=.sub (.node a x b) ∧ resolve (singleton addr)=.one x ∧
    registry resolve (addr+4) a ∧ registry resolve (addr+4+words a) b

def Spec : Prop :=
  (∀ (base : ℕ) (s : Seen) (t : Tree),
    (rows base s t).map (fun (e,g)=>(e.address,g))=catalog base (decorate s) t) ∧
  (∀ (base : ℕ) (s : Seen) (t : Tree) (r : Entry×Route),r∈rows base s t →
    r.1.lower.length=r.2.lower.length ∧ r.1.upper.length=r.2.upper.length ∧
    r.1.middle.isSome=r.2.equal.isSome ∧ r.1.total+2*s.depth=budget s+2*r.2.steps) ∧
  (∀ (base : ℕ) (s : Seen) (t : Tree) (i : ℕ) (r : Entry×Route),
    (rows base s t)[i]?=some r → r.1.address=base+4*i) ∧
  (∀ (resolve : Handle→Piece) (base : ℕ) (s : Seen) (t : Tree) (r : Entry×Route),
    registry resolve base t → agrees resolve s.lower → agrees resolve s.upper → r∈rows base s t →
    r.1.lower.map resolve=r.2.lower ∧ r.1.upper.map resolve=r.2.upper ∧
    r.1.middle.map resolve=r.2.equal.map Piece.one)
end DynApproxIdx.Main.NativePackedRoutePlan


