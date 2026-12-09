-- Prove2me | Definitions.hex_b7.hex_a3.Def_DynApproxIdx_Main_MeasuredSequence
-- name    : DynApproxIdx_Main_MeasuredSequence
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:34:20.582473+00:00
-- url     : https://prove2.me/theorems/b7a304ba-55cf-50d6-a7ca-cd9c238dbc04
-- title:
--   Measured two–three trees for parse levels
-- statement:
--   A concrete two–three tree joins along one spine, splits at token rank, and splices arbitrary replacement sequences. All operations preserve balance and cached measurements. Each rank split has a checked count of at most 4(h+1)^2 spine or descent steps, including the actual sibling joins. The height h satisfies 2^h ≤ leaf count ≤ 3^h.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, maintaining the searchable sequence of tokens at each parse level.

import Mathlib
namespace DynApproxIdx.Main.MeasuredSequence

structure Ops (α β : Type) where
  single : α → β
  combine : β → β → β

inductive Tree (α β : Type)
  | leaf (x : α) (measure : β)
  | two (height count : ℕ) (measure : β) (a b : Tree α β)
  | three (height count : ℕ) (measure : β) (a b c : Tree α β)

variable {α β : Type}
def Tree.measure : Tree α β → β
  | .leaf _ v | .two _ _ v .. | .three _ _ v .. => v
def Tree.count : Tree α β → ℕ
  | .leaf .. => 1
  | .two _ n .. | .three _ n .. => n
def Tree.height : Tree α β → ℕ
  | .leaf .. => 0
  | .two h .. | .three h .. => h
def Tree.contents : Tree α β → List α
  | .leaf x _ => [x]
  | .two _ _ _ a b => a.contents++b.contents
  | .three _ _ _ a b c => a.contents++b.contents++c.contents
def tip (ops : Ops α β) (x : α) : Tree α β := .leaf x (ops.single x)
def pair (ops : Ops α β) (a b : Tree α β) : Tree α β :=
  .two (a.height+1) (a.count+b.count) (ops.combine a.measure b.measure) a b
def triple (ops : Ops α β) (a b c : Tree α β) : Tree α β :=
  .three (a.height+1) (a.count+b.count+c.count) (ops.combine (ops.combine a.measure b.measure) c.measure) a b c
inductive Good (o : Ops α β) : ℕ → Tree α β → Prop
  | leaf (x : α) : Good o 0 (tip o x)
  | two {h a b} : Good o h a → Good o h b → Good o (h+1) (pair o a b)
  | three {h a b c} : Good o h a → Good o h b → Good o h c → Good o (h+1) (triple o a b c)

inductive Pack (α β : Type)
  | one (a : Tree α β)
  | two (a b : Tree α β)
def oriented (rev : Bool) (x : Tree α β) := if rev then x.contents.reverse else x.contents
def Pack.contents (rev : Bool) : Pack α β → List α
  | .one a => oriented rev a
  | .two a b => oriented rev a++oriented rev b
def Pack.good (ops : Ops α β) (h : ℕ) : Pack α β → Prop
  | .one a => Good ops h a
  | .two a b => Good ops h a ∧ Good ops h b

def pairAt (o : Ops α β) (rev : Bool) (a b : Tree α β) :=
  if rev then pair o b a else pair o a b
def tripleAt (o : Ops α β) (rev : Bool) (a b c : Tree α β) :=
  if rev then triple o c b a else triple o a b c

/-- A right-spine join in the selected orientation. A four-child overflow
returns two balanced nodes. Each level inspects one node and builds at most two. -/
def spine (o : Ops α β) (rev : Bool) : ℕ → Tree α β → Tree α β → Pack α β
  | 0,t,s => .two t s
  | _+1,.leaf x v,s => .two (.leaf x v) s
  | f+1,.two _ _ _ a b,s =>
    let (a,b) := if rev then (b,a) else (a,b)
    match spine o rev f b s with
    | .one z => .one (pairAt o rev a z)
    | .two z y => .one (tripleAt o rev a z y)
  | f+1,.three _ _ _ a b c,s =>
    let (a,c) := if rev then (c,a) else (a,c)
    match spine o rev f c s with
    | .one z => .one (tripleAt o rev a b z)
    | .two z y => .two (pairAt o rev a b) (pairAt o rev z y)

def finish (o : Ops α β) (rev : Bool) : Pack α β → Tree α β
  | .one a => a
  | .two a b => pairAt o rev a b
def join (o : Ops α β) (a b : Tree α β) :=
  if b.height ≤ a.height then finish o false (spine o false (a.height-b.height) a b)
  else finish o true (spine o true (b.height-a.height) b a)
abbrev Seq (α β : Type) := Option (Tree α β)
def cat (o : Ops α β) : Seq α β → Seq α β → Seq α β
  | none,x | x,none => x
  | some a,some b => some (join o a b)
def flatten (a : Seq α β) := a.toList.flatMap Tree.contents
def Sound (o : Ops α β) (a : Seq α β) := ∀ t∈a, Good o t.height t
def measured (a : Seq α β) := a.map Tree.measure
/-- One path is split. Untouched siblings are relinked with logarithmic joins. -/
def split (o : Ops α β) : Tree α β → ℕ → Seq α β × Seq α β
  | t@(.leaf ..),n => if n=0 then (none,some t) else (some t,none)
  | .two _ _ _ a b,n =>
    if n ≤ a.count then let (l,r) := split o a n; (l,cat o r (some b))
    else let (l,r) := split o b (n-a.count); (cat o (some a) l,r)
  | .three _ _ _ a b c,n =>
    if n ≤ a.count then let (l,r) := split o a n; (l,cat o r (some (pair o b c)))
    else if n ≤ a.count+b.count then let (l,r) := split o b (n-a.count); (cat o (some a) l,cat o r (some c))
    else let (l,r) := split o c (n-a.count-b.count); (cat o (some (pair o a b)) l,r)
def divide (o : Ops α β) : Seq α β → ℕ → Seq α β × Seq α β
  | none,_ => (none,none)
  | some t,n => split o t n
def splice (o : Ops α β) (xs : Seq α β) (i n : ℕ) (repl : Seq α β) :=
  let (l,r) := divide o xs i
  cat o (cat o l repl) (divide o r n).2
/-- Number of visited spine nodes for a concatenation, including its endpoint. -/
def joinCost : Seq α β → Seq α β → ℕ
  | some a,some b => 1+max (a.height-b.height) (b.height-a.height)
  | _,_ => 1
/-- Charge one split node and the actual heights of every sibling join. -/
def splitCost (o : Ops α β) : Tree α β → ℕ → ℕ
  | .leaf ..,_ => 1
  | .two _ _ _ a b,n =>
    if n ≤ a.count then 1+splitCost o a n+joinCost (split o a n).2 (some b)
    else 1+splitCost o b (n-a.count)+joinCost (some a) (split o b (n-a.count)).1
  | .three _ _ _ a b c,n =>
    if n ≤ a.count then 1+splitCost o a n+joinCost (split o a n).2 (some (pair o b c))
    else if n ≤ a.count+b.count then
      1+splitCost o b (n-a.count)+joinCost (some a) (split o b (n-a.count)).1+
        joinCost (split o b (n-a.count)).2 (some c)
    else 1+splitCost o c (n-a.count-b.count)+joinCost (some (pair o a b)) (split o c (n-a.count-b.count)).1
end DynApproxIdx.Main.MeasuredSequence


