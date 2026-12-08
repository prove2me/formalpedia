-- Prove2me | solution 1 for TCS500.Atlas.TCS6508
-- status  : ACCEPTED   (prove)
-- author  : @vasek rozhon
-- created : 2026-12-08T06:02:48.902071+00:00
-- url     : https://prove2.me/submissions/48d69528-43f9-4b2a-b6dd-e62883393a22

import Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Tree.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Init.Data.List.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/- Definitions from AlgoLib (Apache 2.0) and the MWYZ SplayTree deque challenge, under their original names. -/
variable {α : Type}
/-- A tree node -/
notation:65 l:66 " △[" v "] " r:66 => BinaryTree.node v l r

namespace BinaryTree
def num_nodes : BinaryTree α → ℕ
  | .nil => 0
  | .node _ l r => 1 + num_nodes l + num_nodes r
inductive Mem (a : α) : BinaryTree α → Prop where
  /-- `a` is the key at the root. -/
  | here  {l r : BinaryTree α} : Mem a (l △[a] r)
  /-- `a` lies in the left subtree. -/
  | left  {k : α} {l r : BinaryTree α} : Mem a l → Mem a (l △[k] r)
  /-- `a` lies in the right subtree. -/
  | right {k : α} {l r : BinaryTree α} : Mem a r → Mem a (l △[k] r)

instance : Membership α (BinaryTree α) := ⟨fun t a => Mem a t⟩
def rotateRight : BinaryTree α → BinaryTree α
  | (a △[x] b) △[y] c => a △[x] (b △[y] c)
  | t => t

def rotateLeft : BinaryTree α → BinaryTree α
  | a △[x] (b △[y] c) => (a △[x] b) △[y] c
  | t => t

inductive IsBSTAux [LinearOrder α] : BinaryTree α → Option α → Option α → Prop where
  | nil (lb ub : Option α) : IsBSTAux .nil lb ub
  | node {l r : BinaryTree α} {k : α} {lb ub : Option α}
      (hlb : lb.elim True (· < k))
      (hub : ub.elim True (k < ·))
      (hl  : IsBSTAux l lb (some k))
      (hr  : IsBSTAux r (some k) ub) :
      IsBSTAux (l △[k] r) lb ub

def IsBST [LinearOrder α] (t : BinaryTree α) : Prop := t.IsBSTAux none none

end BinaryTree
structure BST (α : Type) [LinearOrder α] where
  tree : BinaryTree α
  hBST : BinaryTree.IsBST tree

namespace SplayTree
open BinaryTree
inductive Dir
  | L -- target descended into the left subtree from this parent
  | R -- target descended into the right subtree from this parent
  deriving DecidableEq, Repr
def Dir.bringUp : Dir → BinaryTree α → BinaryTree α
  | .L => rotateRight
  | .R => rotateLeft
def applyChild (d : Dir) (op : BinaryTree α → BinaryTree α) : BinaryTree α → BinaryTree α
  | l △[k] r =>
    match d with
    | .L => (op l) △[k] r
    | .R => l △[k] (op r)
  | .nil => .nil
structure Frame α where
  dir : Dir
  key : α
  sibling : BinaryTree α

/-- Re-attach a subtree `c` below the ancestor described by `f`. -/
def Frame.attach (c : BinaryTree α) (f : Frame α) : BinaryTree α :=
  match f.dir with
  | .L => c △[f.key] f.sibling
  | .R => f.sibling △[f.key] c
def descend [LinearOrder α] (t : BinaryTree α) (q : α) : BinaryTree α × List (Frame α) :=
  go t []
where
  go : BinaryTree α → List (Frame α) → BinaryTree α × List (Frame α)
  | .nil, acc => (.nil, acc)
  | l △[k] r, acc =>
    if q = k then (l △[k] r, acc)
    else if q < k then go l ({ dir := .L, key := k, sibling := r } :: acc)
    else go r ({ dir := .R, key := k, sibling := l } :: acc)
def splayUp : BinaryTree α → List (Frame α) → BinaryTree α
  | c, [] => c
  | c, [f] => f.dir.bringUp (f.attach c)
  | c, f1 :: f2 :: rest =>
    let s := f2.attach (f1.attach c)
    let s' :=
      if f1.dir = f2.dir then
        f2.dir.bringUp (f2.dir.bringUp s)
      else
        f2.dir.bringUp (applyChild f2.dir f1.dir.bringUp s)
    splayUp s' rest
def splay [LinearOrder α] (t : BinaryTree α) (q : α) : BinaryTree α :=
  match descend t q with
  | (.nil, []) => .nil
  | (.nil, f :: rest) => splayUp (f.attach .nil) rest
  | (x@(.node _ _ _), path) => splayUp x path
def splay.cost [LinearOrder α] (t : BinaryTree α) (q : α) : ℝ :=
  match descend t q with
  | (.nil, []) => 0
  | (.nil, _ :: rest) => rest.length
  | (.node _ _ _, path) => path.length

end SplayTree

namespace BinaryTree
def minKey? : BinaryTree α → Option α
  | .nil => none
  | .node k l _ =>
    match l.minKey? with
    | none => some k
    | some m => some m

/-- The maximum (rightmost) key of a binary tree, or `none` if the tree is empty. -/
def maxKey? : BinaryTree α → Option α
  | .nil => none
  | .node k _ r =>
    match r.maxKey? with
    | none => some k
    | some m => some m


end BinaryTree
namespace SplayTree
open BinaryTree
def pop [LinearOrder α] (t : BinaryTree α) : BinaryTree α :=
  match t.minKey? with
  | none => .nil
  | some k => (splay t k).right

/-- `PUSH` (`insertMin`): Insert a new key `x` smaller than all existing keys as the
new root with an empty left subtree and `t` as its right subtree. -/
def push (t : BinaryTree α) (x : α) : BinaryTree α :=
  .node x .nil t

/-- `EJECT` (`deleteMax`): Splay the maximum (rightmost) node to the root and remove it
by returning the resulting left subtree. On an empty tree, returns `.nil`. -/
def eject [LinearOrder α] (t : BinaryTree α) : BinaryTree α :=
  match t.maxKey? with
  | none => .nil
  | some k => (splay t k).left

/-- `INJECT` (`insertMax`): Insert a new key `x` larger than all existing keys as the
new root with `t` as its left subtree and an empty right subtree. -/
def inject (t : BinaryTree α) (x : α) : BinaryTree α :=
  .node x t .nil

/-- Rotation cost of `pop`: equals the rotation cost of splaying the minimum key
(or `0` if the tree is empty). -/
noncomputable def popCost [LinearOrder α] (t : BinaryTree α) : ℝ :=
  match t.minKey? with
  | none => 0
  | some k => splay.cost t k

/-- Rotation cost of `eject`: equals the rotation cost of splaying the maximum key
(or `0` if the tree is empty). -/
noncomputable def ejectCost [LinearOrder α] (t : BinaryTree α) : ℝ :=
  match t.maxKey? with
  | none => 0
  | some k => splay.cost t k

/-- A single deque operation on keys of type `α`. -/
inductive DequeOp (α : Type) where
  | pop : DequeOp α
  | push (key : α) : DequeOp α
  | eject : DequeOp α
  | inject (key : α) : DequeOp α
  deriving DecidableEq, Repr

/-- Apply a single `DequeOp` to a `BinaryTree`. -/
def DequeOp.step [LinearOrder α] (t : BinaryTree α) : DequeOp α → BinaryTree α
  | .pop => SplayTree.pop t
  | .push x => SplayTree.push t x
  | .eject => SplayTree.eject t
  | .inject x => SplayTree.inject t x

/-- Rotation cost of a single `DequeOp` on `t`. `push` and `inject` perform no rotations
(cost `0`); `pop` and `eject` pay the rotation cost of splaying the extremum to the root. -/
noncomputable def DequeOp.cost [LinearOrder α] (t : BinaryTree α) : DequeOp α → ℝ
  | .pop => popCost t
  | .push _ => 0
  | .eject => ejectCost t
  | .inject _ => 0

/-- Precondition for a `DequeOp` to be a valid deque operation on `t`:
* `pop` and `eject` require `t` to be non-empty;
* `push x` requires `x` to be strictly smaller than all keys currently in `t`;
* `inject x` requires `x` to be strictly larger than all keys currently in `t`. -/
def DequeOp.Valid [LinearOrder α] (t : BinaryTree α) : DequeOp α → Prop
  | .pop => t ≠ .nil
  | .push x => ∀ k ∈ t, x < k
  | .eject => t ≠ .nil
  | .inject x => ∀ k ∈ t, k < x

/-- State trajectory of the tree across a sequence of `m` deque operations. -/
def dequeSeq [LinearOrder α] {m : ℕ} (init : BinaryTree α)
    (ops : Fin m → DequeOp α) : Fin (m + 1) → BinaryTree α :=
  fun i => Nat.recOn i.val init (fun j acc =>
    if h : j < m then (ops ⟨j, h⟩).step acc else acc)

/-- A sequence of `m` deque operations is valid from `init` if every step's operation
is valid on the current tree state. -/
def ValidDequeSeq [LinearOrder α] {m : ℕ} (init : BinaryTree α)
    (ops : Fin m → DequeOp α) : Prop :=
  ∀ i : Fin m, (ops i).Valid (dequeSeq init ops i.castSucc)

/-- Total rotation cost of executing a sequence of `m` deque operations starting from `init`. -/
noncomputable def dequeSequenceCost [LinearOrder α] {m : ℕ} (init : BinaryTree α)
    (ops : Fin m → DequeOp α) : ℝ :=
  ∑ i : Fin m, (ops i).cost (dequeSeq init ops i.castSucc)


end SplayTree

open SplayTree in
def DequeBridgeRotationBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [LinearOrder α] (n m : Nat) (init : BST α) (ops : Fin m → DequeOp α),
    init.tree.num_nodes = n → ValidDequeSeq init.tree ops → dequeSequenceCost init.tree ops ≤ C * ((n : ℝ) + (m : ℝ))

set_option maxRecDepth 4096
set_option maxErrors 256
theorem List.Pairwise.rel_getElem_of_lt {α:Type _} {R:α → α → Prop} {l:List α}
    (h:l.Pairwise R) {i j:Nat} (hi:i < l.length) (hj:j < l.length) (lt:i < j) :
    R l[i] l[j]:=List.pairwise_iff_getElem.mp h i j hi hj lt
/- BEGIN source module Splay.RootForest -/
section
variable {α β γ:Type _}
namespace DequeSplay
inductive Tree where
  | nil
  | node (key:Nat) (left right:Tree)
  deriving DecidableEq,Repr,Inhabited
namespace Tree
def inorder:Tree → List Nat
  | .nil => []
  | .node x l r => l.inorder ++ x :: r.inorder
/- Actual minimum deletion, using the disjoint-pair form of bottom-up Splay.
The two helpers match MWYZ's descendLeftNat and splayLeftSpineNat. -/
def descend:Tree → List (Nat × Tree) → Tree × List (Nat × Tree)
  | .nil,acc => (.nil,acc)
  | .node _ .nil r,acc => (r,acc)
  | .node x l@(.node ..) r,acc => descend l ((x,r)::acc)
def reassemble:Tree → List (Nat × Tree) → Tree
  | c,[] => c
  | c,[(x,X)] => .node x c X
  | c,(x,X)::(y,Y)::rest => reassemble (.node x c (.node y X Y)) rest
def pop (t:Tree):Tree:=let (c,rs):=t.descend []; c.reassemble rs
def shift:Tree → Tree
  | .node p a (.node y b c) => .node y (.node p a b) c
  | t => t
end Tree
inductive Forest where
  | nil
  | cons (key:Nat) (children rest:Forest)
  deriving DecidableEq,Repr,Inhabited
namespace Forest
def append:Forest → Forest → Forest
  | .nil,bs => bs
  | .cons x X as,bs => .cons x X (as.append bs)
instance:Append Forest:=⟨append⟩
@[simp] theorem nil_append (s:Forest):nil ++ s = s:=rfl
@[simp] theorem cons_append (x:Nat) (X a b:Forest) :
    cons x X a ++ b = cons x X (a ++ b):=rfl
@[simp] theorem append_nil (s:Forest):s ++ nil = s:=by
  induction s <;> simp_all
@[simp] theorem append_assoc (a b c:Forest):(a ++ b) ++ c = a ++ (b ++ c):=by
  induction a <;> simp_all
def one (x:Nat) (X:Forest):Forest:=.cons x X .nil
def roots:Forest → List Nat
  | .nil => []
  | .cons x _ as => x::as.roots
def labels:Forest → List Nat
  | .nil => []
  | .cons x X as => x::(X.labels++as.labels)
@[simp] theorem roots_append (a b:Forest):(a++b).roots=a.roots++b.roots:=by
  induction a <;> simp_all [roots]
@[simp] theorem labels_append (a b:Forest):(a++b).labels=a.labels++b.labels:=by
  induction a <;> simp_all [labels,List.append_assoc]
theorem root_mem {s:Forest} {x:Nat} (h:x∈s.roots):x∈s.labels:=by
  induction s with
  | nil => simp [roots] at h
  | cons y Y rest _ ih => simp only [roots,List.mem_cons] at h; simp [labels]; grind
def encode:Tree → Forest
  | .nil => .nil
  | .node x l r => encode l ++ one x (encode r)
def build:Forest → Tree → Tree
  | .nil,a => a
  | .cons x X rest,a => build rest (.node x a (build X .nil))
def tree (s:Forest):Tree:=s.build .nil
@[simp] theorem build_append (a b:Forest) (t:Tree) :
    (a++b).build t = b.build (a.build t):=by
  induction a generalizing t <;> simp_all [build]
@[simp] theorem build_one (x:Nat) (X:Forest) (t:Tree) :
    (one x X).build t = .node x t X.tree:=rfl
@[simp] theorem encode_build (s:Forest) (a:Tree) :
    encode (s.build a) = encode a ++ s:=by
  induction s generalizing a with
  | nil => simp [build]
  | cons x X rest ih jh => simp [build,jh,encode,ih,one]
@[simp] theorem encode_tree (s:Forest):encode s.tree=s:=by simp [tree,encode]
@[simp] theorem tree_encode (t:Tree):(encode t).tree=t:=by
  induction t with
  | nil => rfl
  | node x l r ih jh => change ((encode l ++ one x (encode r)).build .nil)=_
                        rw [build_append,build_one]; change Tree.node x (encode l).tree (encode r).tree=_
                        rw [ih,jh]
@[simp] theorem encode_labels (t:Tree):(encode t).labels=t.inorder:=by
  induction t <;> simp_all [encode,one,labels,Tree.inorder]
@[simp] theorem tree_inorder (s:Forest):s.tree.inorder=s.labels:=by
  rw [←encode_labels,encode_tree]
def pairOff:Forest → Forest
  | .nil => .nil
  | .cons x X .nil => one x X
  | .cons x X (.cons y Y rest) => .cons x (X++one y Y) (pairOff rest)
def links:Forest → List (Nat × Nat)
  | .nil | .cons _ _ .nil => []
  | .cons x _ (.cons y _ rest) => (x,y)::rest.links
@[simp] theorem labels_pairOff (s:Forest):s.pairOff.labels = s.labels:=by
  induction s using pairOff.induct <;> simp_all [pairOff,labels,one,List.append_assoc]
theorem links_length (s:Forest):s.links.length = s.roots.length / 2:=by
  induction s using pairOff.induct <;> simp_all [links,roots] <;> omega
def pop:Forest → Forest
  | .nil => .nil
  | .cons _ kids rest => kids ++ rest.pairOff
@[simp] theorem labels_pop (s:Nat) (kids rest:Forest) :
    (pop (.cons s kids rest)).labels=kids.labels++rest.labels:=by simp [pop]
private def frames:Forest → List (Nat × Tree)
  | .nil => []
  | .cons k X rest => (k,X.tree)::frames rest
private theorem descend_build (s:Forest) (x:Nat) (a b:Tree) (acc:List (Nat × Tree)) :
    (s.build (.node x a b)).descend acc =
    (Tree.node x a b).descend (frames s ++ acc):=by
  induction s generalizing x a b acc with
  | nil => rfl
  | cons k K rest _ ih =>
    simp only [build,frames,List.cons_append]
    rw [ih,Tree.descend]; rfl
private theorem reassemble_frames (s:Forest) (a:Tree) :
    a.reassemble (frames s) = s.pairOff.build a:=by
  induction s using pairOff.induct generalizing a <;>
    simp_all [frames,Tree.reassemble,pairOff,build,tree,one]
theorem tree_pop (s:Forest):s.pop.tree = s.tree.pop:=by
  cases s with
  | nil => simp [pop,tree,build,Tree.pop,Tree.descend,Tree.reassemble]
  | cons x X rest =>
    simp only [pop,tree,build_append]
    change rest.pairOff.build X.tree = ((rest.build (.node x .nil X.tree)).pop)
    simp [Tree.pop,descend_build,Tree.descend,reassemble_frames]
@[simp] theorem tree_push (x:Nat) (s:Forest) :
    (one x s).tree = .node x .nil s.tree:=rfl
@[simp] theorem tree_pushMax (x:Nat) (s:Forest) :
    (s ++ one x .nil).tree = .node x s.tree .nil:=by simp [tree,build]
end Forest
end DequeSplay
end
/- BEGIN source module Splay.Trace -/
section
variable {α β γ:Type _}
namespace DequeSplay
inductive Op where
  | push (x:Nat)
  | pushMax (x:Nat)
  | shift (x:Nat)
  | pop (x:Nat)
  deriving DecidableEq,Repr
namespace Forest
def edges:Forest → List (Nat × Nat)
  | .nil => []
  | .cons x X rest => X.roots.map (fun y=>(x,y)) ++ X.edges ++ rest.edges
@[simp] theorem edges_append (a b:Forest):(a++b).edges=a.edges++b.edges:=by
  induction a <;> simp_all [edges,List.append_assoc]
theorem links_inputs (as:Forest) (x y:Nat) (h:(x,y)∈as.links) :
    x∈as.roots ∧ y∈as.roots:=by
  induction as using pairOff.induct with
  | case1 => simp [links] at h
  | case2 a A => simp [links] at h
  | case3 a A b B rest ih =>
    simp only [links,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|h
    · simp [roots]
    · have ⟨xv,yv⟩:=ih h; simp [roots,xv,yv]
theorem pairOff_roots (as:Forest) (x:Nat) (m:x∈as.pairOff.roots):x∈as.roots:=by
  induction as using pairOff.induct with
  | case1 => simp [pairOff,roots] at m
  | case2 a A => simpa [pairOff,one] using m
  | case3 a A b B rest ih =>
    simp only [pairOff,roots,List.mem_cons] at m ⊢
    exact m.elim Or.inl (fun h=> Or.inr (.inr (ih h)))
theorem pairOff_edges (as:Forest) (x y:Nat) :
    (x,y)∈as.pairOff.edges ↔ (x,y)∈as.edges ∨ (x,y)∈as.links:=by
  induction as using pairOff.induct with
  | case1 => simp [pairOff,edges,links]
  | case2 a A => simp [pairOff,edges,links,one]
  | case3 a A b B rest ih =>
    simp only [pairOff,links,edges,edges_append,roots_append,one,roots,edges,
      List.map_append,List.mem_append,List.map_cons,List.map_nil,List.mem_cons,
      ih,Prod.mk.injEq]
    grind
def Ordered (s:Forest):=s.labels.Pairwise (· < ·)
end Forest
open Forest
inductive Step (t:Nat):Forest → Op → Forest → Prop
  | push (x:Nat) (s:Forest) (future:t< x) (small:∀ y∈s.labels,x< y) :
      Step t s (.push x) (one x s)
  | pushMax (x:Nat) (s:Forest) (future:t< x) (big:∀ y∈s.labels,y< x) :
      Step t s (.pushMax x) (s++one x .nil)
  | shift (pre kids Y:Forest) (p y:Nat) :
      Step t (pre++one p (kids++one y Y)) (.shift y) ((pre++one p kids)++one y Y)
  | pop (kids rest:Forest) :
      Step t (.cons t kids rest) (.pop t) (kids++rest.pairOff)
namespace Step
theorem ordered {t a op b} (step:Step t a op b) (o:a.Ordered):b.Ordered:=by
  cases step with
  | push x s future small =>
    simpa [Forest.Ordered,Forest.one,Forest.labels] using List.pairwise_cons.mpr ⟨small,o⟩
  | pushMax x s future big =>
    simp only [Forest.Ordered,Forest.labels_append,Forest.one,Forest.labels,List.append_nil] at *
    apply List.pairwise_append.mpr; refine ⟨o,by simp,?_⟩
    intro y m z h; simp at h; subst z; exact big y m
  | shift pre kids Y p y =>
    simpa [Forest.Ordered,Forest.one,Forest.labels,List.append_assoc] using o
  | pop kids rest =>
    simpa [Forest.Ordered] using (List.pairwise_cons.mp o).2
theorem next_pop {t a x b} (step:Step t a (.pop x) b) :
    x=t ∧ ∃kids rest,a=.cons x kids rest ∧ b=kids++rest.pairOff:=by
  cases step; exact ⟨rfl,_,_,rfl,rfl⟩
end Step
structure Trace where
  n:Nat
  atTime:Nat → Forest
  op:Nat → Op
  start:atTime 0=.nil
  finish:atTime n=.nil
  step:∀t,t< n → Step t (atTime t) (op t) (atTime (t+1))
namespace Trace
theorem ordered (H:Trace) (t:Nat) (valid:t≤ H.n):(H.atTime t).Ordered:=by
  induction t with
  | zero => simp [H.start,Forest.Ordered,Forest.labels]
  | succ t ih => exact (H.step t (by omega)).ordered (ih (by omega))
def pairs (H:Trace) (t:Nat):List (Nat × Nat):=
  match H.op t,H.atTime t with
  | .pop _,.cons _ _ rest => rest.links
  | _,_ => []
def cost (H:Trace):Nat:=((List.range H.n).map fun t=>(H.pairs t).length).sum
end Trace
end DequeSplay
end
/- BEGIN source module Splay.RootWitness -/
section
variable {α β γ:Type _}
namespace DequeSplay
namespace Forest
theorem edge_labels (s:Forest) {x y:Nat} (m:(x,y)∈s.edges) :
    x∈s.labels ∧ y∈s.labels:=by
  induction s with
  | nil => simp [edges] at m
  | cons p kids rest ih jh =>
    simp only [edges,List.mem_append,List.mem_map] at m
    simp only [labels,List.mem_cons,List.mem_append]
    rcases m with (⟨z,m,eq⟩|m)|m
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩:=eq
      exact ⟨.inl rfl,.inr (.inl (root_mem m))⟩
    · have ⟨a,b⟩:=ih m; exact ⟨.inr (.inl a),.inr (.inl b)⟩
    · have ⟨a,b⟩:=jh m; exact ⟨.inr (.inr a),.inr (.inr b)⟩
def Global (s:Forest) (w:Nat):=∃ pre kids,s=pre++one w kids
def Parked (s:Forest) (w z:Nat):=z∉s.roots ∧ ∀u,(u,z)∈s.edges → w≤ u
theorem global_live {s:Forest} {w:Nat} (g:s.Global w):w∈s.labels:=by
  obtain ⟨pre,kids,rfl⟩:=g; simp [one,labels]
theorem parked_at_root {s:Forest} {w z:Nat} (g:s.Global w) (o:s.Ordered)
    (lt:w< z):s.Parked w z:=by
  obtain ⟨pre,kids,rfl⟩:=g
  unfold Ordered at o
  simp only [labels_append,one,labels,List.append_nil] at o
  obtain ⟨_,tail,across⟩:=List.pairwise_append.mp o
  have near:∀p∈pre.labels,p< w:=fun p m => across p m w List.mem_cons_self
  have far:∀p∈kids.labels,w< p:=(List.pairwise_cons.mp tail).1
  constructor
  · simp only [roots_append,one,roots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    rintro (p|eq)
    · have:=near _ (root_mem p); omega
    · omega
  · intro u m
    simp only [edges_append,one,edges,List.append_nil,List.mem_append,List.mem_map,
      Prod.mk.injEq] at m
    rcases m with m|(⟨j,m,e,_⟩|m)
    · have:=near _ (pre.edge_labels m).2; omega
    · omega
    · have:=far _ (kids.edge_labels m).1; omega
end Forest
def Op.Far (op:Op) (y:Nat):Prop:=op=.shift y ∨ op=.pushMax y
def Op.Root (op:Op) (y:Nat):Prop:=op=.push y ∨ op.Far y
open Forest
namespace Step
theorem root_after {t a op b w} (e:Step t a op b) (hw:op.Root w):b.Global w:=by
  cases e with
  | push x s =>
    have h:x=w:=by simpa [Op.Root,Op.Far] using hw
    subst x; exact ⟨.nil,_,rfl⟩
  | pushMax x s =>
    have h:x=w:=by simpa [Op.Root,Op.Far] using hw
    subst x; exact ⟨_,.nil,rfl⟩
  | shift pre kids Y p y =>
    have h:y=w:=by simpa [Op.Root,Op.Far] using hw
    subst y; exact ⟨_,Y,rfl⟩
  | pop => simp [Op.Root,Op.Far] at hw
theorem survives {t a op b w} (e:Step t a op b) (mw:w∈a.labels) (early:t< w) :
    w∈b.labels:=by
  cases e with
  | push | pushMax => simp [one,labels,mw]
  | shift => simpa [one,labels,List.append_assoc] using mw
  | pop kids rest =>
    simp only [labels,List.mem_cons] at mw
    simp only [labels_append,labels_pairOff]
    rcases mw with h|h
    · omega
    · exact h
theorem parked_step {t a op b w z} (e:Step t a op b) (old:a.Parked w z)
    (mw:w∈a.labels) (early:t< w) (lt:w< z) (no:¬op.Far z):b.Parked w z:=by
  rcases old with ⟨nr,owners⟩
  cases e with
  | push x s future small =>
    have ineq:=small _ mw
    constructor
    · simp only [one,roots,List.mem_cons,List.not_mem_nil,or_false]; omega
    · intro u m
      simp only [one,edges,List.append_nil,List.mem_append,List.mem_map,Prod.mk.injEq] at m
      rcases m with ⟨_,h,_,rfl⟩|m
      · exact (nr h).elim
      · exact owners u m
  | pushMax x s =>
    have ne:x≠z:=fun h=> no (.inr (congrArg Op.pushMax h))
    constructor
    · simp [one,roots,nr,Ne.symm ne]
    · simpa [one,edges,roots] using owners
  | shift pre kids Y p y =>
    have ne:y≠z:=fun h=> no (.inl (congrArg Op.shift h))
    constructor
    · simp only [roots_append,one,roots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at nr ⊢
      grind
    · intro u m; apply owners u
      simp only [edges_append,one,edges,roots_append,roots,List.map_append,List.map_cons,List.map_nil,
        List.append_nil,List.mem_append,List.mem_cons,Prod.mk.injEq] at m ⊢
      grind
  | pop kids rest =>
    have noChild:z∉kids.roots:=by
      intro h
      have m:(t,z)∈(cons t kids rest).edges:=by
        simp only [edges,List.mem_append,List.mem_map,Prod.mk.injEq]
        exact .inl (.inl ⟨z,h,trivial,rfl⟩)
      have hle:=owners t m; omega
    constructor
    · simp only [roots_append,List.mem_append]
      rintro (h|h)
      · exact noChild h
      · exact nr (List.mem_cons_of_mem _ (rest.pairOff_roots _ h))
    · intro u m
      simp only [edges_append,List.mem_append,Forest.pairOff_edges] at m
      rcases m with m|m|m
      · exact owners u (by simp [edges,m])
      · exact owners u (by simp [edges,m])
      · exact (nr (List.mem_cons_of_mem _ (rest.links_inputs _ _ m).2)).elim
end Step
namespace Trace
theorem global_witness (H:Trace) {i j w z:Nat} (ij:i≤ j) (valid:j≤ H.n)
    (atRoot:(H.atTime i).Global w) (guard:j≤ w) (lt:w< z)
    (visit:z∈(H.atTime j).roots):∃f,i≤ f ∧ f< j ∧ (H.op f).Far z:=by
  apply Classical.byContradiction; intro none
  have no:∀t,i≤ t→ t< j→¬(H.op t).Far z:=fun t a b c=> none ⟨t,a,b,c⟩
  have persist:∀t,i≤ t→ t≤ j→ w∈(H.atTime t).labels ∧ (H.atTime t).Parked w z:=by
    intro t
    induction t with
    | zero =>
      intro h hj; have e:i=0:=by omega
      subst i; exact ⟨global_live atRoot,parked_at_root atRoot (H.ordered 0 (by omega)) lt⟩
    | succ t ih =>
      intro h hj; by_cases eq:i=t+1
      · subst i; exact ⟨global_live atRoot,parked_at_root atRoot (H.ordered _ (by omega)) lt⟩
      · have ⟨mw,pk⟩:=ih (by omega) (by omega)
        have step:=H.step t (by omega)
        exact ⟨step.survives mw (by omega),step.parked_step pk mw (by omega) lt (no _ (by omega) (by omega))⟩
  exact (persist j ij (by omega)).2.1 visit
end Trace
end DequeSplay
end
/- BEGIN source module Splay.Ownership -/
section
variable {α β γ:Type _}
namespace DequeSplay
namespace Forest
def nodes:Forest → List (Nat × Forest)
  | .nil => []
  | .cons x X rest => (x,X)::(X.nodes++rest.nodes)
def Has (s:Forest) (x:Nat) (X:Forest):Prop:=(x,X)∈s.nodes
@[simp] theorem has_nil (x:Nat) (X:Forest):¬nil.Has x X:=by simp [Has,nodes]
@[simp] theorem has_cons {s kids K:Forest} {p x:Nat} :
    (cons p kids s).Has x K ↔ (x=p ∧ K=kids) ∨ kids.Has x K ∨ s.Has x K:=by
  simp [Has,nodes,Prod.mk.injEq]
@[simp] theorem has_one {kids K:Forest} {p x:Nat} :
    (one p kids).Has x K ↔ (x=p ∧ K=kids) ∨ kids.Has x K:=by simp [one]
@[simp] theorem nodes_append (s r:Forest):(s++r).nodes=s.nodes++r.nodes:=by
  induction s <;> simp_all [nodes,List.append_assoc]
@[simp] theorem has_append {s r K:Forest} {x:Nat} :
    (s++r).Has x K ↔ s.Has x K ∨ r.Has x K:=by simp [Has]
@[simp] theorem nodes_keys (s:Forest):s.nodes.map Prod.fst=s.labels:=by
  induction s <;> simp_all [nodes,labels]
theorem has_key {s X:Forest} {x:Nat} (h:s.Has x X):x∈s.labels:=by
  rw [←nodes_keys]; exact List.mem_map_of_mem (f:=Prod.fst) h
theorem has_of_key {s:Forest} {x:Nat} (m:x∈s.labels):∃X,s.Has x X:=by
  rw [←nodes_keys,List.mem_map] at m
  obtain ⟨⟨y,Y⟩,m,rfl⟩:=m; exact ⟨Y,m⟩
theorem has_descendant {s X:Forest} {x y:Nat}
    (h:s.Has x X) (m:y∈X.labels):y∈s.labels:=by
  induction s with
  | nil => simp at h
  | cons z Z rest ih jh =>
    simp only [has_cons] at h
    rcases h with ⟨rfl,rfl⟩|h|h
    · simp [labels,m]
    · simp [labels,ih h]
    · simp [labels,jh h]
theorem has_unique {s C D:Forest} {x:Nat} (o:s.Ordered)
    (c:s.Has x C) (d:s.Has x D):C=D:=by
  have pairs:s.nodes.Pairwise (fun p q => p.1< q.1):=by
    have order:(s.nodes.map Prod.fst).Pairwise (·<·):=by simpa [Ordered] using o
    exact List.pairwise_map.mp order
  have uniq:∀ (ns:List (Nat×Forest)),ns.Pairwise (fun p q=> p.1< q.1) →
      (x,C)∈ns → (x,D)∈ns → C=D:=by
    intro ns; induction ns with
    | nil => simp
    | cons a ns ih =>
      intro ord mc md
      obtain ⟨less,rest⟩:=List.pairwise_cons.mp ord
      rcases List.mem_cons.mp mc with e|c
      · subst a; rcases List.mem_cons.mp md with e|d
        · exact (congrArg Prod.snd e).symm
        · have h:=less _ d; exact (Nat.lt_irrefl _ h).elim
      · rcases List.mem_cons.mp md with e|d
        · subst a; have h:=less _ c; exact (Nat.lt_irrefl _ h).elim
        · exact ih rest c d
  exact uniq s.nodes pairs c d
theorem pairing_extends (s:Forest) {x:Nat} {X:Forest} (m:s.Has x X) :
    ∃U,s.pairOff.Has x (X++U):=by
  induction s using pairOff.induct with
  | case1 => simp at m
  | case2 p P => exact ⟨nil,by simpa [pairOff,one] using m⟩
  | case3 a A b B rest ih =>
    simp only [has_cons] at m
    rcases m with ⟨rfl,rfl⟩|m|⟨rfl,rfl⟩|m|m
    · exact ⟨one b B,by simp [pairOff]⟩
    · exact ⟨nil,by simp [pairOff,m]⟩
    · exact ⟨nil,by simp [pairOff]⟩
    · exact ⟨nil,by simp [pairOff,m]⟩
    · obtain ⟨U,h⟩:=ih m; exact ⟨U,by simp [pairOff,h]⟩
def dropLast:Forest → Forest
  | .nil | .cons _ _ .nil => .nil
  | .cons x X rest@(.cons ..) => .cons x X rest.dropLast
theorem dropLast_append (a b:Forest) (ne:b≠.nil) :
    (a++b).dropLast=a++b.dropLast:=by
  induction a with
  | nil => rfl
  | cons x X as _ ih =>
    have remaining:as++b≠nil:=by cases as <;> simp_all
    change (cons x X (as++b)).dropLast=cons x X (as++b.dropLast)
    cases eq:as++b with
    | nil => contradiction
    | cons y Y bs => simp only [dropLast]; rw [←eq,ih]
@[simp] theorem dropLast_snoc (a:Forest) (y:Nat) (Y:Forest) :
    (a++one y Y).dropLast=a:=by
  rw [dropLast_append _ _ (by simp [one])]
  simp [one,dropLast]
theorem root_not_below {s X:Forest} {p z:Nat} (o:s.Ordered)
    (h:s.Has p X) (m:z∈X.labels):z∉s.roots:=by
  induction s with
  | nil => simp [roots]
  | cons a A rest ih jh =>
    change (a :: (A.labels++rest.labels)).Pairwise _ at o
    obtain ⟨low,subs⟩:=List.pairwise_cons.mp o
    obtain ⟨oa,orr,across⟩:=List.pairwise_append.mp subs
    simp only [has_cons] at h
    have sub:z∈A.labels ∨ z∈rest.labels:=by
      rcases h with ⟨rfl,rfl⟩|h|h
      · exact .inl m
      · exact .inl (has_descendant h m)
      · exact .inr (has_descendant h m)
    have za:=low z (List.mem_append.mpr sub)
    simp only [roots,List.mem_cons]
    rintro (eq|r)
    · omega
    · rcases h with ⟨rfl,rfl⟩|h|h
      · have e:=across z m z (root_mem r); omega
      · have e:=across z (has_descendant h m) z (root_mem r); omega
      · exact jh orr h r
def Prefix (s:Forest) (p:Nat) (K:Forest):=∃ tail,s.Has p (K++tail)
theorem Prefix.hidden {s K:Forest} {p x:Nat} (keep:s.Prefix p K)
    (o:s.Ordered) (mem:x∈K.labels):x∉s.roots:=by
  obtain ⟨U,h⟩:=keep; exact root_not_below o h (by simp [mem])
end Forest
open Forest
namespace Step
theorem prefix_protected {t a op b p β K} (e:Step t a op b) (pk:a.Prefix p K)
    (o:a.Ordered) (later:t< p) (guard:p<β) (live:β∈a.labels) (outside:β∉K.labels) :
    b.Prefix p K:=by
  obtain ⟨U,old⟩:=pk
  cases e with
  | push | pushMax => exact ⟨U,by simp [old]⟩
  | pop kids rest =>
    simp only [has_cons] at old
    rcases old with ⟨eq,_⟩|m|m
    · omega
    · exact ⟨U,by simp [m]⟩
    · obtain ⟨extra,n⟩:=rest.pairing_extends m
      exact ⟨U++extra,by simp only [append_assoc] at n; simp [n]⟩
  | shift pre kids Y x y =>
    by_cases eq:p=x
    · subst x
      have same:K++U=kids++one y Y:=has_unique o old (by simp)
      have ne:U≠nil:=by
        intro empty; subst U; simp at same
        have o':(pre.labels ++ p :: (kids++one y Y).labels).Pairwise (·<·):=by
          simpa only [Forest.Ordered,labels_append,one,labels,List.append_nil] using o
        have before:∀z∈pre.labels,z< p:=fun z m=>(List.pairwise_append.mp o').2.2 z m p List.mem_cons_self
        simp only [labels_append,one,labels,List.append_nil,List.mem_append,List.mem_cons] at live
        rcases live with h|eq|h
        · have:=before _ h; omega
        · omega
        · apply outside; rw [same]; simpa [one,labels] using h
      have cut:=congrArg dropLast same
      rw [dropLast_append _ _ ne,dropLast_snoc] at cut
      exact ⟨U.dropLast,by simp [cut]⟩
    · simp only [has_append,has_one] at old ⊢
      rcases old with m|⟨pEq,_⟩|m|⟨pEq,eC⟩|m
      · exact ⟨U,by simp [m]⟩
      · contradiction
      · exact ⟨U,by simp [m]⟩
      · exact ⟨U,by simp [pEq,eC]⟩
      · exact ⟨U,by simp [m]⟩
end Step
end DequeSplay
end
/- BEGIN source module Splay.RootSwitch -/
section
variable {α β γ:Type _}
namespace DequeSplay
namespace Forest
theorem parent_of_hidden (s:Forest) {x:Nat} (m:x∈s.labels) (nr:x∉s.roots) :
    ∃ p K,s.Has p K ∧ x∈K.roots ∧ (p,x)∈s.edges:=by
  induction s with
  | nil => simp [labels] at m
  | cons a A tail ih jh =>
    simp only [labels,List.mem_cons,List.mem_append] at m
    rcases m with eq|m|m
    · exact (nr (List.mem_cons.mpr (.inl eq))).elim
    · by_cases h:x∈A.roots
      · exact ⟨a,A,by simp,h,by simp [edges,h]⟩
      · obtain ⟨p,K,pk,r,ed⟩:=ih m h
        exact ⟨p,K,by simp [pk],r,by simp [edges,ed]⟩
    · obtain ⟨p,K,pk,r,ed⟩:=jh m (fun h=> nr (List.mem_cons_of_mem _ h))
      exact ⟨p,K,by simp [pk],r,by simp [edges,ed]⟩
theorem owner_lt {s K:Forest} {p z:Nat} (o:s.Ordered) (h:s.Has p K) (m:z∈K.labels) :
    p< z:=by
  induction s with
  | nil => simp at h
  | cons a A rest ih jh =>
    obtain ⟨low,sub⟩:=List.pairwise_cons.mp o
    obtain ⟨oa,orr,_⟩:=List.pairwise_append.mp sub
    rcases has_cons.mp h with ⟨rfl,rfl⟩|h|h
    · exact low _ (List.mem_append_left _ m)
    · exact ih oa h
    · exact jh orr h
end Forest
theorem interval_induction {i j:Nat} {P:Nat→ Prop} (ij:i≤ j) (h:P i)
    (step:∀t,i≤ t → t< j → P t → P (t+1)):P j:=by
  have all:∀t,i≤ t→ t≤ j→ P t:=by
    intro t
    induction t with
    | zero =>
      intro lo _
      have eq:i=0:=by omega
      simpa [eq] using h
    | succ t ih =>
      intro lo hi
      by_cases e:i=t+1
      · simpa [e] using h
      · exact step t (by omega) (by omega) (ih (by omega) (by omega))
  exact all j ij (by omega)
open Forest
namespace Trace
theorem survives_until (H:Trace) {i j x:Nat} (ij:i≤ j) (endClock:j≤ H.n)
    (alive:x∈(H.atTime i).labels) (early:j≤ x):x∈(H.atTime j).labels:=
  interval_induction (P:=fun t=> x∈(H.atTime t).labels) ij alive
    (fun t _ h m=> (H.step t (by omega)).survives m (by omega))
theorem parked_until (H:Trace) {i j w x:Nat} (ij:i≤ j) (endClock:j≤ H.n)
    (atRoot:(H.atTime i).Global w) (early:j≤ w) (lt:w< x)
    (no:∀t,i≤ t→ t< j→¬(H.op t).Far x):(H.atTime j).Parked w x:=by
  have start:=parked_at_root atRoot (H.ordered i (by omega)) lt
  apply interval_induction ij start
  intro t lo hi old
  have live:=H.survives_until lo (by omega) (global_live atRoot) (by omega)
  exact (H.step t (by omega)).parked_step old live (by omega) lt (no t lo hi)
theorem protected_until (H:Trace) {i j p β:Nat} {K:Forest}
    (ij:i≤ j) (endClock:j≤ H.n) (early:j≤ p) (guard:p<β)
    (old:(H.atTime i).Prefix p K) (live:β∈(H.atTime i).labels) (outside:β∉K.labels) :
    (H.atTime j).Prefix p K:=by
  apply interval_induction ij old
  intro t lo hi ft
  have mt:=H.survives_until lo (by omega) live (by omega)
  exact (H.step t (by omega)).prefix_protected ft (H.ordered _ (by omega)) (by omega) guard mt outside
theorem root_switch (H:Trace) {u v t a x b:Nat}
    (uv:u≤ v) (vt:v≤ t) (valid:t≤ H.n) (early:t≤ a)
    (ax:a< x) (xb:x< b) (small:(H.atTime u).Global a)
    (xLive:x∈(H.atTime u).labels)
    (large:b∈(H.atTime v).roots) (returnX:x∈(H.atTime t).roots) :
    ∃f,u≤ f ∧ f< v ∧ (H.op f).Far x:=by
  apply Classical.byContradiction
  intro none
  have pk:=H.parked_until uv (by omega) small (by omega) ax
    (fun t lo hi h=> none ⟨t,lo,hi,h⟩)
  have xv:=H.survives_until uv (by omega) xLive (by omega)
  obtain ⟨p,K,hp,hx,ed⟩:=(H.atTime v).parent_of_hidden xv pk.1
  have px:=owner_lt (H.ordered v (by omega)) hp (root_mem hx)
  have ap:=pk.2 p ed
  have bExt:b∉K.labels:=
    fun m => root_not_below (H.ordered v (by omega)) hp m large
  have start:(H.atTime v).Prefix p K:=⟨.nil,by simpa using hp⟩
  have keep:=H.protected_until vt valid (by omega) (show p< b by omega) start (root_mem large) bExt
  exact keep.hidden (H.ordered t valid) (root_mem hx) returnX
end Trace
end DequeSplay
end
/- BEGIN source module Splay.Calendar -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
def Op.Born (op:Op) (x:Nat):Prop:=op=.push x ∨ op=.pushMax x
theorem Op.Born.root {op:Op} {x:Nat} (h:op.Born x):op.Root x:=
  h.elim Or.inl (fun h=>.inr (.inr h))
namespace Step
theorem keep_of_ne {t a op b x} (e:Step t a op b) (m:x∈a.labels) (ne:t≠x) :
    x∈b.labels:=by
  cases e with
  | push | pushMax => simp [one,labels,m]
  | shift => simpa [one,labels,List.append_assoc] using m
  | pop kids rest =>
    simp only [labels,List.mem_cons] at m
    exact (by simpa using m.resolve_left (Ne.symm ne))
theorem origin {t a op b x} (e:Step t a op b) (m:x∈b.labels) :
    x∈a.labels ∨ op.Born x:=by
  cases e with
  | push y s =>
    simp only [one,labels,List.append_nil,List.mem_cons] at m
    rcases m with rfl|m
    · exact .inr (.inl rfl)
    · exact .inl m
  | pushMax y s =>
    simp only [labels_append,one,labels,List.append_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with m|rfl
    · exact .inl m
    · exact .inr (.inr rfl)
  | shift => exact .inl (by simpa [one,labels,List.append_assoc] using m)
  | pop => exact .inl (by simp [labels] at m ⊢; exact .inr m)
theorem born {t a op b x} (e:Step t a op b) (h:op.Born x) :
    t< x ∧ x∉a.labels ∧ x∈b.labels:=by
  cases e with
  | push y s future small =>
    have eq:y=x:=by simpa [Op.Born] using h
    subst x; exact ⟨future,fun m=> Nat.lt_irrefl _ (small _ m),by simp [one,labels]⟩
  | pushMax y s future big =>
    have eq:y=x:=by simpa [Op.Born] using h
    subst x; exact ⟨future,fun m=> Nat.lt_irrefl _ (big _ m),by simp [one,labels]⟩
  | shift | pop => simp [Op.Born] at h
theorem min_born_lt {t a b x y} (s:Step t a (.push x) b) (m:y∈a.labels):x< y:=by
  cases s with
  | push _ _ _ small => exact small _ m
end Step
namespace Trace
def Tag (H:Trace) (t x f:Nat):Prop:=
  f< t ∧ (H.op f).Root x ∧ ∀u,f< u → u< t → ¬(H.op u).Root x
theorem live_before_death (H:Trace) {t x} (v:t≤ H.n) (m:x∈(H.atTime t).labels):t≤ x:=by
  apply Nat.le_of_not_gt; intro old
  have hn:=interval_induction (P:=fun j=> x∈(H.atTime j).labels) v m
    (fun j lo hi current=>(H.step j hi).keep_of_ne current (by omega))
  simp [H.finish,labels] at hn
theorem exists_birth (H:Trace) {t x} (v:t≤ H.n) (m:x∈(H.atTime t).labels) :
    ∃b,b< t ∧ (H.op b).Born x:=by
  induction t with
  | zero => simp [H.start,labels] at m
  | succ t ih =>
    rcases (H.step t (by omega)).origin m with m|b
    · obtain ⟨b,h,born⟩:=ih (by omega) m
      exact ⟨b,by omega,born⟩
    · exact ⟨t,by omega,b⟩
theorem tag_after (H:Trace) {x i j} (ij:i< j) (hit:(H.op i).Root x) :
    ∃f,i≤ f ∧ H.Tag j x f:=by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases atEnd:(H.op j).Root x
    · exact ⟨j,by omega,by omega,atEnd,fun u l r=> by omega⟩
    · have lt:i< j:=by
        apply Nat.lt_of_le_of_ne (by omega)
        rintro rfl; exact atEnd hit
      obtain ⟨f,lo,proper,hf,no⟩:=ih lt
      refine ⟨f,lo,by omega,hf,?_⟩
      intro u hfu hu
      by_cases eq:u=j
      · simpa [eq] using atEnd
      · exact no _ hfu (by omega)
theorem tag_exists (H:Trace) {x t} (v:t≤ H.n) (m:x∈(H.atTime t).labels) :
    ∃f,H.Tag t x f:=by
  obtain ⟨b,hb,e⟩:=H.exists_birth v m
  obtain ⟨f,_,tag⟩:=H.tag_after hb e.root
  exact ⟨f,tag⟩
theorem tag_unique (H:Trace) {t x f g} (hf:H.Tag t x f) (hg:H.Tag t x g):f=g:=by
  obtain ⟨ft,hitf,nf⟩:=hf; obtain ⟨gt,hitg,ng⟩:=hg
  have h1:¬f< g:=fun lt=> nf g lt gt hitg
  have h2:¬g< f:=fun lt=> ng f lt ft hitf
  omega
theorem increasing_tags (H:Trace) {t p x a f} (v:t≤ H.n) (px:p< x)
    (pRoot:p∈(H.atTime t).roots) (xRoot:x∈(H.atTime t).roots)
    (ha:H.Tag t p a) (hf:H.Tag t x f):a< f ∧ (H.op f).Far x:=by
  have pt:=H.live_before_death v (root_mem pRoot)
  obtain ⟨at',ea,_⟩:=ha
  have globalP:=(H.step a (by omega)).root_after ea
  obtain ⟨g,lo,hi,far⟩:=H.global_witness (by omega:a+1≤ t) v globalP pt px xRoot
  obtain ⟨ft,ef,no⟩:=hf
  have gf:g≤ f:=Nat.le_of_not_gt (fun h=> no _ h hi (.inr far))
  have pl:=H.survives_until (by omega:a+1≤ f) (by omega) (global_live globalP) (by omega)
  refine ⟨by omega,?_⟩
  rcases ef with ep|far
  · have e:=H.step f (by omega)
    rw [ep] at e
    have:=e.min_born_lt pl
    omega
  · exact far
end Trace
end DequeSplay
end
/- BEGIN source module Splay.CaptureSeal -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Forest
def Consecutive (s:Forest) (p z:Nat):Prop:=
  ∃pre P Z post,s=pre++cons p P (cons z Z post)
theorem links_consecutive {s:Forest} {p z} (m:(p,z)∈s.links):s.Consecutive p z:=by
  induction s using pairOff.induct with
  | case1 | case2 => simp [links] at m
  | case3 a A b B rest ih =>
    rcases List.mem_cons.mp m with eq|later
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
      exact ⟨.nil,A,B,rest,rfl⟩
    · obtain ⟨pre,P,Z,post,eq⟩:=ih later
      exact ⟨cons a A (cons b B pre),P,Z,post,by rw [eq]; rfl⟩
theorem Consecutive.interior {s:Forest} {p z} (c:s.Consecutive p z)
    (o:s.Ordered) :
    p∈s.roots ∧ z∈s.roots ∧ p< z ∧
    ∃P,s.Has p P ∧ z∉P.labels ∧
      ∀x,x∈s.labels → p< x → x< z → x∈P.labels:=by
  obtain ⟨pre,P,Z,post,rfl⟩:=c
  have ord:(pre.labels++p::(P.labels++z::(Z.labels++post.labels))).Pairwise (·<·):=by
    simpa only [Ordered,labels_append,labels] using o
  obtain ⟨_,rest,lower⟩:=List.pairwise_append.mp ord
  obtain ⟨fromP,tail⟩:=List.pairwise_cons.mp rest
  obtain ⟨_,lastPart,privateLt⟩:=List.pairwise_append.mp tail
  have fromZ:=(List.pairwise_cons.mp lastPart).1
  refine ⟨by simp [roots],by simp [roots],fromP z (by simp),P,by simp,?_,?_⟩
  · intro m
    exact Nat.lt_irrefl _ (privateLt z m z List.mem_cons_self)
  · intro x m px xz
    simp only [labels_append,labels,List.mem_append,List.mem_cons] at m
    rcases m with m|rfl|m|rfl|m
    · have:=lower x m p List.mem_cons_self; omega
    · omega
    · exact m
    · omega
    · have:=fromZ x (List.mem_append.mpr m); omega
end Forest
namespace Step
theorem between_origin {t a b op p x z} (s:Step t a op b)
    (pLive:p∈a.labels) (zLive:z∈a.labels) (px:p< x) (xz:x< z)
    (xLive:x∈b.labels):x∈a.labels:=by
  rcases s.origin xLive with m|birth
  · exact m
  · rcases birth with eq|eq
    · subst op
      have:=s.min_born_lt pLive; omega
    · subst op
      cases s with
      | pushMax _ _ _ big => have:=big z zLive; omega
end Step
namespace Trace
def Capture (H:Trace) (v p z:Nat):Prop:=(p,z)∈H.pairs v
theorem capture_path (H:Trace) {v p z} (pair:H.Capture v p z) :
    (H.atTime v).Consecutive p z:=by
  unfold Capture pairs at pair
  cases hop:H.op v <;> rw [hop] at pair <;> try simp at pair
  cases sf:H.atTime v with
  | nil => simp [sf] at pair
  | cons a A rest =>
    simp only [sf] at pair
    obtain ⟨pre,P,Z,post,eq⟩:=links_consecutive pair
    exact ⟨cons a A pre,P,Z,post,by rw [eq]; rfl⟩
theorem between_cut (H:Trace) {i j p x z} (ij:i≤ j) (valid:j≤ H.n)
    (early:j≤ p) (px:p< x) (xz:x< z) (pLive:p∈(H.atTime i).labels)
    (zLive:z∈(H.atTime i).labels) (xLive:x∈(H.atTime j).labels) :
    x∈(H.atTime i).labels:=by
  have walk:=interval_induction (P:=fun k=> x∈(H.atTime k).labels → x∈(H.atTime i).labels)
    ij (fun h=> h) (fun k ik kj old m=> old <| (H.step k (by omega)).between_origin
      (H.survives_until ik (by omega) pLive (by omega))
      (H.survives_until ik (by omega) zLive (by omega)) px xz m)
  exact walk xLive
theorem capture_seals (H:Trace) {v p x z t} (pair:H.Capture v p z)
    (vt:v≤ t) (valid:t≤ H.n) (early:t≤ p) (px:p< x) (xz:x< z) :
    x∉(H.atTime t).roots:=by
  obtain ⟨pr,zr,_,K,own,outside,interior⟩:=
    (H.capture_path pair).interior (H.ordered v (by omega))
  intro xr
  have old:=H.between_cut vt valid early px xz (root_mem pr) (root_mem zr) (root_mem xr)
  have kept:(H.atTime v).Prefix p K:=⟨.nil,by simpa using own⟩
  have hidden:=H.protected_until vt valid early (show p< z by omega) kept (root_mem zr) outside
  exact hidden.hidden (H.ordered t valid) (interior x old px xz) xr
end Trace
end DequeSplay
end
/- BEGIN source module Splay.SyntheticRows -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Trace
structure Receipt (H:Trace) where
  donor:Nat
  target:Nat
  acquire:Nat
  date:Nat
  valid:donor< H.n
  before:acquire< donor
  pair:H.Capture acquire donor target
  tagOnCapture:H.Tag acquire target date
  released:target∈(H.atTime (donor+1)).roots
  tagOnRelease:H.Tag (donor+1) target date
theorem Receipt.target_after {H:Trace} (z:H.Receipt):z.donor< z.target:=
  (H.capture_path z.pair).interior (H.ordered _ (by have:=z.before; have:=z.valid; omega)) |>.2.2.1
theorem Receipt.far {H:Trace} (z:H.Receipt):(H.op z.date).Far z.target:=by
  obtain ⟨pr,xr,lt,_⟩:=(H.capture_path z.pair).interior
    (H.ordered z.acquire (by have:=z.before; have:=z.valid; omega))
  obtain ⟨a,tag⟩:=H.tag_exists (by have:=z.before; have:=z.valid; omega) (root_mem pr)
  exact (H.increasing_tags (by have:=z.before; have:=z.valid; omega)
    lt pr xr tag z.tagOnCapture).2
theorem below_later_tag (H:Trace) {t x f y g} (valid:t≤ H.n)
    (tag:H.Tag t x f) (fg:f< g) (gt:g< t) (ey:(H.op g).Root y)
    (early:t≤ y) (visible:x∈(H.atTime t).roots):x< y:=by
  rcases Nat.lt_trichotomy x y with h|eq|yx
  · exact h
  · subst y; exact (tag.2.2 g fg gt ey).elim
  · have gy:=(H.step g (by omega)).root_after ey
    obtain ⟨u,lo,hi,far⟩:=H.global_witness (by omega:g+1≤ t) valid gy early yx visible
    exact (tag.2.2 u (by omega) hi (.inr far)).elim
theorem receipt_straddles {H:Trace} (x y:H.Receipt)
    (later:x.donor< y.donor) (order:x.date< y.date) (old:y.date< x.donor)
    (notDead:y.donor< x.target):x.donor< y.acquire:=by
  have valid:=x.valid
  have targetAfter:=y.target_after
  have xy:=H.below_later_tag (by omega) x.tagOnRelease order (by omega)
    y.tagOnCapture.2.1 (by omega) x.released
  apply Nat.lt_of_not_ge
  intro bad
  exact H.capture_seals y.pair (by omega:y.acquire≤ x.donor+1)
    (by omega) (by omega) notDead xy x.released
theorem straddle_bound {α:Type} (row:List α) (v f:α→ Nat) (s k:Nat)
    (order:row.Pairwise (fun a b=> v a< v b))
    (straddle:∀a∈row,f a< s ∧ s< v a)
    (lag:∀a∈row,(row.filter (fun b=> decide (f a< v b ∧ v b< v a))).length< k) :
    row.length≤ k:=by
  cases row with
  | nil => simp
  | cons a rest =>
    let all:=a::rest
    have nonempty:all≠[]:=by simp [all]
    let z:=all.getLast nonempty
    have zmem:z∈all:=List.getLast_mem nonempty
    have lastSplit:all.dropLast++[z]=all:=List.dropLast_concat_getLast nonempty
    have same:(all.filter (fun b=> decide (f z< v b ∧ v b< v z)))=all.dropLast:=by
      have l:∀b∈all.dropLast,f z< v b ∧ v b< v z:=by
        intro b mb
        have whole:b∈all:=by rw [←lastSplit]; simp [mb]
        have ord:(all.dropLast++[z]).Pairwise (fun a b=> v a< v b):=by rw [lastSplit]; exact order
        have smaller:=(List.pairwise_append.mp ord).2.2
        exact ⟨Nat.lt_trans (straddle z zmem).1 (straddle b whole).2,smaller b mb z (by simp)⟩
      have exactLeft:all.dropLast.filter (fun b=> decide (f z< v b ∧ v b< v z))=all.dropLast:=
        List.filter_eq_self.mpr (by intro b mb; simpa using l b mb)
      calc
        _ = (all.dropLast++[z]).filter (fun b=> decide (f z< v b ∧ v b< v z)):=
          congrArg (List.filter _) lastSplit.symm
        _ = all.dropLast:=by rw [List.filter_append,exactLeft]; simp
    have bound:=lag z zmem
    change (all.filter _).length< k at bound
    rw [same] at bound
    have sz:=congrArg List.length lastSplit
    simp only [List.length_append,List.length_singleton] at sz
    change all.length≤ k
    omega
end Trace
end DequeSplay
end
/- BEGIN source module Splay.ActualLag -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Trace
abbrev PairCode:=Σ _t:ℕ,ℕ × ℕ
def Receipt.pairCode {H:Trace} (e:H.Receipt):PairCode:=
  ⟨e.acquire,(e.donor,e.target)⟩
theorem Receipt.pairCode_inj (H:Trace):Function.Injective (@Receipt.pairCode H):=by
  intro a b eq
  have ac:a.acquire=b.acquire:=congrArg Sigma.fst eq
  have pr:(a.donor,a.target)=(b.donor,b.target):=congrArg (fun v:PairCode => v.2) eq
  have dt:=H.tag_unique a.tagOnCapture (by simpa only [ac,(Prod.mk.inj pr).2] using b.tagOnCapture)
  cases a; cases b
  simp_all
def pairPool (H:Trace):=(Finset.range H.n).sigma (fun t => (H.pairs t).toFinset)
theorem Receipt.in_pool {H:Trace} (e:H.Receipt):e.pairCode∈H.pairPool:=by
  exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (lt_trans e.before e.valid),
    List.mem_toFinset.mpr e.pair⟩
noncomputable instance receiptFinite (H:Trace):Fintype H.Receipt:=by
  classical
  let embed (e:H.Receipt):↥H.pairPool:=⟨e.pairCode,e.in_pool⟩
  exact Fintype.ofInjective embed (fun a b eq => Receipt.pairCode_inj H (congrArg Subtype.val eq))
noncomputable def Receipt.lagRows {H:Trace} (e:H.Receipt):Finset ℕ:=by
  classical
  exact (Finset.range H.n).filter (fun u => e.date< u ∧ u< e.acquire ∧ ∃ z,H.Capture u e.donor z)
noncomputable def Receipt.trueLag {H:Trace} (e:H.Receipt):=e.lagRows.card
theorem Receipt.lagRows_iff {H:Trace} (e:H.Receipt) {u:ℕ} :
    u∈e.lagRows ↔ u< H.n ∧ e.date< u ∧ u< e.acquire ∧ ∃z,H.Capture u e.donor z:=by
  classical
  simp [Receipt.lagRows,Finset.mem_filter]
theorem paths_at_pair_rows (H:Trace) (u:ℕ) (occurs:H.pairs u ≠ []) :
    (H.atTime u).roots.length ≤ 2*(H.pairs u).length+2:=by
  cases op:H.op u <;> cases st:H.atTime u <;>
    simp [pairs,op,st,Forest.roots] at occurs ⊢
  case pop.cons s x cs rs =>
    rw [Forest.links_length]
    omega
theorem true_lag_moment_of_snapshots (H:Trace) (receipts:Finset H.Receipt)
    (pairsAtCut:ℕ → ℕ → List (ℕ × ℕ)) (B:ℕ)
    (visible:∀e∈receipts,∀ u∈e.lagRows,(e.donor,e.target)∈pairsAtCut u e.acquire)
    (tariff:∀u< H.n,H.pairs u ≠ [] →
      ((List.range H.n).map (fun t=>(pairsAtCut u t).length)).sum ≤ B*(H.atTime u).roots.length) :
    (∑ e∈receipts,e.trueLag) ≤ (2*B)*(H.cost+H.n):=by
  classical
  let rows:=Finset.range H.n
  let used (u:ℕ):=receipts.filter (fun e=> u∈e.lagRows)
  have natRange:(List.range H.n).toFinset=rows:=by ext u; simp [rows]
  have shift (e:H.Receipt):(∑u∈rows,if u∈e.lagRows then 1 else 0) = e.trueLag:=by
    rw [← Finset.sum_filter]
    have eq:rows.filter (fun u=> u∈e.lagRows)=e.lagRows:=by
      ext u
      exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=> Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((e.lagRows_iff.mp h).1),h⟩⟩
    simp [eq,Receipt.trueLag]
  have mass:(∑ e∈receipts,e.trueLag) = ∑u∈rows,(used u).card:=by
    calc
      _ = ∑e∈receipts,∑u∈rows,if u∈e.lagRows then 1 else 0:=Finset.sum_congr rfl (fun e _=>(shift e).symm)
      _ = _:=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        simp [used]
  have per (u:ℕ) (hu:u∈rows):(used u).card ≤ B*(2*(H.pairs u).length+2):=by
    by_cases ne:(used u).Nonempty
    · obtain ⟨e,he⟩:=ne
      obtain ⟨_,_,_,z,k⟩:=e.lagRows_iff.mp (Finset.mem_filter.mp he).2
      have has:H.pairs u ≠ []:=List.ne_nil_of_mem k
      let target:=rows.sigma (fun t=>(pairsAtCut u t).toFinset)
      have injection:=Finset.card_le_card_of_injOn (s:=used u) (t:=target) Receipt.pairCode (by
        intro d hd
        obtain ⟨dr,tick⟩:=Finset.mem_filter.mp hd
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (lt_trans d.before d.valid),
          List.mem_toFinset.mpr (visible d dr u tick)⟩) (by
        intro a _ b _ eq
        exact Receipt.pairCode_inj H eq)
      have atoms:target.card ≤ ∑t∈rows,(pairsAtCut u t).length:=by
        rw [Finset.card_sigma]
        exact Finset.sum_le_sum (fun t _ => List.toFinset_card_le _)
      have tar:=tariff u (Finset.mem_range.mp hu) has
      have identical:(∑t∈rows,(pairsAtCut u t).length) =
          ((List.range H.n).map (fun t=>(pairsAtCut u t).length)).sum:=by
        simpa only [natRange] using List.sum_toFinset (fun t=>(pairsAtCut u t).length) (List.nodup_range (n:=H.n))
      rw [← identical] at tar
      exact injection.trans (atoms.trans (tar.trans (Nat.mul_le_mul_left B (paths_at_pair_rows H u has))))
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have all:=Finset.sum_le_sum per
  rw [← Finset.mul_sum] at all
  have exactCost:(∑t∈rows,(H.pairs t).length)=H.cost:=by
    simpa only [natRange,cost] using List.sum_toFinset (fun t=>(H.pairs t).length) (List.nodup_range (n:=H.n))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,exactCost] at all
  simpa [mass,rows,Finset.sum_const,nsmul_eq_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,
    Nat.mul_left_comm] using all
end Trace
end DequeSplay
end
/- BEGIN source module Splay.CohortBudget -/
section
variable {α β γ:Type _}
namespace DequeSplay.CohortBudget
def bill {α:Type} (xs:List α) (f:α → Nat):Nat:=(xs.map f).sum
@[simp] theorem bill_nil {α:Type} (f:α → Nat):bill [] f = 0:=rfl
@[simp] theorem bill_cons {α:Type} (x:α) (xs:List α) (f:α → Nat) :
    bill (x::xs) f = f x + bill xs f:=rfl
theorem bill_mono {α:Type} {xs:List α} {f g:α → Nat}
    (bound:∀ x ∈ xs,f x ≤ g x):bill xs f ≤ bill xs g:=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (bound x (by simp)) (ih (fun a ha => bound a (by simp [ha])))
theorem bill_add {α:Type} (xs:List α) (f g:α → Nat) :
    bill xs (fun x => f x + g x) = bill xs f + bill xs g:=by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [bill_cons,ih]; omega
theorem bill_mul {α:Type} (k:Nat) (xs:List α) (f:α → Nat) :
    bill xs (fun x => k * f x) = k * bill xs f:=by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [bill_cons,ih,Nat.mul_add]
theorem bill_sublist {α:Type} {xs ys:List α} (sub:xs.Sublist ys) (f:α → Nat) :
    bill xs f ≤ bill ys f:=by
  induction sub with
  | slnil => simp
  | cons a h ih => simp only [bill_cons]; omega
  | cons_cons a h ih => simp only [bill_cons]; omega
def adj:List Nat → List (Nat × Nat)
  | [] | [_] => []
  | a::b::xs => (a,b)::adj (b::xs)
def nongrowth (h:Nat → Nat) (e:Nat × Nat):Nat:=if h e.2 ≤ h e.1 then 1 else 0
def rise (h:Nat → Nat) (e:Nat × Nat):Nat:=h e.2 - h e.1
def drop (h:Nat → Nat) (e:Nat × Nat):Nat:=h e.1 - h e.2
def capped (h:Nat → Nat) (p x:Nat):Nat:=min (h p) (h x)
theorem rises_with_head (f:Nat → Nat) (H:Nat) (a:Nat) (xs:List Nat)
    (bound:∀ x ∈ a::xs,f x ≤ H) :
    bill (adj (a::xs)) (rise f) + f a ≤ H + bill (adj (a::xs)) (drop f):=by
  induction xs generalizing a with
  | nil => simpa [adj] using bound a (by simp)
  | cons b bs ih =>
    have i:=ih b (fun x hx => bound x (by simp at hx ⊢; tauto))
    simp only [adj,bill_cons,rise,drop] at i ⊢
    omega
theorem row_rises (h:Nat → Nat) (p:Nat) (xs:List Nat) :
    bill (adj xs) (rise (capped h p)) ≤ h p + bill (adj xs) (drop (capped h p)):=by
  cases xs with
  | nil => simp [adj]
  | cons a xs =>
    have i:=rises_with_head (capped h p) (h p) a xs (fun _ _ => Nat.min_le_left _ _)
    omega
theorem switch_drop (h:Nat → Nat) (p x y:Nat) :
    capped h y p - capped h y x = rise (capped h p) (x,y):=by
  simp only [capped,rise]; omega
theorem all_age_row (h:Nat → Nat) (p:Nat) {pairs:List (Nat × Nat)} {xs:List Nat}
    (inside:pairs.Sublist (adj xs)) :
    bill pairs (fun e => capped h e.2 p - capped h e.2 e.1) ≤
      h p + bill (adj xs) (drop (capped h p)):=by
  have eq:(fun e:Nat × Nat => capped h e.2 p - capped h e.2 e.1) = rise (capped h p):=by
    funext e; exact switch_drop h p e.1 e.2
  rw [eq]
  exact (bill_sublist inside _).trans (row_rises h p xs)
theorem every_transition (f:Nat → Nat) (xs:List Nat) :
    (adj xs).length ≤ bill (adj xs) (rise f) + bill (adj xs) (nongrowth f):=by
  have per (l:List (Nat × Nat)):l.length ≤ bill l (rise f) + bill l (nongrowth f):=by
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.length_cons,bill_cons,rise,nongrowth]
      split <;> omega
  exact per _
theorem column (h:Nat → Nat) (y:Nat) (owners:List Nat) :
    owners.length ≤ 1 + h y + bill (adj owners) (nongrowth (capped h y)) +
      bill (adj owners) (drop (capped h y)):=by
  have len:owners.length ≤ 1+(adj owners).length:=by
    induction owners using adj.induct with
    | case1 => decide
    | case2 => simp [adj]
    | case3 a b tail ih => simp only [adj,List.length_cons] at *; omega
  have one:=every_transition (capped h y) owners
  have rows:=row_rises h y owners
  omega
theorem ordinary_grows {h:Nat → Nat} {p x y:Nat}
    (prev:h p < h x) (now:h x < h y):capped h y p < capped h y x:=by
  simp only [capped]; omega
theorem ordinary_nongrowth (h:Nat → Nat) (p x y:Nat) :
    nongrowth (capped h y) (p,x) ≤ nongrowth h (p,x) + nongrowth h (x,y):=by
  change (if capped h y x ≤ capped h y p then 1 else 0) ≤
    (if h x ≤ h p then 1 else 0) + (if h y ≤ h x then 1 else 0)
  by_cases e:capped h y x ≤ capped h y p
  · rw [if_pos e]
    by_cases hx:h x ≤ h p
    · rw [if_pos hx]; omega
    · have hy:h y ≤ h x:=by
        by_contra! z
        exact (Nat.not_lt_of_ge e) (ordinary_grows (Nat.lt_of_not_ge hx) z)
      rw [if_pos hy]; omega
  · rw [if_neg e]; exact Nat.zero_le _
def columnMass (columns:List (Nat × List Nat)):Nat:=bill columns (fun c => c.2.length)
def columnFailures (h:Nat → Nat) (columns:List (Nat × List Nat)):Nat:=
  bill columns (fun c => bill (adj c.2) (nongrowth (capped h c.1)))
def columnDrops (h:Nat → Nat) (columns:List (Nat × List Nat)):Nat:=
  bill columns (fun c => bill (adj c.2) (drop (capped h c.1)))
theorem column_mass_bound (h:Nat → Nat) (columns:List (Nat × List Nat)) :
    columnMass columns ≤ bill columns (fun c => 1+h c.1) + columnFailures h columns +
      columnDrops h columns:=by
  induction columns with
  | nil => simp [columnMass,columnFailures,columnDrops]
  | cons c cs ih =>
    have one:=column h c.1 c.2
    simp only [columnMass,columnFailures,columnDrops,bill_cons] at ih ⊢
    omega
end DequeSplay.CohortBudget
end
/- BEGIN source module Splay.CohortBudgetTariff -/
section
variable {α β γ:Type _}
namespace DequeSplay.CohortBudget
private theorem cube_cost (n:Nat):(n+1)^3 ≤ 64 * 2^n:=by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases small:n<3
    · interval_cases n <;> decide
    · obtain ⟨k,rfl⟩:∃ k,n = 3 + k:=⟨n-3,by omega⟩
      have step:(3+k+1+1)^3 ≤ 2*(3+k+1)^3:=by nlinarith [Nat.zero_le (k^2),Nat.zero_le (k^3)]
      calc
        _ ≤ 2*(3+k+1)^3:=step
        _ ≤ 2*(64*2^(3+k)):=Nat.mul_le_mul_left 2 ih
        _ = _:=by rw [pow_succ]; ring
theorem round_tariff (A F d h:Nat) (height:2^h ≤ 1+F) :
    A*(1+h)*(2+(1+d).log2) ≤ d+(A*(128*A+256)+1)*(1+F):=by
  let l:=(1+d).log2
  have floor:2^l ≤ 1+d:=Nat.log2_self_le (by omega)
  have hl:h+1 ≤ 1+F:=by have:=Nat.lt_two_pow_self (n:=h); omega
  change A*(1+h)*(2+l) ≤ _
  by_cases small:l ≤ h
  · have quad:(h+1)*(h+2) ≤ 2*(h+1)^3:=by nlinarith [Nat.zero_le (h^2),Nat.zero_le (h^3)]
    have h1:(1+h)*(2+l) ≤ 128*(1+F):=by
      calc
        _ ≤ (h+1)*(h+2):=Nat.mul_le_mul (by omega) (by omega)
        _ ≤ 2*(h+1)^3:=quad
        _ ≤ 2*(64*2^h):=Nat.mul_le_mul_left 2 (cube_cost h)
        _ ≤ 128*(1+F):=by omega
    have h2:=Nat.mul_le_mul_left A h1
    nlinarith [Nat.zero_le (A^2*F),Nat.zero_le (A^2),Nat.zero_le (A*F)]
  · by_cases little:l < 128*A+1
    · have h1:=Nat.mul_le_mul (by omega:1+h ≤ 1+F) (by omega:2+l ≤ 128*A+2)
      have h2:=Nat.mul_le_mul_left A h1
      nlinarith [Nat.zero_le (A*F)]
    · have q:128*A*(l+1)^2 ≤ (l+1)^3:=by
        calc
          _ ≤ (l+1)*(l+1)^2:=Nat.mul_le_mul_right _ (by omega)
          _ = _:=by ring
      have h1:64*(A*(1+h)*(2+l)) ≤ 128*A*(l+1)^2:=by
        have b:=Nat.mul_le_mul_left (64*A*(l+1)) (by omega:2+l ≤ 2*(l+1))
        have a:=Nat.mul_le_mul_right (2+l) (Nat.mul_le_mul_left (64*A) (by omega:1+h ≤ l+1))
        nlinarith
      have cubic:=cube_cost l
      have enough:A*(1+h)*(2+l) ≤ 1+d:=by omega
      have h2:1 ≤ (A*(128*A+256)+1)*(1+F):=Nat.mul_pos (by omega) (by omega)
      omega
end DequeSplay.CohortBudget
end
/- BEGIN source module Splay.CohortBudgetLedger -/
section
variable {α β γ:Type _}
namespace DequeSplay.CohortBudget
theorem bill_perm {α:Type} {xs ys:List α} (pr:xs.Perm ys) (f:α → Nat) :
    bill xs f = bill ys f:=(pr.map f).sum_eq
theorem bill_subperm {α:Type} {xs ys:List α} (pr:xs.Subperm ys) (f:α → Nat) :
    bill xs f ≤ bill ys f:=by
  obtain ⟨zs,eq,sub⟩:=List.subperm_iff.mp pr
  exact (bill_sublist sub f).trans_eq (bill_perm eq f)
@[simp] theorem bill_append {α:Type} (xs ys:List α) (f:α → Nat) :
    bill (xs++ys) f = bill xs f + bill ys f:=by simp [bill]
theorem bill_flatMap {α β:Type} (xs:List α) (g:α → List β) (f:β → Nat) :
    bill (xs.flatMap g) f = bill xs (fun x => bill (g x) f):=by
  induction xs with | nil => rfl | cons x xs ih => simp [ih]
theorem bill_map {α β:Type} (xs:List α) (g:α → β) (f:β → Nat) :
    bill (xs.map g) f = bill xs (fun x => f (g x)):=by simp [bill,List.map_map,Function.comp_def]
theorem bill_replicate {α:Type} (a:Nat) (x:α) (f:α → Nat) :
    bill (List.replicate a x) f = a*f x:=by simp [bill]
structure OwnerStep where
  old:Nat
  next:Nat
  target:Nat
  deriving DecidableEq,Repr
def OwnerStep.low (h:Nat → Nat) (e:OwnerStep):=
  nongrowth (capped h e.target) (e.old,e.next)
def OwnerStep.loss (h:Nat → Nat) (e:OwnerStep):=
  drop (capped h e.target) (e.old,e.next)
def OwnerStep.current (e:OwnerStep):=(e.next,e.target)
def OwnerStep.sister (e:OwnerStep):=(e.old,e.next)
def steps (columns:List (Nat × List Nat)):List OwnerStep:=
  columns.flatMap (fun c => (adj c.2).map (fun e => ⟨e.1,e.2,c.1⟩))
theorem step_scores (h:Nat → Nat) (columns:List (Nat × List Nat)) :
    bill (steps columns) (OwnerStep.low h) = columnFailures h columns ∧
    bill (steps columns) (OwnerStep.loss h) = columnDrops h columns:=by
  constructor <;> simp [steps,bill_flatMap,bill_map,columnFailures,columnDrops,OwnerStep.low,OwnerStep.loss]
structure ActiveRound where
  members:List Nat
  ordinary:List (Nat × Nat)
  ordered:ordinary.Sublist (adj members)
structure Release where
  donor:Nat
  children:List Nat
  rounds:List ActiveRound
def Release.ordinary (r:Release):List OwnerStep:=
  r.rounds.flatMap (fun a => a.ordinary.map (fun xy => ⟨r.donor,xy.1,xy.2⟩))
def Release.descents (h:Nat → Nat) (r:Release):=
  bill r.rounds (fun a => bill (adj a.members) (drop (capped h r.donor)))
def Release.roundFee (h:Nat → Nat) (r:Release):=(1+r.rounds.length)*h r.donor
theorem Release.ordinary_loss (h:Nat → Nat) (r:Release) :
    bill r.ordinary (OwnerStep.loss h) ≤ r.rounds.length*h r.donor + r.descents h:=by
  simp only [Release.ordinary,Release.descents,bill_flatMap,bill_map]
  have go (xs:List ActiveRound) :
      bill xs (fun a => bill a.ordinary (fun xy => OwnerStep.loss h ⟨r.donor,xy.1,xy.2⟩)) ≤
        xs.length*h r.donor + bill xs (fun a => bill (adj a.members) (drop (capped h r.donor))):=by
    induction xs with
    | nil => simp
    | cons a as ih =>
      have edge:=all_age_row h r.donor a.ordered
      simp only [bill_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      change bill a.ordinary (fun xy => capped h xy.2 r.donor - capped h xy.2 xy.1) + _ ≤ _
      omega
  exact go _
def exitCopies (B:Nat) (releases:List Release):List Nat:=
  releases.flatMap (fun r => List.replicate (B*(1+r.rounds.length)) r.donor)
theorem all_negative (h:Nat → Nat) (B:Nat)
    (columns:List (Nat × List Nat)) (rs:List Release) (exits:List OwnerStep)
    (cover:(steps columns).Subperm ((rs.flatMap Release.ordinary) ++ exits))
    (external:(exits.map OwnerStep.old).Subperm (exitCopies B rs)) :
    columnDrops h columns ≤ (B+1)*bill rs (Release.roundFee h) + bill rs (Release.descents h):=by
  rw [←(step_scores h columns).2]
  have cov:=bill_subperm cover (OwnerStep.loss h)
  rw [bill_append,bill_flatMap] at cov
  have x1:bill exits (OwnerStep.loss h) ≤ bill (exits.map OwnerStep.old) h:=by
    rw [bill_map]
    apply bill_mono
    intro e _
    simp only [OwnerStep.loss,drop,capped]
    omega
  have x2:=bill_subperm external h
  simp only [exitCopies,bill_flatMap,bill_replicate,Nat.mul_assoc] at x2
  rw [bill_mul] at x2
  have oo:=bill_mono (xs:=rs) (fun r _ => r.ordinary_loss h)
  rw [bill_add] at oo
  have less:bill rs (fun r => r.rounds.length*h r.donor) ≤ bill rs (Release.roundFee h):=by
    apply bill_mono; intro r _; simp [Release.roundFee,Nat.add_mul]
  change bill (exits.map OwnerStep.old) h ≤ B * bill rs (Release.roundFee h) at x2
  nlinarith only [cov,x1,x2,oo,less]
theorem young_failures (h:Nat → Nat) (a:Nat)
    (columns:List (Nat × List Nat)) (raw:List (Nat × Nat)) (young rest:List OwnerStep)
    (cover:(steps columns).Subperm (young++rest))
    (newUse:(young.map OwnerStep.current).Subperm raw)
    (sisterUse:(young.map OwnerStep.sister).Subperm ((List.replicate a raw).flatten)) :
    columnFailures h columns ≤ (a+1)*bill raw (nongrowth h) + rest.length:=by
  have cov:=bill_subperm cover (OwnerStep.low h)
  rw [(step_scores h columns).1,bill_append] at cov
  have tail:bill rest (OwnerStep.low h) ≤ rest.length:=by
    clear cover cov
    induction rest with
    | nil => simp
    | cons e es ih =>
      have one:OwnerStep.low h e ≤ 1:=by unfold OwnerStep.low nongrowth; split <;> omega
      simp only [bill_cons,List.length_cons]
      omega
  have youngCost:=bill_mono (xs:=young) (fun e _ => ordinary_nongrowth h e.old e.next e.target)
  rw [bill_add] at youngCost
  have new:=bill_subperm newUse (nongrowth h)
  have sister:=bill_subperm sisterUse (nongrowth h)
  rw [bill_map] at new sister
  have copies:bill ((List.replicate a raw).flatten) (nongrowth h) = a*bill raw (nongrowth h):=by
    clear sisterUse sister
    induction a with
    | zero => simp
    | succ a ih =>
      simp only [List.replicate_succ,List.flatten_cons,bill_append,ih,Nat.succ_mul]
      omega
  rw [copies] at sister
  change bill young (OwnerStep.low h) ≤
    bill young (fun e => nongrowth h (e.old,e.next)) + bill young (fun e => nongrowth h (e.next,e.target)) at youngCost
  simp only [OwnerStep.current,OwnerStep.sister] at sister new
  nlinarith only [cov,tail,youngCost,sister,new]
end DequeSplay.CohortBudget
end
/- BEGIN source module Splay.CohortBudgetDyadic -/
section
variable {α β γ:Type _}
namespace DequeSplay.CohortBudget
def rank (F:Nat → Nat) (x:Nat):=(1+F x).log2
def targets (F:Nat → Nat) (n j:Nat):=(List.range n).filter (fun x => rank F x == j)
def donors (F:Nat → Nat) (n j:Nat):=(List.range n).filter (fun x => decide (j ≤ rank F x))
theorem bill_swap {α β:Type} (xs:List α) (ys:List β) (f:α → β → Nat) :
    bill xs (fun x => bill ys (f x)) = bill ys (fun y => bill xs (fun x => f x y)):=by
  induction xs with
  | nil => simp [bill]
  | cons a xs ih =>
    simp only [bill_cons,ih]
    exact (bill_add ys (f a) (fun y => bill xs (fun x => f x y))).symm
theorem bill_filter {α:Type} (xs:List α) (f:α → Nat) (pred:α → Bool) :
    bill (xs.filter pred) f = bill xs (fun x => if pred x then f x else 0):=by
  induction xs with
  | nil => simp
  | cons a xs ih => cases ha:pred a <;> simp [ha,ih]
theorem filter_len {α:Type} (xs:List α) (pred:α → Bool) :
    (xs.filter pred).length = bill xs (fun x => if pred x then 1 else 0):=by
  induction xs with
  | nil => simp
  | cons a xs ih => cases ha:pred a <;> simp [ha,ih,Nat.add_comm]
theorem one_bin (t a c:Nat) :
    bill (List.range t) (fun j => if a=j then c else 0) = if a< t then c else 0:=by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ,bill_append,ih]
    simp only [bill_cons,bill_nil,Nat.add_zero]
    rcases Nat.lt_trichotomy a t with lt | eq | gt
    · simp [lt,Nat.ne_of_lt lt,show a≤ t by omega]
    · subst a; simp
    · simp [Nat.ne_of_gt gt,show ¬a< t by omega,show ¬a≤ t by omega]
theorem target_bank (F:Nat → Nat) (n cap:Nat) :
    bill (List.range cap) (fun j => bill (targets F n j) F) ≤ bill (List.range n) F:=by
  unfold targets
  simp only [bill_filter,beq_iff_eq]
  rw [bill_swap]
  apply bill_mono
  intro x _
  rw [one_bin]
  split <;> omega
theorem dyadic_sum (cap h:Nat) :
    bill (List.range cap) (fun j => if j≤ h then 2^j else 0) ≤ 2*2^h:=by
  have exactSum (t:Nat):bill (List.range t) (fun j => 2^j) + 1 = 2^t:=by
    induction t with
    | zero => decide
    | succ t ih => rw [List.range_succ,bill_append,pow_succ]; simp only [bill_cons,bill_nil,Nat.add_zero]; omega
  have trunc:bill (List.range cap) (fun j => if j≤ h then 2^j else 0) =
      bill (List.range (min cap (h+1))) (fun j => 2^j):=by
    induction cap with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,bill_append,ih]
      by_cases c:n≤ h
      · rw [Nat.min_eq_left (by omega:n≤ h+1),Nat.min_eq_left (by omega:n+1≤ h+1),List.range_succ]
        simp [c]
      · rw [Nat.min_eq_right (by omega:h+1≤ n),Nat.min_eq_right (by omega:h+1≤ n+1)]
        simp [c]
  have e:=exactSum (min cap (h+1))
  have up:2^min cap (h+1) ≤ 2^(h+1):=Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  rw [pow_succ] at up
  omega
theorem donor_bank (F:Nat → Nat) (n cap:Nat) :
    bill (List.range cap) (fun j => 2^j*(donors F n j).length) ≤
      2*bill (List.range n) (fun x => 1+F x):=by
  unfold donors
  simp only [filter_len,decide_eq_true_eq]
  have point (j:Nat):2^j*bill (List.range n) (fun x => if j≤ rank F x then 1 else 0) =
      bill (List.range n) (fun x => if j≤ rank F x then 2^j else 0):=by
    rw [←bill_mul]
    unfold bill
    congr 1
    apply List.map_congr_left
    intro x _
    split <;> simp
  simp_rw [point]
  rw [bill_swap,←bill_mul]
  apply bill_mono
  intro x _
  exact (dyadic_sum cap (rank F x)).trans (Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega:1+F x ≠ 0)))
theorem sum_layers {α:Type} (xs:List α) (level:α → Nat) (cap:Nat)
    (bound:∀ x ∈ xs,level x < cap) :
    bill (List.range cap) (fun j => (xs.filter (fun x => level x == j)).length) = xs.length:=by
  induction xs with
  | nil => simp [bill]
  | cons a as ih =>
    have old:=ih (fun x hx => bound x (by simp [hx]))
    have small:=bound a (by simp)
    have point (j:Nat):((a::as).filter (fun x=> level x == j)).length =
        (if level a=j then 1 else 0) + (as.filter (fun x=> level x == j)).length:=by
      by_cases h:level a=j <;> simp [h,Nat.add_comm]
    simp_rw [point]
    rw [bill_add,one_bin,if_pos small,old]
    simp [Nat.add_comm]
end DequeSplay.CohortBudget
end
/- BEGIN source module Splay.CohortBudgetLinear -/
section
variable {α β γ:Type _}
namespace DequeSplay.CohortBudget
def Small {I:Type} (cost work input:I → Nat):Prop:=
  ∀ k:Nat,∃ C:Nat,∀ i,k*cost i ≤ work i+C*input i
structure Account where
  input:Nat
  raw:List (Nat × Nat)
  columns:List (Nat × List Nat)
  releases:List Release
  far:Nat → Nat
  height:Nat → Nat
  power:∀ p,2^(height p) ≤ 1+far p
  population:bill releases (fun r => 1+far r.donor) ≤ input
  childMass:bill releases (fun r => r.children.length) ≤ raw.length
  roundCount:∀ r ∈ releases,r.rounds.length ≤ 1+(1+r.children.length).log2
  columnEnds:bill columns (fun c => 1+height c.1) ≤ 2*input
  nonpersistent:raw.length ≤ input + columnMass columns
def Account.work (q:Account):=q.raw.length
def Account.nonGrowth (q:Account):=bill q.raw (nongrowth q.height)
def Account.activeDescents (q:Account):=bill q.releases (Release.descents q.height)
def Account.endpoints (q:Account):=bill q.releases (Release.roundFee q.height)
def Account.failed (q:Account):=columnFailures q.height q.columns
def Account.negative (q:Account):=columnDrops q.height q.columns
structure Account.TraceCovers (q:Account) (B:Nat):Prop where
  all:∃ exits:List OwnerStep,
    (steps q.columns).Subperm ((q.releases.flatMap Release.ordinary) ++ exits) ∧
    (exits.map OwnerStep.old).Subperm (exitCopies B q.releases)
  young:∀ a:Nat,∃ young rest:List OwnerStep,
    (steps q.columns).Subperm (young++rest) ∧
    (young.map OwnerStep.current).Subperm q.raw ∧
    (young.map OwnerStep.sister).Subperm ((List.replicate a q.raw).flatten) ∧
    rest.length ≤ B*(a+2)*q.input+q.work/2^a
theorem Account.endpoint_bound (q:Account) (k:Nat) :
    k*q.endpoints ≤ q.work+(k*(128*k+256)+1)*q.input:=by
  let C:=k*(128*k+256)+1
  have per (r:Release) (mem:r ∈ q.releases) :
      k*Release.roundFee q.height r ≤ r.children.length+C*(1+q.far r.donor):=by
    have cnt:=q.roundCount r mem
    have mul:(1+r.rounds.length)*q.height r.donor ≤
        (1+q.height r.donor)*(2+(1+r.children.length).log2):=by
      calc
        _ ≤ (2+(1+r.children.length).log2)*q.height r.donor:=Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2+(1+r.children.length).log2)*(1+q.height r.donor):=Nat.mul_le_mul_left _ (by omega)
        _ = _:=Nat.mul_comm _ _
    exact (Nat.mul_le_mul_left _ mul).trans
      (by simpa only [Nat.mul_assoc,C] using round_tariff k (q.far r.donor) r.children.length (q.height r.donor) (q.power _))
  have a:=bill_mono per
  rw [bill_mul,bill_add,bill_mul] at a
  have b:=Nat.mul_le_mul_left C q.population
  have c:=q.childMass
  exact a.trans (Nat.add_le_add c b)
theorem Account.base (q:Account):q.work ≤ 3*q.input + q.failed + q.negative:=by
  have z:=column_mass_bound q.height q.columns
  have p:=q.nonpersistent
  have e:=q.columnEnds
  unfold Account.work Account.failed Account.negative; omega
theorem negative_small {I:Type} (A:I → Account) (B:Nat)
    (valid:∀ i,(A i).TraceCovers B)
    (boundary:Small (fun i => (A i).activeDescents) (fun i => (A i).work)
      (fun i => (A i).input)) :
    Small (fun i => (A i).negative) (fun i => (A i).work) (fun i => (A i).input):=by
  intro k
  obtain ⟨C,bc⟩:=boundary (2*k)
  let m:=2*k*(B+1)
  let Z:=m*(128*m+256)+1
  refine ⟨C+Z,fun i => ?_⟩
  let q:=A i
  obtain ⟨exits,cov,paid⟩:=(valid i).all
  have neg:=all_negative q.height B q.columns q.releases exits cov paid
  change q.negative ≤ (B+1)*q.endpoints+q.activeDescents at neg
  have n:=Nat.mul_le_mul_left (2*k) neg
  have e:=q.endpoint_bound m
  change m*q.endpoints ≤ q.work+Z*q.input at e
  have b:=bc i
  change 2*k*q.activeDescents ≤ q.work+C*q.input at b
  have step:2*k*q.negative ≤ 2*q.work+(C+Z)*q.input:=by
    calc
      _ ≤ (2*k)*((B+1)*q.endpoints+q.activeDescents):=n
      _ = m*q.endpoints + (2*k)*q.activeDescents:=by dsimp [m]; ring
      _ ≤ (q.work+Z*q.input)+(q.work+C*q.input):=Nat.add_le_add e b
      _ = _:=by ring
  change k*q.negative ≤ q.work+(C+Z)*q.input
  rw [Nat.mul_assoc] at step
  omega
theorem failed_small {I:Type} (A:I → Account) (B:Nat)
    (valid:∀ i,(A i).TraceCovers B)
    (raw:Small (fun i => (A i).nonGrowth) (fun i => (A i).work)
      (fun i => (A i).input)) :
    Small (fun i => (A i).failed) (fun i => (A i).work) (fun i => (A i).input):=by
  intro k
  let a:=2*k+1
  have big:2*k ≤ 2^a:=by have e:=Nat.lt_two_pow_self (n:=a); dsimp [a] at *; omega
  obtain ⟨C,rc⟩:=raw (2*k*(a+1))
  refine ⟨C+2*k*B*(a+2),fun i => ?_⟩
  let q:=A i
  obtain ⟨y,rest,cover,use,sis,nor⟩:=(valid i).young a
  have fail:=young_failures q.height a q.columns q.raw y rest cover use sis
  change q.failed ≤ (a+1)*q.nonGrowth+rest.length at fail
  have tail:2*k*(q.work/2^a) ≤ q.work:=by
    exact (Nat.mul_le_mul_right _ big).trans (Nat.mul_div_le _ _)
  have rawFee:=rc i
  change (2*k*(a+1))*q.nonGrowth ≤ q.work+C*q.input at rawFee
  have first:q.failed ≤ (a+1)*q.nonGrowth+(B*(a+2)*q.input+q.work/2^a):=fail.trans
    (Nat.add_le_add_left nor _)
  have step:2*k*q.failed ≤ 2*q.work+(C+2*k*B*(a+2))*q.input:=by
    calc
      _ ≤ (2*k)*((a+1)*q.nonGrowth+(B*(a+2)*q.input+q.work/2^a)):=Nat.mul_le_mul_left _ first
      _ = (2*k*(a+1))*q.nonGrowth + (2*k)*(q.work/2^a) + 2*k*B*(a+2)*q.input:=by ring
      _ ≤ (q.work+C*q.input)+q.work+2*k*B*(a+2)*q.input:=
        Nat.add_le_add_right (Nat.add_le_add rawFee tail) _
      _ = _:=by ring
  change k*q.failed ≤ q.work+(C+2*k*B*(a+2))*q.input
  rw [Nat.mul_assoc] at step
  omega
theorem linear_of_trace_covers {I:Type} (A:I → Account) (B:Nat)
    (valid:∀ i,(A i).TraceCovers B)
    (raw:Small (fun i => (A i).nonGrowth) (fun i => (A i).work)
      (fun i => (A i).input))
    (boundary:Small (fun i => (A i).activeDescents) (fun i => (A i).work)
      (fun i => (A i).input)) :
    ∃ C:Nat,∀ i,(A i).work ≤ C*(A i).input:=by
  obtain ⟨C,f⟩:=failed_small A B valid raw 4
  obtain ⟨D,n⟩:=negative_small A B valid boundary 4
  refine ⟨12+C+D,fun i => ?_⟩
  have base:=(A i).base
  have cf:=f i
  have cd:=n i
  nlinarith only [cf,cd,base,Nat.zero_le (A i).work,Nat.zero_le (A i).input,
    Nat.zero_le (C*(A i).input),Nat.zero_le (D*(A i).input)]
end DequeSplay.CohortBudget
end
/- BEGIN source module Splay.CleanCapture -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Forest
theorem edge_owner {s:Forest} {u z:Nat} (h:(u,z)∈s.edges) :
    ∃K,s.Has u K ∧ z∈K.roots:=by
  induction s with
  | nil => simp [edges] at h
  | cons a A rest ih jh =>
    simp only [edges,List.mem_append,List.mem_map,Prod.mk.injEq] at h
    rcases h with (⟨_,m,rfl,rfl⟩|h)|h
    · exact ⟨A,by simp,m⟩
    · obtain ⟨K,own,m⟩:=ih h
      exact ⟨K,by simp [own],m⟩
    · obtain ⟨K,own,m⟩:=jh h
      exact ⟨K,by simp [own],m⟩
end Forest
namespace Step
theorem departure {t a op b x} (s:Step t a op b) (m:x∈a.labels) (gone:x∉b.labels) :
    op=.pop x:=by
  cases s with
  | push | pushMax => simp [one,labels,m] at gone
  | shift => exact (gone (by simpa [one,labels,List.append_assoc] using m)).elim
  | pop => simp [labels] at m gone; grind
theorem keep_edge {t a op b p z} (s:Step t a op b) (m:(p,z)∈a.edges) (early:t< p)
    (no:¬op.Far z):(p,z)∈b.edges:=by
  cases s with
  | push | pushMax => simp [one,edges,m]
  | shift pre kids Y u y =>
    have ne:y≠z:=fun h=> no (.inl (congrArg Op.shift h))
    simp only [edges_append,one,edges,roots_append,roots,List.map_append,List.map_cons,List.map_nil,
      List.append_nil,List.mem_append,List.mem_cons,Prod.mk.injEq] at m ⊢
    grind
  | pop kids rest =>
    simp only [edges,List.mem_append,List.mem_map,Prod.mk.injEq] at m
    simp only [edges_append,List.mem_append,pairOff_edges]
    grind
theorem pop_releases {t a b p z} (s:Step t a (.pop p) b) (o:a.Ordered)
    (m:(p,z)∈a.edges):z∈b.roots:=by
  obtain ⟨eq,kids,rest,rfl,rfl⟩:=s.next_pop
  obtain ⟨K,own,child⟩:=edge_owner m
  have same:=has_unique o own (show (cons p kids rest).Has p kids by simp)
  subst K; simp [child]
end Step
namespace Trace
theorem exact_death (H:Trace) {t x} (valid:t≤ H.n) (key:x∈(H.atTime t).labels) :
    x< H.n ∧ H.op x=.pop x:=by
  have future:=H.live_before_death valid key
  have endLt:x< H.n:=by
    apply Nat.lt_of_not_ge; intro late
    have atEnd:=H.survives_until valid (by omega) key late
    simp [H.finish,labels] at atEnd
  refine ⟨endLt,(H.step x endLt).departure (H.survives_until future (by omega) key (by omega)) ?_⟩
  intro live
  have:=H.live_before_death (by omega:x+1≤ H.n) live
  omega
theorem capture_installs (H:Trace) {v p z} (valid:v< H.n) (h:H.Capture v p z) :
    H.op v=.pop v ∧ (p,z)∈(H.atTime (v+1)).edges:=by
  have s:=H.step v valid
  unfold Capture pairs at h
  cases hop:H.op v <;> rw [hop] at h <;> try simp at h
  rw [hop] at s
  obtain ⟨rfl,kids,rest,before,after⟩:=s.next_pop
  simp only [before] at h
  exact ⟨rfl,by rw [after]; simp [Forest.pairOff_edges,h]⟩
theorem clean_receipt (H:Trace) {v p z} (valid:v< H.n) (pair:H.Capture v p z)
    (clean:∀t,v< t → t< p → ¬(H.op t).Far z) :
    ∃e:H.Receipt,e.donor=p ∧ e.target=z ∧ e.acquire=v:=by
  obtain ⟨source,edge⟩:=H.capture_installs valid pair
  have lives:=(H.atTime (v+1)).edge_labels edge
  have late:=H.live_before_death (by omega) lives.1
  obtain ⟨endP,retired⟩:=H.exact_death (by omega) lives.1
  obtain ⟨pr,zr,lt,_⟩:=(H.capture_path pair).interior (H.ordered v (by omega))
  obtain ⟨f,tag⟩:=H.tag_exists (by omega) (root_mem zr)
  have endEdge:(p,z)∈(H.atTime p).edges:=
    interval_induction (P:=fun t=>(p,z)∈(H.atTime t).edges) late edge
      (fun t lo hi m=>(H.step t (by omega)).keep_edge m hi (clean t (by omega) hi))
  have endStep:=H.step p endP
  rw [retired] at endStep
  have activated:=endStep.pop_releases (H.ordered p (by omega)) endEdge
  have original:=tag
  obtain ⟨fv,ef,no⟩:=tag
  have finalTag:H.Tag (p+1) z f:=by
    refine ⟨by omega,ef,?_⟩
    intro u fu up root
    rcases Nat.lt_trichotomy u v with earlier|rfl|later
    · exact no u fu earlier root
    · simp [source,Op.Root,Op.Far] at root
    · rcases Nat.lt_or_ge u p with before|last
      · rcases root with born|far
        · have s:=H.step u (by omega)
          have present:=H.survives_until (by omega:v≤ u) (by omega) (root_mem zr) (by omega)
          exact (s.born (Or.inl born)).2.1 present
        · exact clean u later before far
      · have eq:u=p:=by omega
        simp [eq,retired,Op.Root,Op.Far] at root
  exact ⟨⟨p,z,v,f,endP,by omega,pair,original,activated,finalTag⟩,rfl,rfl,rfl⟩
end Trace
end DequeSplay
end
/- BEGIN source module Splay.CaptureCharge -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Forest
theorem ordered_has_one_loser {s:Forest} (o:s.Ordered) {p q z:Nat}
    (a:(p,z)∈s.links) (b:(q,z)∈s.links):p=q:=by
  induction s using pairOff.induct with
  | case1 | case2 => simp [links] at a
  | case3 x X y Y rs ih =>
    have o':=(List.pairwise_cons.mp o).2
    have sub:=(List.pairwise_append.mp o').2.1
    have ylt:=(List.pairwise_cons.mp sub).1
    have or:=(List.pairwise_append.mp (List.pairwise_cons.mp sub).2).2.1
    simp only [links,List.mem_cons,Prod.mk.injEq] at a b
    rcases a with ⟨rfl,rfl⟩|a <;> rcases b with ⟨rfl,eq⟩|b
    · rfl
    · have h:=(rs.links_inputs _ _ b).2
      exact (Nat.lt_irrefl _ (ylt _ (List.mem_append_right _ (root_mem h)))).elim
    · subst y
      have h:=(rs.links_inputs _ _ a).2
      exact (Nat.lt_irrefl _ (ylt _ (List.mem_append_right _ (root_mem h)))).elim
    · exact ih or a b
end Forest
namespace Trace
def FirstFar (H:Trace) (v p z f:Nat):Prop:=
  v< f ∧ f< p ∧ (H.op f).Far z ∧ ∀t,v< t → t< f → ¬(H.op t).Far z
theorem firstFar_exists (H:Trace) {v p z} (h:∃f,v< f ∧ f< p ∧ (H.op f).Far z) :
    ∃f,H.FirstFar v p z f:=by
  obtain ⟨f,hf⟩:=h
  induction f using Nat.strongRecOn with
  | ind f ih =>
    by_cases earlier:∃t,v< t ∧ t< f ∧ (H.op t).Far z
    · obtain ⟨t,lo,hi,hit⟩:=earlier
      exact ih t hi ⟨lo,Nat.lt_trans hi hf.2.1,hit⟩
    · exact ⟨f,hf.1,hf.2.1,hf.2.2,fun t lo hi hit=> earlier ⟨t,lo,hi,hit⟩⟩
theorem capture_donor_unique (H:Trace) {v p q z} (valid:v< H.n)
    (a:H.Capture v p z) (b:H.Capture v q z):p=q:=by
  obtain ⟨hp,_⟩:=H.capture_installs valid a
  unfold Capture pairs at a b
  rw [hp] at a b
  cases eq:H.atTime v with
  | nil => simp [eq] at a
  | cons u U tail =>
    rw [eq] at a b
    have ord:=H.ordered v (by omega)
    rw [eq] at ord
    exact ordered_has_one_loser (List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.1 a b
theorem far_before_recapture (H:Trace) {v w p q z} (vv:v< H.n) (wv:w< H.n)
    (a:H.Capture v p z) (b:H.Capture w q z) (ord:v< w) (overlap:w≤ p) :
    ∃f,v< f ∧ f< w ∧ (H.op f).Far z:=by
  apply Classical.byContradiction; intro none
  have edge:=(H.capture_installs vv a).2
  have edgeW:=interval_induction (P:=fun t=>(p,z)∈(H.atTime t).edges)
    (by omega:v+1≤ w) edge (fun t lo hi m=>
      (H.step t (by omega)).keep_edge m (by omega) (fun h=> none ⟨t,by omega,hi,h⟩))
  obtain ⟨K,own,child⟩:=edge_owner edgeW
  have roots:=(H.capture_path b).interior (H.ordered w (by omega))
  exact root_not_below (H.ordered w (by omega)) own (root_mem child) roots.2.1
theorem firstFar_unique (H:Trace) {v w p q z y f} (vv:v< H.n) (wv:w< H.n)
    (captureA:H.Capture v p z) (captureB:H.Capture w q y)
    (firstA:H.FirstFar v p z f) (firstB:H.FirstFar w q y f) :
    v=w ∧ p=q ∧ z=y:=by
  have same:z=y:=by
    have a:=firstA.2.2.1; have b:=firstB.2.2.1
    rcases a with h|h <;> rw [h] at b <;> simpa [Op.Far] using b
  subst y
  have rule:∀{u w a b},u< H.n → w< H.n → H.Capture u a z → H.Capture w b z →
      H.FirstFar u a z f → H.FirstFar w b z f → ¬u< w:=by
    intro u w a b vu vw aa bb fa fb lt
    obtain ⟨g,low,hi,gfar⟩:=H.far_before_recapture vu vw aa bb lt
      (show w≤ a by have:=fb.1; have:=fa.2.1; omega)
    exact fa.2.2.2 g low (by have:=fb.1; omega) gfar
  have nw:=rule vv wv captureA captureB firstA firstB
  have nv:=rule wv vv captureB captureA firstB firstA
  have sameRow:v=w:=by omega
  subst w
  exact ⟨rfl,H.capture_donor_unique vv captureA captureB,rfl⟩
end Trace
end DequeSplay
end
/- BEGIN source module Splay.FlankSwitch -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
theorem Forest.Global.visible {s:Forest} {x} (h:s.Global x):x∈s.roots:=by
  obtain ⟨pre,C,rfl⟩:=h
  simp [one,roots]
namespace Step
theorem not_between_birth {t s op u a x b} (step:Step t s op u) (born:op.Born x)
    (small:a∈s.labels) (large:b∈s.labels) (ax:a< x) (xb:x< b):False:=by
  cases step with
  | push y _ _ lt =>
    have eq:y=x:=by simpa [Op.Born] using born
    have:=lt a small; omega
  | pushMax y _ _ lt =>
    have eq:y=x:=by simpa [Op.Born] using born
    have:=lt b large; omega
  | shift | pop => simp [Op.Born] at born
end Step
namespace Trace
noncomputable def farTimes (H:Trace) (x:Nat):List Nat:=by
  classical exact (List.range H.n).filter (fun t=> decide ((H.op t).Far x))
theorem mem_farTimes {H:Trace} {x t}:t∈H.farTimes x ↔ t< H.n ∧ (H.op t).Far x:=by
  classical simp [farTimes]
theorem Receipt.global_on_date {H:Trace} (e:H.Receipt) :
    (H.atTime (e.date+1)).Global e.target:=
  (H.step e.date (by have:=e.tagOnCapture.1; have:=e.before; have:=e.valid; omega)).root_after
    e.tagOnCapture.2.1
theorem flanking_activity {H:Trace} {K:Nat} (x:H.Receipt)
    (a b:Fin (K+2)→ H.Receipt)
    (lower:∀i,(a i).target< x.target) (upper:∀i,x.target<(b i).target)
    (ranges:∀i,(a i).date<(b i).date ∧ (b i).date< x.date)
    (apart:∀i j,i< j → (b i).date<(a j).date)
    (old:∀i,x.date<(a i).donor ∧ x.date<(b i).donor) :
    K<(H.farTimes x.target).length:=by
  classical
  have valid:x.date< H.n:=by have:=x.before; have:=x.valid; have:=x.tagOnCapture.1; omega
  have xGlobal:=x.global_on_date
  obtain ⟨u,early,birth⟩:=H.exists_birth (by omega:x.date+1≤ H.n) (global_live xGlobal)
  have born:=(H.step u (by omega)).born birth
  have bAfter:∀i,u≤(b i).date:=by
    intro i
    apply Nat.le_of_not_gt; intro bad
    have aTime:=ranges i
    have ages:=old i
    have aKey:=(a i).target_after
    have bKey:=(b i).target_after
    have alg:=H.survives_until (by omega:(a i).date+1≤ u) (by omega)
      (global_live (a i).global_on_date) (by omega)
    have blg:=H.survives_until (by omega:(b i).date+1≤ u) (by omega)
      (global_live (b i).global_on_date) (by omega)
    exact (H.step u (by omega)).not_between_birth birth alg blg (lower i) (upper i)
  have force:∀i:Fin (K+1),∃t,(a i.succ).date< t ∧ t≤(b i.succ).date ∧ (H.op t).Far x.target:=by
    intro i
    have bOld:=bAfter i.castSucc
    have gap:=apart i.castSucc i.succ (show i.val< i.val+1 from Nat.lt_succ_self _)
    have times:=ranges i.succ
    have ok:=old i.succ
    have aEnd:=(a i.succ).target_after
    have xEnd:=x.target_after
    have xCurrent:=H.survives_until (by omega:u+1≤(a i.succ).date+1) (by omega)
      born.2.2 (by have:=x.before; have:=x.tagOnCapture.1; omega)
    obtain ⟨t,left,right,far⟩:=H.root_switch (by omega:(a i.succ).date+1≤(b i.succ).date+1)
      (by omega:(b i.succ).date+1≤ x.date+1) (by omega) (by omega:x.date+1≤(a i.succ).target)
      (lower i.succ) (upper i.succ) (a i.succ).global_on_date xCurrent
      (b i.succ).global_on_date.visible xGlobal.visible
    exact ⟨t,by omega,by omega,far⟩
  let hit:=fun i=> Classical.choose (force i)
  have bounds (i:Fin (K+1)):(a i.succ).date< hit i ∧ hit i≤(b i.succ).date ∧ (H.op (hit i)).Far x.target:=
    Classical.choose_spec (force i)
  have strictly {i j:Fin (K+1)} (lt:i< j):hit i< hit j:=by
    have h:=apart i.succ j.succ (Fin.succ_lt_succ_iff.mpr lt)
    have:=bounds i; have:=bounds j; omega
  have distinct:(List.ofFn hit).Nodup:=by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [List.getElem_ofFn]
    exact Nat.ne_of_lt (strictly (show (⟨i,by simpa using hi⟩:Fin (K+1))<⟨j,by simpa using hj⟩ from lt))
  have subset:List.ofFn hit ⊆ H.farTimes x.target:=by
    intro t ht
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ht
    have h:=bounds i; have:=ranges i.succ
    exact mem_farTimes.mpr ⟨by omega,h.2.2⟩
  have count:=distinct.length_le_of_subset subset
  rw [List.length_ofFn] at count
  omega
end Trace
end DequeSplay
end
/- BEGIN source module Audits.MatrixBootstrap -/
section
variable {α β γ:Type _}
namespace DequeMatrix
private theorem mass_min (xs:List Nat) (a:Nat) (all:∀ x∈xs,a≤ x) :
    a*xs.length≤ xs.sum:=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx:=all x List.mem_cons_self
    have rest:=ih (fun y hy => all y (List.mem_cons_of_mem _ hy))
    simp [Nat.mul_succ] at *; omega
private theorem mass_split (xs:List Nat) (a:Nat) :
    xs.sum ≤ a * (xs.filter (fun x => decide (0< x))).length +
      (xs.filter (fun x => decide (a≤ x))).sum:=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases positive:0< x <;> by_cases large:a≤ x <;>
      simp only [List.filter,List.sum_cons,List.length_cons,positive,large,decide_true,decide_false,Nat.mul_succ] <;> omega
theorem strip_cost (heights:List Nat) (H base unit sample threshold:Nat)
    (positive:0< sample) (balance:unit*sample=base) (large:2*H*unit< threshold)
    (finite:∀ (sub:List Nat),sub.Sublist heights → sub.length≤ sample → sub.sum≤ H*(base+unit*sub.length)) :
    heights.sum ≤ threshold*(heights.filter (fun x => decide (0< x))).length + 2*H*base:=by
  let heavy:=heights.filter (fun x => decide (threshold≤ x))
  have admissible:heavy.Sublist heights:=List.filter_sublist
  have small:heavy.length≤ sample:=by
    by_cases done:heavy.length< sample
    · omega
    · have len:(heavy.take sample).length=sample:=by simp [Nat.min_eq_left (by omega:sample≤ heavy.length)]
      have low:=mass_min (heavy.take sample) threshold (by
        intro x hx; exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hx)).2)
      have high:=finite (heavy.take sample) ((List.take_sublist _ _).trans admissible) (by omega)
      have strict:=Nat.mul_lt_mul_of_pos_right large positive
      rw [len,balance] at high
      rw [len] at low
      have doubled:(2*H*unit)*sample = H*(base+base):=by
        rw [Nat.mul_assoc,balance,Nat.mul_add,Nat.two_mul,Nat.add_mul]
      omega
  have total:=finite heavy admissible small
  have unitBound:=Nat.mul_le_mul_left unit small
  rw [balance] at unitBound
  have fees:=Nat.mul_le_mul_left H (Nat.add_le_add_left unitBound base)
  have same:H*(base+base)=2*H*base:=by rw [Nat.mul_add,Nat.two_mul,Nat.add_mul]
  rw [same] at fees
  have rest:=mass_split heights threshold
  change heights.sum ≤ threshold*_+heavy.sum at rest
  omega
abbrev Matrix:=Nat → Nat → Bool
def sum:Nat → (Nat→ Nat) → Nat
  | 0,_ => 0
  | n+1,f => sum n f+f n
private theorem sum_congr {n:Nat} {f g:Nat→ Nat} (eq:∀ i< n,f i=g i):sum n f=sum n g:=by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sum n f+f n=sum n g+g n
    rw [ih (fun i hi => eq _ (by omega)),eq n (by omega)]
private theorem sum_le {n:Nat} {f g:Nat→ Nat} (le:∀ i< n,f i≤ g i):sum n f≤ sum n g:=by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => le _ (by omega))) (le _ (by omega))
private theorem sum_add (n:Nat) (f g:Nat→ Nat) :
    sum n (fun i => f i+g i)=sum n f+sum n g:=by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih]; omega
private theorem sum_zero (n:Nat):sum n (fun _ => 0)=0:=by
  induction n <;> simp_all [sum]
private theorem sum_const (n a:Nat):sum n (fun _ => a)=n*a:=by
  induction n <;> simp_all [sum,Nat.succ_mul]
private theorem sum_mul (n a:Nat) (f:Nat→ Nat):sum n (fun i => a*f i)=a*sum n f:=by
  induction n <;> simp_all [sum,Nat.mul_add]
private theorem sum_swap (r c:Nat) (f:Nat→ Nat→ Nat) :
    sum r (fun i => sum c (f i)) = sum c (fun j => sum r (fun i => f i j)):=by
  induction r with
  | zero => exact (sum_zero _).symm
  | succ r ih =>
    change sum r (fun i => sum c (f i))+sum c (f r)=sum c (fun j => sum r (fun i => f i j)+f r j)
    rw [ih,sum_add]
private theorem sum_append (r c:Nat) (f:Nat→ Nat) :
    sum (r+c) f=sum r f+sum c (fun i => f (r+i)):=by
  induction c with
  | zero => simp [sum]
  | succ c ih => simp [sum,ih,Nat.add_assoc]
private theorem sum_blocks (t r:Nat) (f:Nat→ Nat) :
    sum (t*r) f = sum r (fun i => sum t (fun j => f (t*i+j))):=by
  induction r with
  | zero => simp [sum]
  | succ r ih => rw [Nat.mul_succ,sum_append,ih]; rfl
private theorem sum_rangeMap (n:Nat) (f:Nat→ Nat):((List.range n).map f).sum=sum n f:=by
  induction n <;> simp_all [sum,List.range_succ,List.map_append,List.sum_append]
private theorem positives_count (xs:List Nat) :
    (xs.filter (fun x => decide (0< x))).length=(xs.map (fun x => if 0< x then 1 else 0)).sum:=by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases pos:0< x <;> simp [pos,ih] <;> omega
def rowSum (m:Matrix) (i c:Nat):=sum c (fun j => if m i j then 1 else 0)
def mass (m:Matrix) (r c:Nat):=sum r (fun i => rowSum m i c)
def transpose (m:Matrix):Matrix:=fun j i => m i j
theorem transpose_mass (m:Matrix) (r c:Nat):mass m r c=mass (transpose m) c r:=
  sum_swap _ _ _
def stripHeight (m:Matrix) (t i j:Nat):=sum t (fun b => if m (t*i+b) j then 1 else 0)
def rowOR (m:Matrix) (t:Nat):Matrix:=fun i j => decide (0< stripHeight m t i j)
def colOR (m:Matrix) (t:Nat):Matrix:=transpose (rowOR (transpose m) t)
def localRows (m:Matrix) (t r c H base unit sample:Nat):Prop:=
  ∀ i< r,∀ (cols:List Nat),cols.Sublist (List.range c) → cols.length≤ sample →
    (cols.map (stripHeight m t i)).sum≤ H*(base+unit*cols.length)
theorem fold_rows (m:Matrix) (t r c H base unit sample threshold:Nat)
    (pos:0< sample) (balanced:unit*sample=base) (large:2*H*unit< threshold)
    (localBound:localRows m t r c H base unit sample) :
    mass m (t*r) c ≤ threshold * mass (rowOR m t) r c + r*(2*H*base):=by
  have strip (i:Nat) (hi:i< r) :
      sum c (stripHeight m t i) ≤ threshold*rowSum (rowOR m t) i c + 2*H*base:=by
    let hs:=(List.range c).map (stripHeight m t i)
    have cost:=strip_cost hs H base unit sample threshold pos balanced large (by
      intro sub h bound
      obtain ⟨cols,hcols,e⟩:=List.sublist_map_iff.mp h
      rw [e] at bound ⊢
      simp only [List.length_map] at bound ⊢
      exact localBound _ hi _ hcols bound)
    rw [positives_count] at cost
    simpa [hs,rowSum,rowOR,List.map_map,Function.comp_def,sum_rangeMap] using cost
  have global:=sum_le strip
  unfold mass
  rw [sum_blocks]
  have swap (i:Nat):sum t (fun b => rowSum m (t*i+b) c)=sum c (stripHeight m t i):=
    sum_swap t c _
  rw [sum_congr (fun i _ => swap i)]
  simpa only [sum_add,sum_mul,sum_const,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using global
theorem finite_to_uniform (m:Matrix) (r c k g H t a b L R ext:Nat)
    (posA:0< a*b) (scale:t=2*(a*b))
    (leftSample:0< L) (leftBalance:g*L=k*t) (leftFee:2*H*g< a)
    (rightSample:0< R) (rightBalance:k*R=g*t) (rightFee:2*H*k< b)
    (leftFinite:localRows m t r (t*c) H (k*t) g L)
    (rightFinite:localRows (transpose (rowOR m t)) t c r H (g*t) k R)
    (copies:t*ext≤ mass m (t*r) (t*c))
    (contracted:mass (colOR (rowOR m t) t) r c ≤ ext) :
    ext ≤ 4*H*(k*r+a*g*c):=by
  have rowBound:=fold_rows m t r (t*c) H (k*t) g L a leftSample leftBalance leftFee leftFinite
  have colBound:=fold_rows (transpose (rowOR m t)) t c r H (g*t) k R b rightSample rightBalance rightFee rightFinite
  rw [←transpose_mass (rowOR m t) r (t*c)] at colBound
  rw [transpose_mass (rowOR (transpose (rowOR m t)) t) c r] at colBound
  change mass (transpose (rowOR (transpose (rowOR m t)) t)) r c ≤ ext at contracted
  have two:mass (rowOR m t) r (t*c) ≤ b*ext+c*(2*H*(g*t)):=
    Nat.le_trans colBound (Nat.add_le_add_right (Nat.mul_le_mul_left b contracted) _)
  have join:=Nat.le_trans (Nat.le_trans copies rowBound)
    (Nat.add_le_add_right (Nat.mul_le_mul_left a two) (r*(2*H*(k*t))))
  let tariff:=2*H*(k*r+a*g*c)
  have collect:a*(b*ext+c*(2*H*(g*t)))+r*(2*H*(k*t)) = (a*b)*ext+t*tariff:=by
    simp [tariff,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,
      Nat.add_comm,Nat.add_left_comm]
  rw [collect] at join
  have doubled:t*ext=(a*b)*ext+(a*b)*ext:=by rw [scale,Nat.two_mul,Nat.add_mul]
  rw [doubled] at join
  have half:(a*b)*ext ≤ t*tariff:=by omega
  have reprice:t*tariff=(a*b)*(2*tariff):=by rw [scale]; ac_rfl
  rw [reprice] at half
  have result:=Nat.le_of_mul_le_mul_left half posA
  have price:2*tariff=4*H*(k*r+a*g*c):=by dsimp [tariff]; rw [←Nat.mul_assoc,←Nat.mul_assoc]
  exact price ▸ result
def tall (H g:Nat):=(2*H+1)*g
def stripSize (H k g:Nat):=2*(tall H g*tall H k)
def sampleSize (H units:Nat):=2*(tall H units*tall H units)
theorem uniform_parameters (m:Matrix) (r c k g H ext:Nat)
    (kpos:0< k) (gpos:0< g)
    (leftFinite:localRows m (stripSize H k g) r ((stripSize H k g)*c) H
        (k*(stripSize H k g)) g (sampleSize H k))
    (rightFinite:localRows (transpose (rowOR m (stripSize H k g))) (stripSize H k g) c r H
        (g*(stripSize H k g)) k (sampleSize H g))
    (copies:stripSize H k g*ext ≤ mass m (stripSize H k g*r) (stripSize H k g*c))
    (contracted:mass (colOR (rowOR m (stripSize H k g)) (stripSize H k g)) r c ≤ ext) :
    ext ≤4*H*(k*r+(2*H+1)*(g*g)*c):=by
  have tp (u:Nat) (hu:0< u):0< tall H u:=Nat.mul_pos (by omega) hu
  have sp (u:Nat) (hu:0< u):0< sampleSize H u:=Nat.mul_pos (by decide) (Nat.mul_pos (tp _ hu) (tp _ hu))
  have threshold (u:Nat) (hu:0< u):2*H*u< tall H u:=by
    unfold tall; rw [Nat.add_mul,Nat.one_mul]; omega
  have leftB:g*sampleSize H k=k*stripSize H k g:=by dsimp [sampleSize,stripSize,tall]; ac_rfl
  have rightB:k*sampleSize H g=g*stripSize H k g:=by dsimp [sampleSize,stripSize,tall]; ac_rfl
  have result:=finite_to_uniform m r c k g H (stripSize H k g) (tall H g) (tall H k)
    (sampleSize H k) (sampleSize H g) ext (Nat.mul_pos (tp _ gpos) (tp _ kpos)) rfl
    (sp _ kpos) leftB (threshold _ gpos) (sp _ gpos) rightB (threshold _ kpos)
    leftFinite rightFinite copies contracted
  simpa only [tall,Nat.mul_assoc] using result
structure Extremal where
  allowed:Nat→ Nat→ Matrix→ Prop
  ext:Nat→ Nat→ Nat
  upper:∀ r c m,allowed r c m → mass m r c ≤ ext r c
  blowup:∀ r c t,∃ m,allowed (t*r) (t*c) m ∧ t*ext r c≤ mass m (t*r) (t*c)
  rowsOR:∀ t r c m,allowed (t*r) c m → allowed r c (rowOR m t)
  colsOR:∀ t r c m,allowed r (t*c) m → allowed r c (colOR m t)
  rowSub:∀ t r c m,allowed (t*r) c m → ∀ i< r,∀ (js:List Nat),
    js.Sublist (List.range c) → (js.map (stripHeight m t i)).sum ≤ ext t js.length
  colSub:∀ t r c m,allowed r (t*c) m → ∀ j< c,∀ (is:List Nat),
    is.Sublist (List.range r) → (is.map (stripHeight (transpose m) t j)).sum ≤ ext is.length t
theorem extremal_bootstrap (A:Extremal) (H k g:Nat) (kpos:0< k) (gpos:0< g)
    (finiteRows:∀ n≤ sampleSize H k,A.ext (stripSize H k g) n ≤ H*(k*stripSize H k g+g*n))
    (finiteCols:∀ n≤ sampleSize H g,A.ext n (stripSize H k g) ≤ H*(k*n+g*stripSize H k g))
    (r c:Nat):A.ext r c ≤4*H*(k*r+(2*H+1)*(g*g)*c):=by
  let t:=stripSize H k g
  obtain ⟨m,allow,scale⟩:=A.blowup r c t
  have first:=A.rowsOR t r (t*c) m allow
  have second:=A.colsOR t r c (rowOR m t) first
  apply uniform_parameters m r c k g H (A.ext r c) kpos gpos ?_ ?_ scale (A.upper _ _ _ second)
  · intro i hi cols ok cap
    exact Nat.le_trans (A.rowSub t r (t*c) m allow i hi _ ok) (finiteRows _ cap)
  · intro j hj rows ok cap
    have high:=finiteCols _ cap
    rw [Nat.add_comm] at high
    exact Nat.le_trans (A.colSub t r c (rowOR m t) first j hj _ ok) high
theorem sum_eq_on {n:Nat} {f g:Nat→ Nat} (h:∀i< n,f i=g i):sum n f=sum n g:=sum_congr h
theorem sum_le_on {n:Nat} {f g:Nat→ Nat} (h:∀i< n,f i≤ g i):sum n f≤ sum n g:=sum_le h
theorem range_sum (n:Nat) (f:Nat→ Nat):((List.range n).map f).sum=sum n f:=sum_rangeMap n f
theorem block_sum (t r:Nat) (f:Nat→ Nat) :
    sum (t*r) f=sum r (fun i => sum t (fun j => f (t*i+j))):=sum_blocks t r f
theorem transpose_sum (r c:Nat) (f:Nat→ Nat→ Nat) :
    sum r (fun i => sum c (f i))=sum c (fun j => sum r (fun i => f i j)):=sum_swap r c f
theorem constant_sum (n a:Nat):sum n (fun _ => a)=n*a:=sum_const n a
end DequeMatrix
end
/- BEGIN source module Audits.CalendarMatrix -/
section
variable {α β γ:Type _}
namespace DequeOscMatrix
open DequeMatrix
structure Mark (m:Matrix) (r c:Nat) where
  row:Nat
  col:Nat
  rowBound:row< r
  colBound:col< c
  hit:m row col
structure Pattern {α:Type} (row col:α→ Nat) where
  guard:α
  center:α
  afterCenter:α
  pairs:List (α×α)
  first:row guard< row center
  centerRows:row center< row afterCenter
  capColumns:col center< col afterCenter ∧ col afterCenter< col guard
  sideRows:∀a∈pairs,row guard< row a.1 ∧ row a.1< row center ∧ row afterCenter< row a.2
  sideColumns:∀a∈pairs,col a.1< col a.2 ∧ col a.2< col center
  separated:pairs.Pairwise (fun a b => col a.2< col b.1)
namespace Pattern
def transport {α β:Type} {r c:α→ Nat} {r' c':β→ Nat} (G:Pattern r c)
    (f:α→β) (row:∀a b,r a< r b → r' (f a)< r' (f b))
    (col:∀a b,c a< c b → c' (f a)< c' (f b)):Pattern r' c' where
  guard:=f G.guard
  center:=f G.center
  afterCenter:=f G.afterCenter
  pairs:=G.pairs.map (fun s => (f s.1,f s.2))
  first:=row _ _ G.first
  centerRows:=row _ _ G.centerRows
  capColumns:=⟨col _ _ G.capColumns.1,col _ _ G.capColumns.2⟩
  sideRows:=by
    intro s hs; obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hs
    obtain ⟨a,b,c⟩:=G.sideRows t ht
    exact ⟨row _ _ a,row _ _ b,row _ _ c⟩
  sideColumns:=by
    intro s hs; obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hs
    obtain ⟨a,b⟩:=G.sideColumns t ht; exact ⟨col _ _ a,col _ _ b⟩
  separated:=List.pairwise_map.mpr (G.separated.imp (fun h => col _ _ h))
end Pattern
def Avoids (k:Nat) (m:Matrix) (r c:Nat):Prop:=
  ∀ G:Pattern (fun z:Mark m r c => z.row) (fun z => z.col),G.pairs.length≠k
theorem reflects {raw compact:Matrix} {r c r' c' k:Nat} (avoid:Avoids k raw r c)
    (f:Mark compact r' c'→ Mark raw r c)
    (row:∀a b,a.row< b.row → (f a).row<(f b).row)
    (col:∀a b,a.col< b.col → (f a).col<(f b).col):Avoids k compact r' c':=by
  intro G hit
  let take:=G.transport f row col
  apply avoid take
  simpa [take,Pattern.transport] using hit
end DequeOscMatrix
namespace DequeCalendar.History
open DequeMatrix DequeOscMatrix
end DequeCalendar.History
end
/- BEGIN source module Audits.OscillatorFamily -/
section
variable {α β γ:Type _}
namespace DequeOscMatrix
open DequeMatrix
private theorem max_in_segment (p:Nat→ Prop) (N:Nat) (inh:∃n≤ N,p n) :
    ∃b≤ N,p b ∧ ∀n≤ N,p n → n≤ b:=by
  classical
  induction N with
  | zero =>
    obtain ⟨n,hn,pn⟩:=inh
    have:n=0:=by omega
    subst n; exact ⟨0,by omega,pn,by omega⟩
  | succ N ih =>
    by_cases last:p (N+1)
    · exact ⟨N+1,by omega,last,by omega⟩
    · obtain ⟨n,hn,pn⟩:=inh
      have small:n≤ N:=by
        by_cases same:n=N+1 <;> simp_all <;> omega
      obtain ⟨b,hb,pb,top⟩:=ih ⟨n,small,pn⟩
      refine ⟨b,by omega,pb,?_⟩
      intro x hx px
      apply top _ _ px
      by_cases same:x=N+1 <;> simp_all <;> omega
private theorem mass_cap (m:Matrix) (r c:Nat):mass m r c≤ r*c:=by
  have row (i:Nat):rowSum m i c≤ c:=by
    calc rowSum m i c ≤ sum c (fun _=>1):=sum_le_on (by intro j _; cases m i j <;> decide)
         _ = c:=by simp [constant_sum]
  exact Nat.le_trans (sum_le_on (fun i _ => row i)) (Nat.le_of_eq (constant_sum r c))
private theorem maximizer (k r c:Nat) :
    ∃ m:Matrix,Avoids k m r c ∧ ∀a:Matrix,Avoids k a r c → mass a r c≤ mass m r c:=by
  let p:=fun n => ∃m:Matrix,Avoids k m r c ∧ mass m r c=n
  let z:Matrix:=fun _ _ => false
  have can:Avoids k z r c:=by intro g; have hit:=g.guard.hit; contradiction
  obtain ⟨b,_,⟨m,good,eq⟩,best⟩:=max_in_segment p (r*c)
    ⟨mass z r c,mass_cap z r c,⟨z,can,rfl⟩⟩
  refine ⟨m,good,?_⟩
  intro a ok; rw [eq]; exact best _ (mass_cap a _ _) ⟨a,ok,rfl⟩
noncomputable def largestMatrix (k r c:Nat):Matrix:=Classical.choose (maximizer k r c)
theorem largest_avoids (k r c:Nat):Avoids k (largestMatrix k r c) r c:=
  (Classical.choose_spec (maximizer k r c)).1
noncomputable def extremalMass (k r c:Nat):Nat:=mass (largestMatrix k r c) r c
theorem extremal_upper (k r c:Nat) (a:Matrix) (h:Avoids k a r c) :
    mass a r c≤ extremalMass k r c:=(Classical.choose_spec (maximizer k r c)).2 a h
private theorem occupied {n:Nat} {f:Nat→ Bool} (h:0< sum n (fun i => if f i then 1 else 0)) :
    ∃i< n,f i=true:=by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases last:f n=true
    · exact ⟨n,by omega,last⟩
    · have h':0< sum n (fun i=> if f i then 1 else 0):=by simpa [sum,last] using h
      obtain ⟨i,hi,ok⟩:=ih h'; exact ⟨i,by omega,ok⟩
private theorem block_lt {t i j a b:Nat} (lt:i< j) (ha:a< t) :
    t*i+a< t*j+b:=by
  have h:=Nat.mul_le_mul_left t lt
  change t*(i+1)≤ t*j at h; rw [Nat.mul_succ] at h; omega
private theorem within {t i r a:Nat} (hi:i< r) (ha:a< t):t*i+a< t*r:=by
  simpa using (block_lt (b:=0) hi ha)
theorem avoids_rowsOR {k t r c:Nat} {m:Matrix} (h:Avoids k m (t*r) c) :
    Avoids k (rowOR m t) r c:=by
  classical
  have exists_offset (x:Mark (rowOR m t) r c):∃a< t,m (t*x.row+a) x.col=true:=
    occupied (of_decide_eq_true x.hit)
  let off:=fun x => Classical.choose (exists_offset x)
  have has:=fun x => Classical.choose_spec (exists_offset x)
  let f:Mark (rowOR m t) r c→ Mark m (t*r) c:=fun x =>
    ⟨t*x.row+off x,x.col,within x.rowBound (has x).1,x.colBound,(has x).2⟩
  exact reflects h f (fun a _ lt => block_lt lt (has a).1) (fun _ _ lt=> lt)
theorem avoids_colsOR {k t r c:Nat} {m:Matrix} (h:Avoids k m r (t*c)) :
    Avoids k (colOR m t) r c:=by
  classical
  have exists_offset (x:Mark (colOR m t) r c):∃a< t,m x.row (t*x.col+a)=true:=
    occupied (of_decide_eq_true x.hit)
  let off:=fun x => Classical.choose (exists_offset x)
  have has:=fun x => Classical.choose_spec (exists_offset x)
  let f:Mark (colOR m t) r c→ Mark m r (t*c):=fun x =>
    ⟨x.row,t*x.col+off x,x.rowBound,within x.colBound (has x).1,(has x).2⟩
  exact reflects h f (fun _ _ lt=> lt) (fun a _ lt=> block_lt lt (has a).1)
private def index (xs:List Nat) (i:Nat):=xs[i]?.getD 0
private theorem index_at (xs:List Nat) (i:Nat) (h:i< xs.length):index xs i=xs[i]:=by
  simp [index,List.getElem?_eq_getElem h]
private theorem index_order {xs:List Nat} {c i j:Nat}
    (sub:xs.Sublist (List.range c)) (hi:i< xs.length) (hj:j< xs.length) (lt:i< j) :
    index xs i< index xs j:=by
  rw [index_at _ _ hi,index_at _ _ hj]
  exact (List.pairwise_lt_range.sublist sub).rel_getElem_of_lt hi hj lt
private theorem index_bound {xs:List Nat} {c i:Nat}
    (sub:xs.Sublist (List.range c)) (hi:i< xs.length):index xs i< c:=by
  rw [index_at _ _ hi]
  exact List.mem_range.mp (sub.subset (List.getElem_mem hi))
private theorem index_sum (xs:List Nat) (f:Nat→ Nat) :
    sum xs.length (fun j => f (index xs j))=(xs.map f).sum:=by
  rw [←range_sum]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have lt:j< xs.length:=by simpa using h2
    simp [index_at _ _ lt]
theorem row_restriction {k t r c:Nat} {m:Matrix} (h:Avoids k m (t*r) c)
    (i:Nat) (hi:i< r) (js:List Nat) (sub:js.Sublist (List.range c)) :
    (js.map (stripHeight m t i)).sum ≤ extremalMass k t js.length:=by
  let a:Matrix:=fun b j => m (t*i+b) (index js j)
  let f:Mark a t js.length→ Mark m (t*r) c:=fun z =>
    ⟨t*i+z.row,index js z.col,within hi z.rowBound,index_bound sub z.colBound,z.hit⟩
  have ok:=reflects h f (fun _ _ lt=> Nat.add_lt_add_left lt _) (fun x y ord=> index_order sub x.colBound y.colBound ord)
  have eq:mass a t js.length=(js.map (stripHeight m t i)).sum:=by
    unfold mass rowSum
    rw [transpose_sum]
    exact index_sum js (stripHeight m t i)
  exact eq ▸ extremal_upper k _ _ _ ok
theorem col_restriction {k t r c:Nat} {m:Matrix} (h:Avoids k m r (t*c))
    (j:Nat) (hj:j< c) (rs:List Nat) (sub:rs.Sublist (List.range r)) :
    (rs.map (stripHeight (transpose m) t j)).sum ≤ extremalMass k rs.length t:=by
  let a:Matrix:=fun i b => m (index rs i) (t*j+b)
  let f:Mark a rs.length t→ Mark m r (t*c):=fun z =>
    ⟨index rs z.row,t*j+z.col,index_bound sub z.rowBound,within hj z.colBound,z.hit⟩
  have ok:=reflects h f (fun x y ord=> index_order sub x.rowBound y.rowBound ord) (fun _ _ lt=> Nat.add_lt_add_left lt _)
  have eq:mass a rs.length t=(rs.map (stripHeight (transpose m) t j)).sum:=index_sum rs (stripHeight (transpose m) t j)
  exact eq ▸ extremal_upper k _ _ _ ok
private def localPattern {α β:Type} {r c:α→ Nat} {r' c':β→ Nat} (g:Pattern r c)
    (p:α→ Prop) (f:α→β) (pg:p g.guard) (pc:p g.center) (pa:p g.afterCenter)
    (ps:∀s∈g.pairs,p s.1 ∧ p s.2)
    (row:∀x y,p x → p y → r x< r y → r' (f x)< r' (f y))
    (col:∀x y,p x → p y → c x< c y → c' (f x)< c' (f y)):Pattern r' c' where
  guard:=f g.guard
  center:=f g.center
  afterCenter:=f g.afterCenter
  pairs:=g.pairs.map (fun s => (f s.1,f s.2))
  first:=row _ _ pg pc g.first
  centerRows:=row _ _ pc pa g.centerRows
  capColumns:=⟨col _ _ pc pa g.capColumns.1,col _ _ pa pg g.capColumns.2⟩
  sideRows:=by
    intro s hs; obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hs
    obtain ⟨a,b,c⟩:=g.sideRows t ht
    obtain ⟨p1,p2⟩:=ps t ht
    exact ⟨row _ _ pg p1 a,row _ _ p1 pc b,row _ _ pa p2 c⟩
  sideColumns:=by
    intro s hs; obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hs
    obtain ⟨a,b⟩:=g.sideColumns t ht; obtain ⟨p1,p2⟩:=ps t ht
    exact ⟨col _ _ p1 p2 a,col _ _ p2 pc b⟩
  separated:=by
    apply List.pairwise_map.mpr
    exact g.separated.imp_of_mem (fun h₁ h₂ lt => col _ _ (ps _ h₁).2 (ps _ h₂).1 lt)
def diagonal (m:Matrix) (r c:Nat):Matrix:=
  fun i j => decide (i/r=j/c) && m (i%r) (j%c)
private theorem mod_order {x y t:Nat} (same:x/t=y/t) (lt:x< y):x%t< y%t:=by
  have a:=Nat.div_add_mod x t; have b:=Nat.div_add_mod y t; rw [same] at a; omega
theorem avoids_diagonal {k t r c:Nat} {m:Matrix} (h:Avoids k m r c) :
    Avoids k (diagonal m r c) (t*r) (t*c):=by
  intro G size
  have hr:0< r:=by
    have:=G.guard.rowBound; by_cases z:r=0 <;> simp_all <;> omega
  have hc:0< c:=by
    have:=G.guard.colBound; by_cases z:c=0 <;> simp_all <;> omega
  let M:=Mark (diagonal m r c) (t*r) (t*c)
  have eq (z:M):z.row/r=z.col/c:=of_decide_eq_true (Bool.and_eq_true_iff.mp z.hit).1
  let p:=fun z:M => z.row/r=G.guard.row/r
  have inside (z:M) (lower:G.guard.row≤ z.row) (upper:z.col≤ G.guard.col):p z:=by
    have lhs:=Nat.div_le_div_right (c:=r) lower
    have rhs:=Nat.div_le_div_right (c:=c) upper
    rw [←eq z,←eq G.guard] at rhs
    exact Nat.le_antisymm rhs lhs
  let raw:M→ Mark m r c:=fun z =>
    ⟨z.row%r,z.col%c,Nat.mod_lt _ hr,Nat.mod_lt _ hc,(Bool.and_eq_true_iff.mp z.hit).2⟩
  have gr:=G.first; have gc:=G.centerRows; obtain ⟨ce,ag⟩:=G.capColumns
  let smaller:=localPattern (r':=fun x=> x.row) (c':=fun x=> x.col) G p raw rfl (inside _ (by omega) (by omega)) (inside _ (by omega) (by omega))
    (by
      intro s hs; obtain ⟨l,a,b⟩:=G.sideRows s hs; obtain ⟨lc,ac⟩:=G.sideColumns s hs
      exact ⟨inside _ (by omega) (by omega),inside _ (by omega) (by omega)⟩)
    (by
      intro x y px py lt
      apply mod_order _ lt
      exact Eq.trans px py.symm)
    (by
      intro x y px py lt
      apply mod_order _ lt
      rw [←eq x,←eq y]
      exact Eq.trans px py.symm)
  apply h smaller
  simpa [smaller,localPattern] using size
private theorem single_sum (n i value:Nat) (hi:i< n) :
    sum n (fun j => if i=j then value else 0)=value:=by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases same:i=n
    · subst i
      have misses:sum n (fun j=> if n=j then value else 0)=sum n (fun _=>0):=
        sum_eq_on (by intro j hj; simp [show n≠j by omega])
      simp [sum,misses,constant_sum]
    · have lt:i< n:=by omega
      simpa [sum,same] using ih lt
private theorem div_index {d i a:Nat} (ha:a< d):(d*i+a)/d=i:=by
  rw [Nat.mul_add_div (by omega:0< d),Nat.div_eq_of_lt ha,Nat.add_zero]
private theorem mod_index {d i a:Nat} (ha:a< d):(d*i+a)%d=a:=by
  simp [Nat.mul_comm d i,Nat.mod_eq_of_lt ha]
theorem diagonal_mass (m:Matrix) (t r c:Nat) :
    mass (diagonal m r c) (t*r) (t*c)=t*mass m r c:=by
  have segment (i a j:Nat) (ha:a< r) :
      sum c (fun b=> if diagonal m r c (r*i+a) (c*j+b) then 1 else 0) =
        if i=j then rowSum m a c else 0:=by
    by_cases same:i=j
    · simp only [same,ite_true]
      exact sum_eq_on (by intro b hb; simp [diagonal,div_index ha,div_index hb,mod_index ha,mod_index hb])
    · simp only [same,ite_false]
      calc _=sum c (fun _=>0):=sum_eq_on (by
             intro b hb; simp [diagonal,div_index ha,div_index hb,same])
           _=0:=by simp [constant_sum]
  have fullRow (i a:Nat) (hi:i< t) (ha:a< r) :
      rowSum (diagonal m r c) (r*i+a) (t*c)=rowSum m a c:=by
    unfold rowSum
    rw [Nat.mul_comm t c,block_sum]
    rw [sum_eq_on (fun j _=> segment i a j ha)]
    exact single_sum _ _ _ hi
  unfold mass
  rw [Nat.mul_comm t r,block_sum]
  calc _=sum t (fun _=> sum r (fun a=> rowSum m a c)):=sum_eq_on (by
            intro i hi; exact sum_eq_on (fun a ha=> fullRow i a hi ha))
       _=_:=constant_sum _ _
noncomputable def family (k:Nat):DequeMatrix.Extremal where
  allowed:=fun r c m=> Avoids k m r c
  ext:=extremalMass k
  upper:=extremal_upper k
  blowup:=by
    intro r c t
    let a:=largestMatrix k r c
    exact ⟨diagonal a r c,avoids_diagonal (Classical.choose_spec (maximizer k r c)).1,
      Nat.le_of_eq (diagonal_mass a t r c).symm⟩
  rowsOR:=fun _ _ _ _ h => avoids_rowsOR h
  colsOR:=fun _ _ _ _ h => avoids_colsOR h
  rowSub:=fun _ _ _ _ h => row_restriction h
  colSub:=fun _ _ _ _ h => col_restriction h
structure OrderedRule where
  allows:Matrix → Nat → Nat → Prop
  zero:∀r c,allows (fun _ _=> false) r c
  pull:∀{m a r c s t},allows m r c →
    ∀f:Mark a s t→ Mark m r c,
      (∀x y,x.row< y.row→(f x).row<(f y).row) →
      (∀x y,x.col< y.col→(f x).col<(f y).col) → allows a s t
  copies:∀{m r c},allows m r c→∀t,allows (diagonal m r c) (t*r) (t*c)
namespace OrderedRule
variable (A:OrderedRule)
private theorem witness (r c:Nat) :
    ∃ m:Matrix,A.allows m r c ∧ ∀a:Matrix,A.allows a r c→ mass a r c≤ mass m r c:=by
  let p:=fun n=>∃m:Matrix,A.allows m r c ∧ mass m r c=n
  let z:Matrix:=fun _ _=> false
  obtain ⟨b,_,⟨m,good,eq⟩,best⟩:=max_in_segment p (r*c)
    ⟨mass z r c,mass_cap z r c,⟨z,A.zero r c,rfl⟩⟩
  exact ⟨m,good,fun a ok=> eq ▸ best _ (mass_cap a _ _) ⟨a,ok,rfl⟩⟩
noncomputable def largest (r c:Nat):Matrix:=Classical.choose (A.witness r c)
theorem valid (r c:Nat):A.allows (A.largest r c) r c:=
  (Classical.choose_spec (A.witness r c)).1
noncomputable def limit (r c:Nat):=mass (A.largest r c) r c
theorem bound (r c:Nat) (a:Matrix) (h:A.allows a r c) :
    mass a r c≤ A.limit r c:=(Classical.choose_spec (A.witness r c)).2 a h
theorem avoids_rowsOR {t r c:Nat} {m:Matrix} (h:A.allows m (t*r) c) :
    A.allows (rowOR m t) r c:=by
  classical
  have exists_offset (x:Mark (rowOR m t) r c):∃a< t,m (t*x.row+a) x.col=true:=
    occupied (of_decide_eq_true x.hit)
  let off:=fun x => Classical.choose (exists_offset x)
  have has:=fun x => Classical.choose_spec (exists_offset x)
  let f:Mark (rowOR m t) r c→ Mark m (t*r) c:=fun x =>
    ⟨t*x.row+off x,x.col,within x.rowBound (has x).1,x.colBound,(has x).2⟩
  exact A.pull h f (fun a _ lt => block_lt lt (has a).1) (fun _ _ lt=> lt)
theorem avoids_colsOR {t r c:Nat} {m:Matrix} (h:A.allows m r (t*c)) :
    A.allows (colOR m t) r c:=by
  classical
  have exists_offset (x:Mark (colOR m t) r c):∃a< t,m x.row (t*x.col+a)=true:=
    occupied (of_decide_eq_true x.hit)
  let off:=fun x => Classical.choose (exists_offset x)
  have has:=fun x => Classical.choose_spec (exists_offset x)
  let f:Mark (colOR m t) r c→ Mark m r (t*c):=fun x =>
    ⟨x.row,t*x.col+off x,x.rowBound,within x.colBound (has x).1,(has x).2⟩
  exact A.pull h f (fun _ _ lt=> lt) (fun a _ lt=> block_lt lt (has a).1)
theorem row_restriction {t r c:Nat} {m:Matrix} (h:A.allows m (t*r) c)
    (i:Nat) (hi:i< r) (js:List Nat) (sub:js.Sublist (List.range c)) :
    (js.map (stripHeight m t i)).sum ≤ A.limit t js.length:=by
  let a:Matrix:=fun b j => m (t*i+b) (index js j)
  let f:Mark a t js.length→ Mark m (t*r) c:=fun z =>
    ⟨t*i+z.row,index js z.col,within hi z.rowBound,index_bound sub z.colBound,z.hit⟩
  have ok:=A.pull h f (fun _ _ lt=> Nat.add_lt_add_left lt _) (fun x y ord=> index_order sub x.colBound y.colBound ord)
  have eq:mass a t js.length=(js.map (stripHeight m t i)).sum:=by
    unfold mass rowSum
    rw [transpose_sum]
    exact index_sum js (stripHeight m t i)
  exact eq ▸ A.bound _ _ _ ok
theorem col_restriction {t r c:Nat} {m:Matrix} (h:A.allows m r (t*c))
    (j:Nat) (hj:j< c) (rs:List Nat) (sub:rs.Sublist (List.range r)) :
    (rs.map (stripHeight (transpose m) t j)).sum ≤ A.limit rs.length t:=by
  let a:Matrix:=fun i b => m (index rs i) (t*j+b)
  let f:Mark a rs.length t→ Mark m r (t*c):=fun z =>
    ⟨index rs z.row,t*j+z.col,index_bound sub z.rowBound,within hj z.colBound,z.hit⟩
  have ok:=A.pull h f (fun x y ord=> index_order sub x.rowBound y.rowBound ord) (fun _ _ lt=> Nat.add_lt_add_left lt _)
  have eq:mass a rs.length t=(rs.map (stripHeight (transpose m) t j)).sum:=index_sum rs (stripHeight (transpose m) t j)
  exact eq ▸ A.bound _ _ _ ok
noncomputable def extremal:DequeMatrix.Extremal where
  allowed:=fun r c m=> A.allows m r c
  ext:=A.limit
  upper:=A.bound
  blowup:=by
    intro r c t
    exact ⟨diagonal (A.largest r c) r c,A.copies (A.valid r c) t,
      Nat.le_of_eq (diagonal_mass (A.largest r c) t r c).symm⟩
  rowsOR:=fun _ _ _ _ h=> A.avoids_rowsOR h
  colsOR:=fun _ _ _ _ h=> A.avoids_colsOR h
  rowSub:=fun _ _ _ _ h=> A.row_restriction h
  colSub:=fun _ _ _ _ h=> A.col_restriction h
end OrderedRule
end DequeOscMatrix
namespace DequeCalendar.History
open DequeMatrix DequeOscMatrix
end DequeCalendar.History
end
/- BEGIN source module Audits.OscillatorFinite -/
section
variable {α β γ:Type _}
namespace DequeOscFinite
open DequeMatrix DequeOscMatrix
def total (xs:List α) (f:α→ Nat):=(xs.map f).sum
private theorem sum_eq (xs:List α) (f g:α→ Nat) (h:∀x∈xs,f x=g x) :
    total xs f=total xs g:=by simp [total,List.map_congr_left h]
theorem sum_le (xs:List α) (f g:α→ Nat) (h:∀x∈xs,f x≤ g x) :
    total xs f≤ total xs g:=by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun y hy=> h _ (List.mem_cons_of_mem _ hy)))
private theorem sum_add (xs:List α) (f g:α→ Nat) :
    total xs (fun x=> f x+g x)=total xs f+total xs g:=by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total] at *; omega
private theorem sum_mul (xs:List α) (d:Nat) (f:α→ Nat) :
    total xs (fun x=> d*f x)=d*total xs f:=by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,Nat.mul_add] at *; omega
theorem sum_const (xs:List α) (a:Nat):total xs (fun _=> a)=a*xs.length:=by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,Nat.mul_succ] at *; omega
private theorem switch (xs:List α) (ys:List β) (f:α→β→ Nat) :
    total xs (fun x=> total ys (f x))=total ys (fun y=> total xs (fun x=> f x y)):=by
  induction xs with
  | nil => simpa [total] using (sum_const ys 0).symm
  | cons x xs ih =>
    change total ys (f x)+total xs (fun x=> total ys (f x))=total ys (fun y=> f x y+_)
    rw [ih,sum_add]
    rfl
def bit (p:Prop) [Decidable p]:Nat:=if p then 1 else 0
theorem count_filter (xs:List α) (p:α→ Bool) :
    (xs.filter p).length=total xs (fun x=> bit (p x=true)):=by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e:p x <;> simp [total,List.filter,bit,e] at * <;> omega
private theorem sum_filter (xs:List α) (p:α→ Bool) (f:α→ Nat) :
    total (xs.filter p) f=total xs (fun x=> if p x then f x else 0):=by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e:p x <;> simp [total,List.filter,e] at * <;> omega
private theorem point (xs:List Nat) (nd:xs.Nodup) (i v:Nat) :
    total xs (fun u=> if u=i then v else 0)=if i∈xs then v else 0:=by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩:=List.nodup_cons.mp nd
    change (if x=i then v else 0)+total xs (fun u=> if u=i then v else 0)=_
    rw [ih tail]; by_cases e:x=i <;> simp_all [eq_comm]
private theorem unique_sum {xs:List Nat} (nd:xs.Nodup) {p:Nat→ Bool}
    (uniq:∀x∈xs,∀y∈xs,p x → p y → x=y) :
    total xs (fun u=> bit (p u=true))≤1:=by
  classical
  by_cases some:∃x∈xs,p x
  · obtain ⟨a,ha,yes⟩:=some
    have eq:=sum_eq xs (fun u=> bit (p u=true)) (fun u=> if u=a then 1 else 0) (by
      intro u hu
      by_cases e:p u=true
      · simp [bit,uniq u hu a ha e yes,yes]
      · have d:u≠a:=by intro v; subst u; contradiction
        simp [bit,e,d])
    rw [eq,point xs nd a 1]; simp [ha]
  · have eq:=sum_eq xs (fun u=> bit (p u=true)) (fun _=>0) (by
      intro x hx; have no:p x≠true:=fun yes=> some ⟨x,hx,yes⟩; simp [bit,no])
    rw [eq,sum_const]; simp
theorem singletons (xs:List Nat) (ys:List Nat) (nd:xs.Nodup) (p:Nat→ Nat→ Bool)
    (unique:∀ y∈ys,∀x∈xs,∀z∈xs,p x y → p z y → x=z) :
    total xs (fun x=>(ys.filter (p x)).length)≤ ys.length:=by
  calc _=total xs (fun x=> total ys (fun y=> bit (p x y=true))):=sum_eq _ _ _ (fun x _=> count_filter ys (p x))
       _=total ys (fun y=> total xs (fun x=> bit (p x y=true))):=switch _ _ _
       _≤ total ys (fun _=>1):=sum_le _ _ _ (fun y hy=> unique_sum nd (unique y hy))
       _=_:=by simp [sum_const]
abbrev Rule:=Nat → Matrix → Nat → Nat → Prop
structure Field (k:Nat) (rule:Rule:=Avoids) where
  m:Matrix
  r:Nat
  c:Nat
  valid:∀u v,m u v → u< r ∧ v< c
  excludes:rule k m r c
namespace Field
variable {rule:Rule}
def mark {k:Nat} (F:Field k rule) (u v:Nat) (h:F.m u v):Mark F.m F.r F.c:=
  ⟨u,v,(F.valid u v h).1,(F.valid u v h).2,h⟩
def count {k:Nat} (F:Field k rule) (rows cols:List Nat):Nat:=
  total rows (fun u=>(cols.filter (F.m u)).length)
def common {k:Nat} (F:Field k rule) (rows cols:List Nat):Prop:=
  ∃h:Mark F.m F.r F.c,(∀u∈rows,h.row< u) ∧ (∀v∈cols,v< h.col)
theorem every_pair {α:Type} (left right:Nat→α) (col:α→ Nat) (xs:List Nat)
    (ordered:xs.Pairwise (·<·)) (label:∀x∈xs,col (left x)=x ∧ col (right x)=x) (k:Nat)
    (enough:2*k≤ xs.length) :
    ∃ pairs:List (α×α),pairs.length=k ∧
      (∀z∈pairs,∃x∈xs,∃y∈xs,x< y ∧ z=(left x,right y)) ∧
      pairs.Pairwise (fun a b=> col a.2< col b.1):=by
  induction k generalizing xs with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    cases xs with
    | nil => simp at enough
    | cons x rest =>
      cases rest with
      | nil => simp at enough; omega
      | cons y ys =>
        obtain ⟨xf,tail⟩:=List.pairwise_cons.mp ordered
        obtain ⟨yf,sort⟩:=List.pairwise_cons.mp tail
        have extend:∀z∈ys,z∈x::y::ys:=fun z hz=> by simp [hz]
        have lower:2*k≤ ys.length:=by simp at enough; omega
        obtain ⟨ps,sz,wit,inc⟩:=ih ys sort (fun z hz=> label _ (extend _ hz)) lower
        have mx:x∈x::y::ys:=by simp
        have my:y∈x::y::ys:=by simp
        refine ⟨(left x,right y)::ps,by simp [sz],?_,List.pairwise_cons.mpr ⟨?_,inc⟩⟩
        · intro z hz; rcases List.mem_cons.mp hz with eq | hz
          · exact ⟨x,mx,y,my,xf y List.mem_cons_self,eq⟩
          · obtain ⟨a,ha,b,hb,lt,ez⟩:=wit z hz
            exact ⟨a,extend _ ha,b,extend _ hb,lt,ez⟩
        · intro z hz; obtain ⟨a,ha,b,_,_,rfl⟩:=wit z hz
          change col (right y)< col (left a)
          rw [(label y my).2,(label a (extend _ ha)).1]
          exact yf a ha
theorem rich_blocks {k:Nat} (F:Field k) (H A B:Mark F.m F.r F.c)
    (uAB:A.row< B.row) (vAB:A.col< B.col) (guardRow:H.row< A.row) (cap:B.col< H.col)
    (xs:List Nat) (ord:xs.Pairwise (·<·)) (size:2*k≤ xs.length)
    (below:∀x∈xs,x< A.col)
    (support:∀x∈xs,∃l r:Mark F.m F.r F.c,
      l.col=x ∧ r.col=x ∧ H.row< l.row ∧ l.row< A.row ∧ B.row< r.row):False:=by
  classical
  let pick (x:Nat):=if hx:x∈xs then Classical.choose (support x hx) else A
  let later (x:Nat):=if hx:x∈xs then Classical.choose (Classical.choose_spec (support x hx)) else B
  have cert (x:Nat) (hx:x∈xs) :
      (pick x).col=x ∧ (later x).col=x ∧ H.row<(pick x).row ∧ (pick x).row< A.row ∧ B.row<(later x).row:=by
    simpa [pick,later,hx] using Classical.choose_spec (Classical.choose_spec (support x hx))
  obtain ⟨ps,sz,witness,sep⟩:=every_pair pick later (fun x=> x.col) xs ord (fun x hx=>⟨(cert x hx).1,(cert x hx).2.1⟩) k size
  let pat:Pattern (fun z:Mark F.m F.r F.c=> z.row) (fun z=> z.col):={
    guard:=H,center:=A,afterCenter:=B,pairs:=ps,first:=guardRow,centerRows:=uAB,
    capColumns:=⟨vAB,cap⟩,separated:=sep,
    sideRows:=by
      intro z hz; obtain ⟨x,hx,y,hy,_,rfl⟩:=witness z hz
      exact ⟨(cert x hx).2.2.1,(cert x hx).2.2.2.1,(cert y hy).2.2.2.2⟩
    sideColumns:=by
      intro z hz; obtain ⟨x,hx,y,hy,lt,rfl⟩:=witness z hz
      simpa [(cert x hx).1,(cert y hy).2.1] using And.intro lt (below y hy) }
  exact F.excludes pat sz
def hits (rows cols:List Nat) (p:Nat→ Nat→ Bool):Nat:=
  total rows (fun u=>(cols.filter (p u)).length)
private theorem hits_sum (rows cols:List Nat) (p:Nat→ Nat→ Bool) :
    hits rows cols p=total rows (fun u=> total cols (fun v=> bit (p u v=true))):=
  sum_eq _ _ _ (fun u _=> count_filter cols (p u))
theorem hit_split (rows cols:List Nat) (p a b:Nat→ Nat→ Bool)
    (covers:∀u∈rows,∀v∈cols,p u v → a u v ∨ b u v) :
    hits rows cols p≤ hits rows cols a+hits rows cols b:=by
  rw [hits_sum,hits_sum,hits_sum,←sum_add]
  apply sum_le
  intro u hu; rw [←sum_add]
  apply sum_le
  intro v hv
  by_cases h:p u v
  · rcases covers u hu v hv h with ha | hb
    · simp [bit,h,ha]
    · simp [bit,h,hb]
  · simp [bit,h]
private theorem antichain (rows cols:List Nat) (ndR:rows.Nodup) (ndC:cols.Nodup)
    (p:Nat→ Nat→ Bool)
    (anti:∀u∈rows,∀z∈rows,u< z → ∀a∈cols,∀b∈cols,a< b → p u a → ¬p z b) :
    hits rows cols p≤ rows.length+cols.length:=by
  let earlier:=fun u v => cols.any (fun a=> decide (a< v) && p u a)
  let first:=fun u v => p u v && !earlier u v
  let rest:=fun u v => p u v && earlier u v
  have iff (u v:Nat):earlier u v ↔ ∃a∈cols,a< v ∧ p u a:=by simp [earlier,List.any_eq_true]
  have all:=hit_split rows cols p first rest (by
    intro u _ v _ h
    by_cases old:earlier u v <;> simp [first,rest,old,h])
  have least (u x y:Nat) (hx:x∈cols) (lt:x< y) (hit:first u x):¬first u y:=by
    have xh:p u x:=(Bool.and_eq_true_iff.mp hit).1
    have yOld:=(iff u y).2 ⟨x,hx,lt,xh⟩
    simp [first,yOld]
  have one (u:Nat) (_:u∈rows):(cols.filter (first u)).length≤1:=by
    rw [count_filter]
    apply unique_sum ndC
    intro x hx y hy px py
    rcases Nat.lt_trichotomy x y with lt | eq | gt
    · exact False.elim (least u x y hx lt px py)
    · exact eq
    · exact False.elim (least u y x hy gt py px)
  have single:hits rows cols first≤ rows.length:=by
    exact Nat.le_trans (sum_le rows _ (fun _=>1) one) (Nat.le_of_eq (by simp [sum_const]))
  have stop (u z v:Nat) (hu:u∈rows) (hz:z∈rows) (hv:v∈cols) (lt:u< z) (pu:rest u v):¬rest z v:=by
    obtain ⟨_,yes⟩:=Bool.and_eq_true_iff.mp pu
    obtain ⟨a,ha,av,pa⟩:=(iff u v).1 yes
    have no:=anti u hu z hz lt a ha v hv av pa
    intro hh; exact no (Bool.and_eq_true_iff.mp hh).1
  have many:hits rows cols rest≤ cols.length:=by
    apply singletons _ _ ndR
    intro v hv u hu z hz pu pz
    rcases Nat.lt_trichotomy u z with lt | eq | gt
    · exact False.elim (stop u z v hu hz hv lt pu pz)
    · exact eq
    · exact False.elim (stop z u v hz hu hv gt pz pu)
  omega
theorem prefix_count (xs ys:List Nat) (ord:xs.Pairwise (·<·))
    (i:Nat) (hi:i< xs.length) (p:Nat→ Bool) (sub:∀x∈xs,x∈ys ∧ p x) :
    i≤(ys.filter (fun a=> p a && decide (a< xs[i]))).length:=by
  have nd:(xs.take i).Nodup:=(List.take_sublist _ _).nodup (ord.imp Nat.ne_of_lt)
  have incl:xs.take i ⊆ ys.filter (fun a=> p a && decide (a< xs[i])):=by
    intro x hx
    obtain ⟨j,hj,ev⟩:=List.mem_iff_getElem.mp hx
    have jj:j< i:=by simpa [Nat.min_eq_left (by omega:i≤ xs.length)] using hj
    have inx:=List.mem_of_mem_take hx
    obtain ⟨hy,px⟩:=sub _ inx
    have lower:=ord.rel_getElem_of_lt (by omega:j< xs.length) hi jj
    have eq:xs[j]=x:=by simpa using ev
    rw [eq] at lower
    exact List.mem_filter.mpr ⟨hy,by simp [px,lower]⟩
  have bound:=nd.length_le_of_subset incl
  simpa [Nat.min_eq_left (by omega:i≤ xs.length)] using bound
theorem shared_cost {k:Nat} (F:Field k) (rows cols:List Nat)
    (ndR:rows.Nodup) (ordC:cols.Pairwise (·<·)) (guard:F.common rows cols)
    (future:∀x∈cols,∃z:Mark F.m F.r F.c,z.col=x ∧ ∀u∈rows,u< z.row) :
    F.count rows cols ≤ (2*k+1)*rows.length+2*cols.length:=by
  obtain ⟨H,hrows,hcols⟩:=guard
  let old:=fun u x=> rows.any (fun t=> decide (t< u) && F.m t x)
  have old_iff (u x:Nat):old u x ↔ ∃t∈rows,t< u ∧ F.m t x:=by simp [old,List.any_eq_true]
  let lower:=fun u x=> cols.filter (fun a=> old u a && decide (a< x))
  let rich:=fun u x=> decide (2*k≤(lower u x).length)
  let major:=fun u x=> F.m u x && rich u x
  let minor:=fun u x=> F.m u x && !rich u x
  have cover:=hit_split rows cols F.m major minor (by intro u _ v _ h; cases a:rich u v <;> simp [a,h,major,minor])
  have firstCost:hits rows cols major≤ rows.length+cols.length:=by
    apply antichain _ _ ndR (ordC.imp Nat.ne_of_lt)
    intro u hu v hv uv a ha b hb ab ma mb
    obtain ⟨pA,ra⟩:=Bool.and_eq_true_iff.mp ma
    have pB:=(Bool.and_eq_true_iff.mp mb).1
    let A:=F.mark u a pA
    let B:=F.mark v b pB
    apply F.rich_blocks H A B uv ab (hrows u hu) (hcols b hb) (lower u a)
      (List.Pairwise.filter _ ordC) (of_decide_eq_true ra)
    · intro x hx
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2).2
    · intro x hx
      obtain ⟨used,inRange⟩:=List.mem_filter.mp hx
      obtain ⟨l,hl,lu,has⟩:=(old_iff u x).1 (Bool.and_eq_true_iff.mp inRange).1
      obtain ⟨q,eq,later⟩:=future x used
      exact ⟨F.mark l x has,q,rfl,eq,hrows l hl,lu,later v hv⟩
  let newHit:=fun u x=> F.m u x && !old u x
  let repeated:=fun u x=> old u x && !rich u x
  have pieces:=hit_split rows cols minor newHit repeated (by
    intro u _ x _ m; obtain ⟨t,hm⟩:=Bool.and_eq_true_iff.mp m
    cases o:old u x <;> simp_all [newHit,repeated])
  have initial:hits rows cols newHit≤ cols.length:=by
    apply singletons _ _ ndR
    intro x _ u hu v hv t z
    have rule (a b:Nat) (ha:a∈rows) (ear:a< b) (oldH:newHit a x):¬newHit b x:=by
      have oldB:=(old_iff b x).2 ⟨a,ha,ear,(Bool.and_eq_true_iff.mp oldH).1⟩
      simp [newHit,oldB]
    rcases Nat.lt_trichotomy u v with lt | eq | gt
    · exact False.elim (rule u v hu lt t z)
    · exact eq
    · exact False.elim (rule v u hv gt z t)
  have limited (u:Nat) (_:u∈rows):(cols.filter (repeated u)).length≤2*k:=by
    let xs:=cols.filter (repeated u)
    apply Nat.le_of_not_gt
    intro long
    have hx:xs[2*k]∈xs:=List.getElem_mem long
    have casesX (x:Nat) (mem:x∈xs):x∈cols ∧ old u x ∧ ¬rich u x:=by
      obtain ⟨h,a⟩:=List.mem_filter.mp mem
      have item:=Bool.and_eq_true_iff.mp (show (old u x && !(rich u x))=true from a)
      exact ⟨h,item.1,by simpa using item.2⟩
    have low:=prefix_count xs cols (List.Pairwise.filter _ ordC) (2*k) long (old u)
      (fun x h=>⟨(casesX x h).1,(casesX x h).2.1⟩)
    exact (casesX _ hx).2.2 (decide_eq_true low)
  have repCost:hits rows cols repeated≤(2*k)*rows.length:=
    Nat.le_trans (sum_le rows _ _ limited) (Nat.le_of_eq (sum_const _ _))
  change hits rows cols F.m≤_
  rw [Nat.add_mul,Nat.one_mul]
  omega
def Shared {k:Nat} (F:Field k rule):Prop:=
  ∀ (rows cols:List Nat),rows.Nodup → cols.Pairwise (·<·) → F.common rows cols →
    (∀x∈cols,∃z:Mark F.m F.r F.c,z.col=x ∧ ∀u∈rows,u< z.row) →
    F.count rows cols ≤ (2*k+1)*rows.length+2*cols.length
def part (rows:List Nat) (owner:Nat→ Nat) (i:Nat):=rows.filter (fun u=> decide (owner u=i))
private theorem part_iff {rows:List Nat} {owner:Nat→ Nat} {u i:Nat} :
    u∈part rows owner i ↔ u∈rows ∧ owner u=i:=by simp [part]
private theorem partition_total (rows:List Nat) (owner:Nat→ Nat) (B:Nat)
    (valid:∀u∈rows,owner u< B) (f:Nat→ Nat) :
    total (List.range B) (fun i=> total (part rows owner i) f)=total rows f:=by
  calc _=total (List.range B) (fun i=> total rows (fun u=> if i=owner u then f u else 0)):=by
         apply sum_eq; intro i _
         simp only [part,sum_filter,decide_eq_true_eq]
         exact sum_eq _ _ _ (by intro u _; by_cases e:i=owner u <;> simp_all [eq_comm])
       _=total rows (fun u=> total (List.range B) (fun i=> if i=owner u then f u else 0)):=switch _ _ _
       _=total rows f:=sum_eq _ _ _ (by
         intro u hu; have loc:=List.mem_range.mpr (valid u hu)
         simp [point,List.nodup_range,loc])
private theorem partition_len (rows:List Nat) (owner:Nat→ Nat) (B:Nat) (valid:∀u∈rows,owner u< B) :
    total (List.range B) (fun i=>(part rows owner i).length)=rows.length:=by
  simpa [sum_const] using partition_total rows owner B valid (fun _=>1)
private theorem col_cover {k:Nat} (F:Field k rule) (rows cols:List Nat) (a b:Nat→ Bool)
    (covers:∀u∈rows,∀v∈cols,F.m u v → a v ∨ b v) :
    F.count rows cols ≤ F.count rows (cols.filter a)+F.count rows (cols.filter b):=by
  have bound:=hit_split rows cols F.m (fun u v=> F.m u v && a v) (fun u v=> F.m u v && b v) (by
    intro u hu v hv hit; rcases covers _ hu _ hv hit with x | x <;> simp [x,hit])
  have eq (p:Nat→ Bool):hits rows cols (fun u v=> F.m u v && p v)=F.count rows (cols.filter p):=by
    unfold hits count
    apply sum_eq; intro u _
    simp only [List.filter_filter]
  exact eq a ▸ eq b ▸ bound
private theorem col_cover3 {k:Nat} (F:Field k rule) (rows cols:List Nat) (a b c:Nat→ Bool)
    (covers:∀u∈rows,∀v∈cols,F.m u v → a v ∨ b v ∨ c v) :
    F.count rows cols ≤ F.count rows (cols.filter a)+F.count rows (cols.filter b)+F.count rows (cols.filter c):=by
  have one:=F.col_cover rows cols (fun v=> a v || b v) c (by
    intro u hu v hv hit; rcases covers u hu v hv hit with x | x | x <;> simp [x])
  have two:=F.col_cover rows (cols.filter (fun v=> a v || b v)) a b (by
    intro _ _ v hv _; simpa using (List.mem_filter.mp hv).2)
  have eqA:(cols.filter (fun v=> a v || b v)).filter a=cols.filter a:=by
    simp only [List.filter_filter]
    apply List.filter_congr; intro v _; cases a v <;> simp
  have eqB:(cols.filter (fun v=> a v || b v)).filter b=cols.filter b:=by
    simp only [List.filter_filter]
    apply List.filter_congr; intro v _; cases b v <;> simp
  rw [eqA,eqB] at two; omega
private def occurs {k:Nat} (F:Field k rule) (rows:List Nat) (owner:Nat→ Nat) (i v:Nat):=
  rows.any (fun u=> decide (owner u=i) && F.m u v)
private def forward {k:Nat} (F:Field k rule) (rows:List Nat) (owner:Nat→ Nat) (i v:Nat):=
  rows.any (fun u=> decide (i< owner u) && F.m u v)
private def finalCol {k:Nat} (F:Field k rule) (rows:List Nat) (owner:Nat→ Nat) (i v:Nat):=
  F.occurs rows owner i v && !F.forward rows owner i v
private theorem occurs_iff {k:Nat} {F:Field k rule} {rows:List Nat} {owner:Nat→ Nat} {i v:Nat} :
    F.occurs rows owner i v ↔ ∃u∈rows,owner u=i ∧ F.m u v:=by simp [occurs,List.any_eq_true]
private theorem forward_iff {k:Nat} {F:Field k rule} {rows:List Nat} {owner:Nat→ Nat} {i v:Nat} :
    F.forward rows owner i v ↔ ∃u∈rows,i< owner u ∧ F.m u v:=by simp [forward,List.any_eq_true]
private theorem unique_final {k:Nat} (F:Field k rule) (rows:List Nat) (owner:Nat→ Nat)
    {i j v:Nat} (a:F.finalCol rows owner i v) (b:F.finalCol rows owner j v):i=j:=by
  have neq {x y:Nat} (lt:x< y) (cx:F.finalCol rows owner x v) (cy:F.finalCol rows owner y v):False:=by
    obtain ⟨u,hu,eq,hit⟩:=occurs_iff.mp (Bool.and_eq_true_iff.mp cy).1
    have fw:F.forward rows owner x v:=forward_iff.mpr ⟨u,hu,eq ▸ lt,hit⟩
    simp [finalCol,fw] at cx
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (neq lt a b)
  · exact eq
  · exact False.elim (neq gt b a)
def band (rows:List Nat) (base width:Nat):=∀u∈rows,base≤ u ∧ u< base+width
private def groupNo (base w u:Nat):=(u-base)/w
private theorem in_group {rows:List Nat} {base B w:Nat} (ok:band rows base (B*w))
    (pw:0< w) {u:Nat} (mem:u∈rows) :
    groupNo base w u< B ∧ base+groupNo base w u*w≤ u ∧ u< base+groupNo base w u*w+w:=by
  obtain ⟨lo,hi⟩:=ok u mem
  have floor:=Nat.div_add_mod (u-base) w
  have md:=Nat.mod_lt (u-base) pw
  rw [Nat.mul_comm w] at floor
  unfold groupNo
  exact ⟨(Nat.div_lt_iff_lt_mul pw).2 (by omega),by omega,by omega⟩
private theorem group_order {rows:List Nat} {base B w u z:Nat} (ok:band rows base (B*w))
    (pw:0< w) (hu:u∈rows) (hz:z∈rows) (lt:groupNo base w u< groupNo base w z):u< z:=by
  have ubd:=(in_group ok pw hu).2.2
  have zbd:=(in_group ok pw hz).2.1
  have ord:(groupNo base w u+1)*w≤ groupNo base w z*w:=Nat.mul_le_mul_right w lt
  rw [Nat.succ_mul] at ord; omega
private theorem next_band {rows:List Nat} {base B w:Nat} (ok:band rows base (B*w))
    (pw:0< w) (i:Nat):band (part rows (groupNo base w) i) (base+i*w) w:=by
  intro u hu; obtain ⟨pu,eq⟩:=part_iff.mp hu
  simpa [eq] using (in_group ok pw pu).2
private theorem unit_cost {k:Nat} (F:Field k rule) (rows cols:List Nat) (nd:rows.Nodup)
    (base:Nat) (ok:band rows base 1):F.count rows cols≤ cols.length:=by
  apply singletons _ _ nd
  intro _ _ x hx y hy _ _
  have:=ok x hx; have:=ok y hy; omega
private def charge (a b:Nat) (rows cols:List Nat):=a*rows.length+b*cols.length
private theorem split_charge (B a b:Nat) (row col:Nat→ List Nat) (R C:Nat)
    (rs:total (List.range B) (fun i=>(row i).length)≤ R)
    (cs:total (List.range B) (fun i=>(col i).length)≤ C) :
    total (List.range B) (fun i=> charge a b (row i) (col i))≤ a*R+b*C:=by
  unfold charge; rw [sum_add,sum_mul,sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ rs) (Nat.mul_le_mul_left _ cs)
private theorem col_budget (B:Nat) (cols:List Nat) (test:Nat→ Nat→ Bool) :
    total (List.range B) (fun i=>(cols.filter (test i)).length)≤ B*cols.length:=by
  calc _≤ total (List.range B) (fun _=> cols.length):=sum_le _ _ _ (fun _ _=> List.length_filter_le _ _)
       _=_:=by simp [sum_const,Nat.mul_comm]
theorem guarded_of_shared {k:Nat} (F:Field k rule) (shared:F.Shared) (B:Nat) (pos:0< B) (d:Nat)
    (rows cols:List Nat) (nd:rows.Nodup) (sort:cols.Pairwise (·<·)) (base:Nat)
    (loc:band rows base (B^d)) (guard:F.common rows cols) :
    F.count rows cols≤(d+1)*charge (2*k+1) (2*B) rows cols:=by
  induction d generalizing rows cols base with
  | zero =>
    have one:=F.unit_cost rows cols nd base (by simpa using loc)
    have cover:cols.length≤2*B*cols.length:=by
      have:=Nat.mul_le_mul_right cols.length (show 1≤2*B by omega); simpa using this
    simp only [Nat.zero_add,Nat.one_mul,charge]; omega
  | succ d ih =>
    let w:=B^d
    let owner:=groupNo base w
    have pw:0< w:=Nat.pow_pos pos
    have span:band rows base (B*w):=by simpa [w,Nat.pow_succ,Nat.mul_comm] using loc
    let row:=part rows owner
    let col:=fun i=> cols.filter (F.finalCol rows owner i)
    let share:=fun i=> cols.filter (F.forward rows owner i)
    have inside (u:Nat) (hu:u∈rows):owner u< B:=(in_group span pw hu).1
    have rsum:=partition_len rows owner B inside
    have csum:total (List.range B) (fun i=>(col i).length)≤ cols.length:=
      singletons _ _ List.nodup_range _ (fun _ _ _ _ _ _ a b=> F.unique_final rows owner a b)
    have pay (i:Nat) :
        F.count (row i) (share i)≤ charge (2*k+1) 2 (row i) (share i):=by
      obtain ⟨H,early,high⟩:=guard
      apply shared _ _ (List.filter_sublist.nodup nd) (List.Pairwise.filter _ sort)
        ⟨H,fun u hu=> early _ (part_iff.mp hu).1,fun x hx=> high _ (List.mem_filter.mp hx).1⟩
      intro x hx
      obtain ⟨v,hv,later,hit⟩:=forward_iff.mp (List.mem_filter.mp hx).2
      refine ⟨F.mark v x hit,rfl,?_⟩
      intro u hu
      obtain ⟨ru,iu⟩:=part_iff.mp hu
      apply group_order span pw ru hv
      change owner u< owner v
      rw [iu]; exact later
    have keep (i:Nat) :
        F.count (row i) (col i)≤(d+1)*charge (2*k+1) (2*B) (row i) (col i):=by
      obtain ⟨H,early,high⟩:=guard
      exact ih _ _ (List.filter_sublist.nodup nd) (List.Pairwise.filter _ sort) (base+i*w)
        (next_band span pw i) ⟨H,fun _ hu=> early _ (part_iff.mp hu).1,
          fun _ hx=> high _ (List.mem_filter.mp hx).1⟩
    have each (i:Nat) (_:i∈List.range B) :
        F.count (row i) cols≤ charge (2*k+1) 2 (row i) (share i)+(d+1)*charge (2*k+1) (2*B) (row i) (col i):=by
      have spl:=F.col_cover (row i) cols (F.forward rows owner i) (F.finalCol rows owner i) (by
        intro u hu x _ hit
        obtain ⟨inR,same⟩:=part_iff.mp hu
        have seen:=occurs_iff.mpr ⟨u,inR,same,hit⟩
        by_cases adv:F.forward rows owner i x <;> simp [finalCol,seen,adv])
      exact Nat.le_trans spl (Nat.add_le_add (pay i) (keep i))
    have whole:=sum_le (List.range B) _ _ each
    rw [sum_add,sum_mul] at whole
    have partitions:=partition_total rows owner B inside (fun u=>(cols.filter (F.m u)).length)
    change total (List.range B) (fun i=> F.count (row i) cols)=F.count rows cols at partitions
    rw [partitions] at whole
    have sh:=split_charge B (2*k+1) 2 row share rows.length (B*cols.length)
      (Nat.le_of_eq rsum) (col_budget B cols _)
    have rest:=split_charge B (2*k+1) (2*B) row col rows.length cols.length (Nat.le_of_eq rsum) csum
    have paid:=Nat.le_trans whole (Nat.add_le_add sh (Nat.mul_le_mul_left (d+1) rest))
    have repr:(2*k+1)*rows.length+2*(B*cols.length)=charge (2*k+1) (2*B) rows cols:=by
      simp only [charge,Nat.mul_assoc]
    change F.count rows cols≤(2*k+1)*rows.length+2*(B*cols.length)+(d+1)*charge (2*k+1) (2*B) rows cols at paid
    rw [repr] at paid
    rw [Nat.succ_mul]
    omega
private def beforeCols {k:Nat} (F:Field k rule) (rows cols:List Nat) (owner:Nat→ Nat) (i:Nat):=
  cols.filter (fun v=> rows.any (fun u=> decide (owner u< i) && F.m u v))
private theorem before_iff {k:Nat} {F:Field k rule} {rows cols:List Nat} {owner:Nat→ Nat} {i v:Nat} :
    v∈F.beforeCols rows cols owner i ↔ v∈cols ∧ ∃u∈rows,owner u< i ∧ F.m u v:=by
  simp [beforeCols,List.any_eq_true]
private def below (xs:List Nat) (v:Nat):=xs.any (fun x=> decide (v< x))
private theorem below_iff {xs:List Nat} {v:Nat}:below xs v ↔ ∃x∈xs,v< x:=by
  simp [below,List.any_eq_true]
private theorem maximum (xs:List Nat) (ne:xs≠[]):∃m∈xs,∀v∈xs,v≤ m:=by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty:xs=[]
    · subst xs; simp
    · obtain ⟨m,hm,top⟩:=ih empty
      by_cases keep:x≤ m
      · refine ⟨m,List.mem_cons_of_mem _ hm,?_⟩
        intro v hv; rcases List.mem_cons.mp hv with e | h
        · exact e ▸ keep
        · exact top _ h
      · refine ⟨x,List.mem_cons_self,?_⟩
        intro v hv; rcases List.mem_cons.mp hv with e | h
        · omega
        · have:=top _ h; omega
private theorem count_empty {k:Nat} (F:Field k rule) (rows:List Nat):F.count rows []=0:=by
  simp [count,sum_const]
private theorem one_column {k:Nat} (F:Field k rule) (rows cols:List Nat) (few:cols.length≤1) :
    F.count rows cols≤ rows.length:=by
  have low:=sum_le rows (fun u=>(cols.filter (F.m u)).length) (fun _=>1)
    (fun _ _=> Nat.le_trans (List.length_filter_le _ _) few)
  simpa [sum_const,count] using low
theorem unrestricted_of_shared {k:Nat} (F:Field k rule) (shared:F.Shared) (B:Nat) (pos:0< B) (d:Nat)
    (rows cols:List Nat) (nd:rows.Nodup) (sort:cols.Pairwise (·<·)) (base:Nat)
    (loc:band rows base (B^d)) :
    F.count rows cols≤(d+1)^2*charge (2*k+2) (2*B*B) rows cols:=by
  induction d generalizing rows cols base with
  | zero =>
    have one:=F.unit_cost rows cols nd base (by simpa using loc)
    have cover:cols.length≤2*B*B*cols.length:=by
      have:=Nat.mul_le_mul_right cols.length (show 1≤2*B*B from Nat.mul_pos (by omega) pos); simpa using this
    simp only [Nat.zero_add,Nat.one_pow,Nat.one_mul,charge]; omega
  | succ d ih =>
    let w:=B^d
    let owner:=groupNo base w
    have pw:0< w:=Nat.pow_pos pos
    have span:band rows base (B*w):=by simpa [w,Nat.pow_succ,Nat.mul_comm] using loc
    let row:=part rows owner
    let past:=F.beforeCols rows cols owner
    let low:=fun i=> below (past i)
    let mid:=fun i v=> decide (v∈past i) && !low i v
    let tail:=fun i v=> F.occurs rows owner i v && !low i v && decide (v∉past i)
    let col:=fun i=> cols.filter (tail i)
    have inside (u:Nat) (hu:u∈rows):owner u< B:=(in_group span pw hu).1
    have rsum:=partition_len rows owner B inside
    have csum:total (List.range B) (fun i=>(col i).length)≤ cols.length:=by
      apply singletons _ _ List.nodup_range
      intro v hv i _ j _ ci cj
      have impossible {a b:Nat} (lt:a< b) (ca:tail a v) (cb:tail b v):False:=by
        obtain ⟨u,hu,eq,cell⟩:=occurs_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ca).1).1
        have before:v∈past b:=before_iff.mpr ⟨hv,u,hu,eq ▸ lt,cell⟩
        simp [tail,before] at cb
      rcases Nat.lt_trichotomy i j with lt | eq | gt
      · exact False.elim (impossible lt ci cj)
      · exact eq
      · exact False.elim (impossible gt cj ci)
    have lowCost (i:Nat) :
        F.count (row i) (cols.filter (low i))≤(d+1)*charge (2*k+1) (2*B) (row i) (cols.filter (low i)):=by
      by_cases trivial:past i=[]
      · have emp:cols.filter (low i)=[]:=by simp [low,below,trivial]
        simp [emp,count_empty]
      · obtain ⟨v,hv,top⟩:=maximum (past i) trivial
        obtain ⟨_,u,hu,early,hit⟩:=before_iff.mp hv
        apply F.guarded_of_shared shared B pos d _ _ (List.filter_sublist.nodup nd) (List.Pairwise.filter _ sort) (base+i*w)
          (next_band span pw i)
        refine ⟨F.mark u v hit,?_,?_⟩
        · intro z hz
          obtain ⟨rz,iz⟩:=part_iff.mp hz
          apply group_order span pw hu rz
          change owner z=i at iz
          change owner u< owner z; rw [iz]; exact early
        · intro x hx; obtain ⟨g,hg,xg⟩:=below_iff.mp (List.mem_filter.mp hx).2
          exact Nat.lt_of_lt_of_le xg (top _ hg)
    have midCost (i:Nat):F.count (row i) (cols.filter (mid i))≤(row i).length:=by
      apply F.one_column; rw [count_filter]
      apply unique_sum (sort.imp Nat.ne_of_lt)
      intro x _ y _ px py
      have not_lt {a b:Nat} (lt:a< b) (ca:mid i a) (cb:mid i b):False:=by
        have hb:b∈past i:=of_decide_eq_true (Bool.and_eq_true_iff.mp cb).1
        have yes:low i a:=below_iff.mpr ⟨b,hb,lt⟩
        simp [mid,yes] at ca
      rcases Nat.lt_trichotomy x y with lt | eq | gt
      · exact False.elim (not_lt lt px py)
      · exact eq
      · exact False.elim (not_lt gt py px)
    have keep (i:Nat) :
        F.count (row i) (col i)≤(d+1)^2*charge (2*k+2) (2*B*B) (row i) (col i):=
      ih _ _ (List.filter_sublist.nodup nd) (List.Pairwise.filter _ sort) (base+i*w) (next_band span pw i)
    have each (i:Nat) (_:i∈List.range B) :
        F.count (row i) cols ≤ (d+1)*charge (2*k+1) (2*B) (row i) (cols.filter (low i)) +
          (row i).length +(d+1)^2*charge (2*k+2) (2*B*B) (row i) (col i):=by
      have split:=F.col_cover3 (row i) cols (low i) (mid i) (tail i) (by
        intro u hu v _ hit
        obtain ⟨current,same⟩:=part_iff.mp hu
        have seen:=occurs_iff.mpr ⟨u,current,same,hit⟩
        by_cases lo:low i v <;> by_cases old:v∈past i <;> simp [mid,tail,lo,old,seen])
      exact Nat.le_trans split (Nat.add_le_add (Nat.add_le_add (lowCost i) (midCost i)) (keep i))
    have whole:=sum_le (List.range B) _ _ each
    rw [sum_add,sum_add,sum_mul,sum_mul] at whole
    have partitions:=partition_total rows owner B inside (fun u=>(cols.filter (F.m u)).length)
    change total (List.range B) (fun i=> F.count (row i) cols)=F.count rows cols at partitions
    rw [partitions,rsum] at whole
    let A:=charge (2*k+2) (2*B*B) rows cols
    have paid:=split_charge B (2*k+1) (2*B) row (fun i=> cols.filter (low i)) rows.length (B*cols.length)
      (Nat.le_of_eq rsum) (col_budget B cols low)
    have short:(2*k+1)*rows.length+(2*B)*(B*cols.length)≤ A:=by
      dsimp [A,charge]
      rw [←Nat.mul_assoc (2*B) B]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    have rs:rows.length≤ A:=by
      have bound:=Nat.mul_le_mul_right rows.length (by omega:1≤2*k+2)
      simp only [Nat.one_mul] at bound
      dsimp [A,charge]; omega
    have rest:=split_charge B (2*k+2) (2*B*B) row col rows.length cols.length (Nat.le_of_eq rsum) csum
    have all:=Nat.le_trans whole (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (d+1) (Nat.le_trans paid short)) rs)
      (Nat.mul_le_mul_left ((d+1)^2) rest))
    change F.count rows cols≤(d+1)*A+A+(d+1)^2*A at all
    change F.count rows cols≤(d+2)^2*A
    have growth:(d+1)+1+(d+1)^2≤(d+2)^2:=by
      have e:(d+2)^2=(d+1)^2+(d+1)+(d+1)+1:=by
        change ((d+1)+1)^2=(d+1)^2+(d+1)+(d+1)+1
        generalize d+1=x
        change (x+1)^2=x^2+x+x+1
        simp only [Nat.pow_two,Nat.succ_mul,Nat.mul_succ]; omega
      omega
    have more:=Nat.mul_le_mul_right A growth
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at more
    exact Nat.le_trans all more
end Field
private def bounded (m:Matrix) (r c:Nat):Matrix:=fun i j=> decide (i< r ∧ j< c) && m i j
private def toField {k:Nat} (m:Matrix) (r c:Nat) (h:Avoids k m r c):Field k where
  m:=bounded m r c
  r:=r
  c:=c
  valid:=fun _ _ p=> of_decide_eq_true (Bool.and_eq_true_iff.mp p).1
  excludes:=by
    let f:Mark (bounded m r c) r c→ Mark m r c:=fun z=>
      ⟨z.row,z.col,z.rowBound,z.colBound,(Bool.and_eq_true_iff.mp z.hit).2⟩
    exact reflects h f (fun _ _ lt=> lt) (fun _ _ lt=> lt)
private theorem toField_mass {k:Nat} (m:Matrix) (r c:Nat) (h:Avoids k m r c) :
    (toField m r c h).count (List.range r) (List.range c)=mass m r c:=by
  unfold Field.count
  have scope (i:Nat) (hi:i∈List.range r) :
      ((List.range c).filter ((toField m r c h).m i)).length=rowSum m i c:=by
    rw [count_filter]
    unfold total rowSum
    rw [range_sum]
    apply sum_eq_on
    intro b hb
    simp [toField,bounded,bit,List.mem_range.mp hi,hb]
  rw [sum_eq _ _ _ scope]
  exact range_sum _ _
theorem finite_field {rule:Rule} {k:Nat} (F:Field k rule) (shared:F.Shared)
    (B d:Nat) (kpos:0< k) (Bpos:0< B) (size:F.r≤ B^d) :
    F.count (List.range F.r) (List.range F.c) ≤ 4*(d+1)^2*(k*F.r+(B*B)*F.c):=by
  have rect:=F.unrestricted_of_shared shared B Bpos d (List.range F.r) (List.range F.c) List.nodup_range
    List.pairwise_lt_range 0 (by intro u hu; simp only [Nat.zero_add]; exact ⟨by omega,Nat.lt_of_lt_of_le (List.mem_range.mp hu) size⟩)
  simp only [Field.charge,List.length_range] at rect
  have rr:=Nat.mul_le_mul_right F.r (by omega:2*k+2≤4*k)
  have cc:=Nat.mul_le_mul_right F.c (Nat.mul_le_mul_right (B*B) (by decide:2≤4))
  have sides:(2*k+2)*F.r+2*B*B*F.c≤4*(k*F.r+(B*B)*F.c):=by
    rw [Nat.mul_add]
    simpa only [Nat.mul_assoc] using Nat.add_le_add rr cc
  have fee:=Nat.le_trans rect (Nat.mul_le_mul_left ((d+1)^2) sides)
  exact Nat.le_trans fee (Nat.le_of_eq (by ac_rfl))
theorem finite_rect (k B d r c:Nat) (kpos:0< k) (Bpos:0< B) (size:r≤ B^d)
    (m:Matrix) (h:Avoids k m r c) :
    mass m r c≤4*(d+1)^2*(k*r+(B*B)*c):=by
  let F:=toField m r c h
  rw [←toField_mass m r c h]
  exact finite_field F F.shared_cost B d kpos Bpos size
def arity (k:Nat):=2^(max 1 (k.log2/8))
theorem arity_lower (k:Nat):2≤ arity k:=by
  change 2^1≤2^(max 1 (k.log2/8))
  exact Nat.pow_le_pow_right (by decide:0<2) (Nat.le_max_left _ _)
private theorem order_bound (k:Nat):k≤(arity k)^16:=by
  have q:=Nat.lt_log2_self (n:=k)
  have lead:k.log2+1 ≤ max 1 (k.log2/8) *16:=by
    have a:=Nat.le_max_left 1 (k.log2/8)
    have b:=Nat.le_max_right 1 (k.log2/8)
    omega
  have power:=Nat.pow_le_pow_right (by decide:0<2) lead
  rw [Nat.pow_mul] at power
  exact Nat.le_trans (Nat.le_of_lt q) power
theorem square_arity (k:Nat) (kp:0< k) :
    (arity k*arity k)*(arity k*arity k)≤16*k:=by
  unfold arity
  by_cases small:k.log2/8≤1
  · rw [Nat.max_eq_left small]
    change 16≤16*k
    simpa using Nat.mul_le_mul_left 16 kp
  · rw [Nat.max_eq_right (by omega:1≤ k.log2/8)]
    have enough:=(Nat.le_log2 (by omega:k≠0)).1 (by omega:k.log2/8*4≤ k.log2)
    rw [Nat.pow_mul] at enough
    have four (z:Nat):(z*z)*(z*z)=z^4:=by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
    rw [four]
    exact Nat.le_trans enough (by omega)
def H:Nat:=16384
theorem sized (k:Nat) :
    stripSize H k (arity k*arity k)≤(arity k)^50 ∧ sampleSize H (arity k*arity k)≤(arity k)^50:=by
  let B:=arity k
  have coef:2*((2*H+1)*(2*H+1))≤ B^32:=by
    exact Nat.le_trans (by decide:2*((2*H+1)*(2*H+1))≤2^32) (Nat.pow_le_pow_left (arity_lower k) 32)
  have bb:B*B=B^2:=(Nat.pow_two _).symm
  have mass:(B*B)*k≤ B^18:=by
    have ext:=Nat.mul_le_mul_left (B*B) (order_bound k)
    rw [bb] at ext
    change B^2*k≤ B^2*B^16 at ext
    rw [←Nat.pow_add] at ext
    simpa [bb] using ext
  have mass2:(B*B)*(B*B)≤ B^18:=by
    rw [bb,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by have:=arity_lower k; dsimp [B]; omega) (by decide)
  have expand (a b:Nat):2*(tall H a*tall H b)=(2*((2*H+1)*(2*H+1)))*(a*b):=by
    unfold tall; ac_rfl
  change 2*(tall H (B*B)*tall H k)≤ B^50 ∧ 2*(tall H (B*B)*tall H (B*B))≤ B^50
  rw [expand,expand]
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul coef mass) (Nat.le_of_eq (Nat.pow_add B 32 18).symm)
  · exact Nat.le_trans (Nat.mul_le_mul coef mass2) (Nat.le_of_eq (Nat.pow_add B 32 18).symm)
theorem strip_bounds (k:Nat) (kp:0< k) :
    let g:=arity k*arity k
    (∀n≤ sampleSize H k,∀m,Avoids k m (stripSize H k g) n →
      mass m (stripSize H k g) n≤ H*(k*stripSize H k g+g*n)) ∧
    (∀n≤ sampleSize H g,∀m,Avoids k m n (stripSize H k g) →
      mass m n (stripSize H k g)≤ H*(k*n+g*stripSize H k g)):=by
  dsimp only
  have row (r c:Nat) (cap:r≤(arity k)^50) (m:Matrix) (ok:Avoids k m r c) :
      mass m r c≤ H*(k*r+(arity k*arity k)*c):=
    Nat.le_trans (finite_rect k (arity k) 50 r c kp (Nat.lt_of_lt_of_le (by decide) (arity_lower k)) cap m ok)
      (Nat.mul_le_mul_right _ (by decide:4*(50+1)^2≤ H))
  exact ⟨fun n _ m ok=> row _ n (sized k).1 m ok,
    fun n cap m ok=> row n _ (Nat.le_trans cap (sized k).2) m ok⟩
theorem square (k:Nat) (pos:0< k) (n:Nat) (m:Matrix) (ok:Avoids k m n n) :
    mass m n n≤(4*H*(1+(2*H+1)*16))*(k*n):=by
  let g:=arity k*arity k
  let F:=family k
  have rows (c:Nat) (hc:c≤ sampleSize H k):=
    (strip_bounds k pos).1 c hc _ (largest_avoids k (stripSize H k g) c)
  have cols (r:Nat) (hr:r≤ sampleSize H g):=
    (strip_bounds k pos).2 r hr _ (largest_avoids k r (stripSize H k g))
  have a:=arity_lower k
  have bg:0< g:=Nat.mul_pos (by omega) (by omega)
  have estimate:=extremal_bootstrap F H k g pos bg rows cols n n
  have paid:=Nat.le_trans (extremal_upper k n n m ok) estimate
  have price:=Nat.mul_le_mul_right n (Nat.mul_le_mul_left (2*H+1) (square_arity k pos))
  have goal:=Nat.le_trans paid (Nat.mul_le_mul_left (4*H) (Nat.add_le_add_left price (k*n)))
  have expand:(1+(2*H+1)*16)*(k*n)=k*n+((2*H+1)*(16*k))*n:=by
    rw [Nat.add_mul 1,Nat.one_mul]; ac_rfl
  rw [Nat.mul_assoc (4*H) (1+(2*H+1)*16) (k*n),expand]
  exact goal
end DequeOscFinite
end
/- BEGIN source module Audits.HorizontalPattern -/
section
variable {α β γ:Type _}
namespace DequeHorizontal
open DequeMatrix DequeOscMatrix
structure Frame (k:Nat) (m:Matrix) (r c:Nat) where
  guard:Mark m r c
  center:Mark m r c
  later:Nat
  laterBound:later< r
  early:guard.row< center.row
  middle:center.row< later
  p:Fin k → Mark m r c
  q:Fin k → Mark m r c
  leftRows:∀i,guard.row<(p i).row ∧ (p i).row< center.row
  rightRows:∀i,later<(q i).row
  arms:∀i,(p i).col<(q i).col ∧ (q i).col< center.col
  order:∀i j,i< j → (q i).col<(p j).col
def AvoidMany (k b:Nat) (m:Matrix) (r c:Nat):Prop:=
  ∀G:Frame k m r c,∀js:List Nat,js.Pairwise (·<·) →
    (∀j∈js,G.center.col< j ∧ j< G.guard.col ∧ m G.later j=true) → js.length< b
abbrev AvoidDouble (k:Nat):=AvoidMany k 2
theorem double_iff {k r c:Nat} {m:Matrix} :
    AvoidDouble k m r c ↔ ∀G:Frame k m r c,∀x y,
      G.center.col< x → x< y → y< G.guard.col → m G.later x=true → m G.later y=true → False:=by
  constructor
  · intro ok G x y a b d hx hy
    have e:=ok G [x,y] (by simp [b]) (by
      intro j h; simp at h
      rcases h with rfl|rfl
      · exact ⟨a,by omega,hx⟩
      · exact ⟨by omega,d,hy⟩)
    simp at e
  · intro no G js ord hit
    cases js with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have hx:=hit x List.mem_cons_self
        have hy:=hit y (List.mem_cons_of_mem _ List.mem_cons_self)
        have lt:=(List.pairwise_cons.mp ord).1 y List.mem_cons_self
        exact False.elim (no G x y hx.1 lt hy.2.1 hx.2.2 hy.2.2)
def Frame.map {k r c r' c':Nat} {m m':Matrix} (G:Frame k m r c)
    (f:Mark m r c → Mark m' r' c') (h:Nat) (hb:h< r')
    (rows:∀a b,a.row< b.row → (f a).row<(f b).row)
    (cols:∀a b,a.col< b.col → (f a).col<(f b).col)
    (below:∀a,a.row< G.later → (f a).row< h)
    (above:∀a,G.later< a.row → h<(f a).row):Frame k m' r' c' where
  guard:=f G.guard
  center:=f G.center
  later:=h
  laterBound:=hb
  early:=rows _ _ G.early
  middle:=below _ G.middle
  p i:=f (G.p i)
  q i:=f (G.q i)
  leftRows i:=⟨rows _ _ (G.leftRows i).1,rows _ _ (G.leftRows i).2⟩
  rightRows i:=above _ (G.rightRows i)
  arms i:=⟨cols _ _ (G.arms i).1,cols _ _ (G.arms i).2⟩
  order i j lt:=cols _ _ (G.order i j lt)
def fromPattern {k r c:Nat} {m:Matrix}
    (G:Pattern (fun z:Mark m r c=> z.row) (fun z=> z.col))
    (size:G.pairs.length=k):Frame k m r c where
  guard:=G.guard
  center:=G.center
  later:=G.afterCenter.row
  laterBound:=G.afterCenter.rowBound
  early:=G.first
  middle:=G.centerRows
  p i:=(G.pairs[i.val]'(by omega)).1
  q i:=(G.pairs[i.val]'(by omega)).2
  leftRows i:=by
    have h:=G.sideRows _ (List.getElem_mem (l:=G.pairs) (n:=i.val) (by omega))
    exact ⟨h.1,h.2.1⟩
  rightRows i:=(G.sideRows _ (List.getElem_mem (l:=G.pairs) (n:=i.val) (by omega))).2.2
  arms i:=G.sideColumns _ (List.getElem_mem (l:=G.pairs) (n:=i.val) (by omega))
  order i j lt:=G.separated.rel_getElem_of_lt (show i.val< G.pairs.length by omega) (show j.val< G.pairs.length by omega) lt
end DequeHorizontal
end
/- BEGIN source module Audits.HorizontalChunks -/
section
variable {α β γ:Type _}
namespace DequeHorizontal
open DequeMatrix DequeOscMatrix
abbrev Pixel:=Fin 5 × Nat
def Thin (xs:List Pixel):=(xs.map Prod.fst).Nodup
theorem row_clash {xs:List Pixel} (distinct:xs.Nodup) (bad:¬ Thin xs) :
    ∃a∈xs,∃b∈xs,a.1=b.1 ∧ a.2< b.2:=by
  induction xs with
  | nil => simp [Thin] at bad
  | cons x xs ih =>
    obtain ⟨xn,nd⟩:=List.nodup_cons.mp distinct
    by_cases e:Thin xs
    · have seen:x.1∈xs.map Prod.fst:=by
        apply Classical.byContradiction
        intro h
        exact bad (List.nodup_cons.mpr ⟨h,e⟩)
      obtain ⟨y,ym,eq⟩:=List.mem_map.mp seen
      have neq:y.2≠x.2:=by
        intro h
        have:y=x:=Prod.ext eq h
        exact xn (this ▸ ym)
      by_cases lt:y.2< x.2
      · exact ⟨y,List.mem_cons_of_mem _ ym,x,List.mem_cons_self,eq,lt⟩
      · exact ⟨x,List.mem_cons_self,y,List.mem_cons_of_mem _ ym,eq.symm,by omega⟩
    · obtain ⟨a,ha,b,hb,eq,lt⟩:=ih nd e
      exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,eq,lt⟩
structure Piece (m:Matrix) (i n:Nat) where
  lo:Nat
  hi:Nat
  ordered:lo≤ hi
  bound:hi< n
  cells:List Pixel
  inside:∀a∈cells,5*lo≤ a.2 ∧ a.2<5*hi+5
  actual:∀a∈cells,m (5*i+a.1.val) a.2=true
  distinct:cells.Nodup
  endpoint:∃a∈cells,5*hi≤ a.2
  shape:Thin cells ∨ (lo=hi ∧ cells.length≤25)
def Before {m:Matrix} {i n} (a b:Piece m i n):=a.hi < b.lo
def MiddlePair (m:Matrix) (i l h:Nat):=
  ∃r:Fin 5,∃x y,5*l≤ x ∧ x< y ∧ y<5*h+5 ∧ m (5*i+r.val) x=true ∧ m (5*i+r.val) y=true
theorem MiddlePair.mono {m:Matrix} {i l h l' h':Nat}
    (e:MiddlePair m i l h) (le:l'≤ l) (ge:h≤ h'):MiddlePair m i l' h':=by
  obtain ⟨r,x,y,lb,lt,hb,a,b⟩:=e
  exact ⟨r,x,y,by omega,lt,by omega,a,b⟩
namespace Piece
variable {m:Matrix} {i n:Nat}
theorem disjoint (a b:Piece m i n) (h:Before a b) :
    (a.cells++b.cells).Nodup:=by
  apply List.pairwise_append.mpr
  refine ⟨a.distinct,b.distinct,?_⟩
  intro x xm y ym eq
  subst y
  have p:=(a.inside x xm).2
  have q:=(b.inside x ym).1
  change a.hi< b.lo at h
  omega
def merge (a b:Piece m i n) (h:Before a b) (thin:Thin (a.cells++b.cells)):Piece m i n where
  lo:=a.lo
  hi:=b.hi
  ordered:=Nat.le_trans a.ordered (Nat.le_trans (Nat.le_of_lt h) b.ordered)
  bound:=b.bound
  cells:=a.cells++b.cells
  inside:=by
    intro x xm
    have h₁:=a.ordered;have h₂:=b.ordered;change a.hi< b.lo at h
    rcases List.mem_append.mp xm with l|r
    · have:=a.inside x l;omega
    · have:=b.inside x r;omega
  actual:=by
    intro x xm;rcases List.mem_append.mp xm with l|r
    · exact a.actual x l
    · exact b.actual x r
  distinct:=a.disjoint b h
  endpoint:=by
    obtain ⟨x,mem,lo⟩:=b.endpoint
    exact ⟨x,List.mem_append_right _ mem,lo⟩
  shape:=Or.inl thin
theorem clash (a b:Piece m i n) (h:Before a b) (tile:a.lo=a.hi)
    (bad:¬Thin (a.cells++b.cells)):MiddlePair m i a.hi b.hi:=by
  obtain ⟨x,hx,y,hy,eq,ord⟩:=row_clash (a.disjoint b h) bad
  have real (z:Pixel) (hz:z∈a.cells++b.cells) :
      5*a.hi≤ z.2 ∧ z.2<5*b.hi+5 ∧ m (5*i+z.1.val) z.2=true:=by
    have bnd:=b.ordered;change a.hi< b.lo at h
    rcases List.mem_append.mp hz with l|r
    · have:=a.inside z l;exact ⟨by omega,by omega,a.actual z l⟩
    · have:=b.inside z r;exact ⟨by omega,by omega,b.actual z r⟩
  have px:=real x hx;have py:=real y hy
  exact ⟨x.1,x.2,y.2,px.1,ord,py.2.1,px.2.2,eq ▸ py.2.2⟩
end Piece
structure Packed (m:Matrix) (i n:Nat) where
  parts:List (Piece m i n)
  ordered:parts.Pairwise Before
  pairs:parts.Pairwise (fun a b=> MiddlePair m i a.hi b.hi)
namespace Packed
variable {m:Matrix} {i n:Nat}
def empty (m:Matrix) (i n:Nat):Packed m i n:=⟨[],.nil,.nil⟩
noncomputable def rawAdd (t:Piece m i n) (ps:List (Piece m i n)):List (Piece m i n):=by
  classical
  exact match ps with
  | [] => [t]
  | a::rest => if h:Before t a ∧ Thin (t.cells++a.cells) then t.merge a h.1 h.2::rest else t::a::rest
noncomputable def add (t:Piece m i n) (tile:t.lo=t.hi) (G:Packed m i n)
    (earlier:∀b∈G.parts,Before t b):Packed m i n:=by
  classical
  refine ⟨rawAdd t G.parts,?_,?_⟩
  · obtain ⟨ps,ord,pairs⟩:=G
    cases ps with
    | nil => simp [rawAdd]
    | cons a ps =>
      have ta:=earlier a List.mem_cons_self
      obtain ⟨head,tail⟩:=List.pairwise_cons.mp ord
      by_cases thin:Thin (t.cells++a.cells)
      · simp only [rawAdd,dif_pos (And.intro ta thin)]
        exact List.pairwise_cons.mpr ⟨head,tail⟩
      · simp only [rawAdd,dif_neg (show ¬(Before t a ∧ Thin (t.cells++a.cells)) from fun h=> thin h.2)]
        exact List.pairwise_cons.mpr ⟨earlier,ord⟩
  · obtain ⟨ps,ord,pairs⟩:=G
    cases ps with
    | nil => simp [rawAdd]
    | cons a ps =>
      have ta:=earlier a List.mem_cons_self
      obtain ⟨head,tail⟩:=List.pairwise_cons.mp ord
      obtain ⟨witnesses,more⟩:=List.pairwise_cons.mp pairs
      by_cases thin:Thin (t.cells++a.cells)
      · simp only [rawAdd,dif_pos (And.intro ta thin)]
        exact List.pairwise_cons.mpr ⟨witnesses,more⟩
      · have corridor:=t.clash a ta tile thin
        simp only [rawAdd,ta,thin,and_false,dif_neg,not_false_eq_true]
        refine List.pairwise_cons.mpr ⟨?_,pairs⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|mem
        · exact corridor
        · exact corridor.mono (Nat.le_refl _) (Nat.le_trans (Nat.le_of_lt (head b mem)) b.ordered)
theorem add_mass (t:Piece m i n) (tile:t.lo=t.hi) (G:Packed m i n)
    (earlier:∀b∈G.parts,Before t b) :
    (((G.add t tile earlier).parts).map (fun a=> a.cells.length)).sum =
      t.cells.length+(G.parts.map (fun a=> a.cells.length)).sum:=by
  classical
  obtain ⟨ps,ord,psh⟩:=G
  cases ps with
  | nil => simp [add,rawAdd]
  | cons a ps =>
    have ta:=earlier a List.mem_cons_self
    by_cases e:Thin (t.cells++a.cells) <;> simp [add,rawAdd,ta,e,Piece.merge,Nat.add_assoc]
theorem add_from (t:Piece m i n) (tile:t.lo=t.hi) (G:Packed m i n)
    (earlier:∀b∈G.parts,Before t b):∀b∈(G.add t tile earlier).parts,t.lo≤ b.lo:=by
  classical
  obtain ⟨ps,ord,psh⟩:=G
  cases ps with
  | nil => simp [add,rawAdd]
  | cons a ps =>
    intro b hb
    have all (u:Piece m i n) (mem:u∈a::ps):t.lo≤ u.lo:=Nat.le_trans t.ordered (Nat.le_of_lt (earlier _ mem))
    by_cases e:Thin (t.cells++a.cells)
    · have ta:=earlier a List.mem_cons_self
      simp only [add,rawAdd,dif_pos (And.intro ta e),List.mem_cons] at hb
      rcases hb with rfl|mem
      · exact Nat.le_refl _
      · exact all _ (List.mem_cons_of_mem _ mem)
    · simp only [add,rawAdd,dif_neg (show ¬(Before t a ∧ Thin (t.cells++a.cells)) from fun h=> e h.2),List.mem_cons] at hb
      rcases hb with rfl|rfl|mem
      · exact Nat.le_refl _
      · exact all _ List.mem_cons_self
      · exact all _ (List.mem_cons_of_mem _ mem)
end Packed
end DequeHorizontal
end
/- BEGIN source module Audits.HorizontalBands -/
section
variable {α β γ:Type _}
namespace DequeHorizontal
open DequeMatrix
def pixelOffsets:List (Fin 5 × Fin 5):=
  (List.finRange 5).flatMap (fun r=>(List.finRange 5).map (fun c=>(r,c)))
def tileCells (m:Matrix) (i j:Nat):List Pixel:=
  ((pixelOffsets.filter (fun rc=> m (5*i+rc.1.val) (5*j+rc.2.val))).map
    (fun rc=>(rc.1,5*j+rc.2.val)))
private theorem tileNodup (m:Matrix) (i j:Nat):(tileCells m i j).Nodup:=by
  have old:pixelOffsets.Nodup:=by decide
  apply List.pairwise_map.mpr
  apply (List.filter_sublist.nodup old).imp
  intro a b ne eq
  have e₁:=congrArg Prod.fst eq
  have e₂:=congrArg Prod.snd eq
  apply ne
  exact Prod.ext e₁ (Fin.ext (Nat.add_left_cancel e₂))
private theorem tileLength (m:Matrix) (i j:Nat):(tileCells m i j).length≤25:=by
  unfold tileCells;rw [List.length_map]
  exact List.length_filter_le _ _
private theorem tileMem (m:Matrix) (i j:Nat) (a:Pixel) (mem:a∈tileCells m i j) :
    5*j≤ a.2 ∧ a.2<5*j+5 ∧ m (5*i+a.1.val) a.2=true:=by
  obtain ⟨⟨r,c⟩,old,rfl⟩:=List.mem_map.mp mem
  exact ⟨by simp,by simp,(List.mem_filter.mp old).2⟩
private def tile (m:Matrix) (i n:Nat) (j:Fin n) (nonempty:tileCells m i j≠[]):Piece m i n where
  lo:=j
  hi:=j
  ordered:=Nat.le_refl _
  bound:=j.isLt
  cells:=tileCells m i j
  inside a mem:=⟨(tileMem _ _ _ a mem).1,(tileMem _ _ _ a mem).2.1⟩
  actual a mem:=(tileMem _ _ _ a mem).2.2
  distinct:=tileNodup ..
  endpoint:=by
    obtain ⟨a,mem⟩:=List.exists_mem_of_ne_nil _ nonempty
    exact ⟨a,mem,(tileMem _ _ _ a mem).1⟩
  shape:=Or.inr ⟨rfl,tileLength ..⟩
private theorem buildBand (m:Matrix) (i n:Nat) (js:List (Fin n))
    (ord:js.Pairwise (·<·)) :
    ∃G:Packed m i n,
      (G.parts.map (fun a=> a.cells.length)).sum=(js.map (fun j:Fin n=>(tileCells m i j.val).length)).sum ∧
      ∀a∈G.parts,∃j∈js,j.val≤ a.lo:=by
  classical
  induction js with
  | nil => exact ⟨Packed.empty ..,rfl,by simp [Packed.empty]⟩
  | cons j js ih =>
    obtain ⟨oh,ot⟩:=List.pairwise_cons.mp ord
    obtain ⟨G,cost,cover⟩:=ih ot
    by_cases e:tileCells m i j=[]
    · refine ⟨G,by simpa [e] using cost,?_⟩
      intro a ha
      obtain ⟨j',mem,l⟩:=cover a ha
      exact ⟨j',List.mem_cons_of_mem _ mem,l⟩
    · let t:=tile m i n j e
      have before:∀a∈G.parts,Before t a:=by
        intro a ha;obtain ⟨j',mem,l⟩:=cover a ha
        exact Nat.lt_of_lt_of_le (oh j' mem) l
      refine ⟨G.add t rfl before,?_,?_⟩
      · rw [Packed.add_mass t (show t.lo=t.hi by rfl) G before,cost];rfl
      · intro a ha
        exact ⟨j,List.mem_cons_self,Packed.add_from t rfl G before a ha⟩
noncomputable def band (m:Matrix) (i n:Nat):Packed m i n:=
  Classical.choose (buildBand m i n (List.finRange n) (List.pairwise_lt_finRange n))
theorem band_mass (m:Matrix) (i n:Nat) :
    ((band m i n).parts.map (fun p=> p.cells.length)).sum=
    ((List.finRange n).map (fun j:Fin n=>(tileCells m i j.val).length)).sum:=
  (Classical.choose_spec (buildBand m i n (List.finRange n) (List.pairwise_lt_finRange n))).1
private theorem filteredLength {α:Type} (xs:List α) (p:α→ Bool) :
    (xs.filter p).length=(xs.map (fun x=> if p x then 1 else 0)).sum:=by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e:p x <;> simp [e,ih] <;> omega
private theorem finSum (n:Nat) (f:Nat→ Nat) :
    ((List.finRange n).map (fun j=> f j.val)).sum = sum n f:=by
  rw [←range_sum]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp
private theorem flatSum {α:Type} (xs:List α) (f:α→ List Nat) :
    (xs.flatMap f).sum=(xs.map (fun x=>(f x).sum)).sum:=by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]
private theorem tileMass (m:Matrix) (i j:Nat) :
    (tileCells m i j).length =
    sum 5 (fun a=> sum 5 (fun b=> if m (5*i+a) (5*j+b) then 1 else 0)):=by
  unfold tileCells
  rw [List.length_map,filteredLength]
  unfold pixelOffsets
  rw [List.map_flatMap,flatSum]
  simp only [List.map_map,Function.comp_def]
  rw [←finSum]
  congr 1
  apply List.map_congr_left
  intro a _
  exact finSum 5 (fun b=> if m (5*i+a.val) (5*j+b) then 1 else 0)
theorem partition_mass (m:Matrix) (n:Nat) :
    mass m (5*n) (5*n)=sum n (fun i=>((band m i n).parts.map (fun a=> a.cells.length)).sum):=by
  unfold mass
  rw [block_sum 5 n]
  apply sum_eq_on
  intro i _
  rw [band_mass,finSum n (fun j=>(tileCells m i j).length)]
  calc sum 5 (fun a=> rowSum m (5*i+a) (5*n))
      = sum 5 (fun a=> sum n (fun j=> sum 5 (fun b=> if m (5*i+a) (5*j+b) then 1 else 0))):=by
        apply sum_eq_on;intro a _;unfold rowSum
        exact block_sum 5 n _
    _ = sum n (fun j=> sum 5 (fun a=> sum 5 (fun b=> if m (5*i+a) (5*j+b) then 1 else 0))):=
      transpose_sum ..
    _ = _:=sum_eq_on (fun j _=>(tileMass m i j).symm)
end DequeHorizontal
end
/- BEGIN source module Audits.HorizontalLift -/
section
variable {α β γ:Type _}
namespace DequeHorizontal
open DequeMatrix DequeOscMatrix
abbrev TileSingles (A C:Matrix) (n:Nat):=
  ∀i< n,∀j< n,C i j=true→∃u<5,∃a<5,A (5*i+u) (5*j+a)=true
private theorem lift_tile {A C:Matrix} {n:Nat} (hs:TileSingles A C n)
    (m:Mark C n n) :
    ∃p:Mark A (5*n) (5*n),5*m.row≤ p.row ∧ p.row<5*m.row+5 ∧
      5*m.col≤ p.col ∧ p.col<5*m.col+5:=by
  obtain ⟨u,hu,a,ha,hit⟩:=hs _ m.rowBound _ m.colBound m.hit
  have r:=m.rowBound
  have c:=m.colBound
  exact ⟨⟨5*m.row+u,5*m.col+a,by omega,by omega,hit⟩,by simp <;> omega,by simp <;> omega,
    by simp <;> omega,by simp <;> omega⟩
private theorem lift_frame {A C:Matrix} {k n:Nat} (hs:TileSingles A C n)
    (G:Frame k C n n) {u:Nat} (hu:u<5) :
    ∃F:Frame k A (5*n) (5*n),
      F.later=5*G.later+u ∧ F.center.col<5*G.center.col+5 ∧ 5*G.guard.col≤ F.guard.col:=by
  classical
  let take (z:Mark C n n):=Classical.choose (lift_tile hs z)
  have atPos (z:Mark C n n):5*z.row≤(take z).row ∧ (take z).row<5*z.row+5 ∧
      5*z.col≤(take z).col ∧ (take z).col<5*z.col+5:=Classical.choose_spec (lift_tile hs z)
  have r:=G.laterBound
  let F:=G.map take (5*G.later+u) (by omega)
    (by intro a b h; have:=atPos a; have:=atPos b; omega)
    (by intro a b h; have:=atPos a; have:=atPos b; omega)
    (by intro a h; have:=atPos a; omega)
    (by intro a h; have:=atPos a; omega)
  exact ⟨F,rfl,(atPos G.center).2.2.2,(atPos G.guard).2.2.1⟩
theorem dense_avoids {A D:Matrix} {n k:Nat} (ok:AvoidDouble k A (5*n) (5*n))
    (dense:∀i< n,∀j< n,D i j=true→∃u<5,∃a<5,∃b<5,a< b ∧
      A (5*i+u) (5*j+a)=true ∧ A (5*i+u) (5*j+b)=true) :
    DequeOscMatrix.Avoids k D n n:=by
  have single:TileSingles A D n:=by
    intro i hi j hj d
    obtain ⟨u,hu,a,ha,_,_,_,x,_⟩:=dense _ hi _ hj d
    exact ⟨u,hu,a,ha,x⟩
  intro G len
  let g:=G.afterCenter
  obtain ⟨u,hu,a,ha,b,hb,ab,one,two⟩:=dense _ g.rowBound _ g.colBound g.hit
  let C:=fromPattern G len
  obtain ⟨F,row,center,guard⟩:=lift_frame single C hu
  have lower:C.center.col< g.col:=G.capColumns.1
  have upper:g.col< C.guard.col:=G.capColumns.2
  change F.later=5*g.row+u at row
  apply double_iff.mp ok F (5*g.col+a) (5*g.col+b) (by omega) (by omega) (by omega)
  · rwa [row]
  · rwa [row]
theorem starts_avoid {A Q:Matrix} {n k:Nat} (ok:AvoidDouble k A (5*n) (5*n))
    (single:TileSingles A Q n)
    (pair:∀i< n,∀j< n,∀l< n,j< l→ Q i j=true→ Q i l=true→
      ∃u<5,∃x y,5*j≤ x ∧ x< y ∧ y<5*l+5 ∧ A (5*i+u) x=true ∧ A (5*i+u) y=true) :
    AvoidDouble k Q n n:=by
  rw [double_iff]
  intro G j l low jl high hj hl
  obtain ⟨u,hu,x,y,lx,xy,yu,one,two⟩:=pair _ G.laterBound j (by have:=G.guard.colBound; omega)
    l (by have:=G.guard.colBound; omega) jl hj hl
  obtain ⟨F,row,center,guard⟩:=lift_frame single G hu
  apply double_iff.mp ok F x y (by omega) xy (by omega)
  · rwa [row]
  · rwa [row]
end DequeHorizontal
end
/- BEGIN source module Audits.HorizontalTall -/
section
variable {α β γ:Type _}
namespace DequeHorizontal
open DequeMatrix DequeOscMatrix
theorem tall_cap {k n:Nat} {A:Matrix} (ok:AvoidDouble k A (5*n) (5*n))
    (i:Nat) (hi:i< n) (W:List (Fin 5 → Nat))
    (ordered:W.Pairwise (fun a b=>∀h h',a h < b h'))
    (hit:∀w∈W,∀h,w h<5*n ∧ A (5*i+h.val) (w h)=true) :
    W.length≤2*k+3:=by
  by_cases short:W.length≤2*k+3
  · exact short
  · let atRow (j:Nat) (bound:j<2*k+4) (h:Fin 5):Mark A (5*n) (5*n):=
      let pos:j< W.length:=by omega
      let old:=hit W[j] (List.getElem_mem pos) h
      ⟨5*i+h.val,W[j] h,by have:=h.isLt; omega,old.1,old.2⟩
    have advance (u v:Nat) (hu:u<2*k+4) (hv:v<2*k+4) (lt:u< v)
        (a b:Fin 5):(atRow u hu a).col < (atRow v hv b).col:=by
      exact (List.pairwise_iff_getElem.mp ordered) u v (by omega) (by omega) lt a b
    let frame:Frame k A (5*n) (5*n):={
      guard:=atRow (2*k+3) (by omega) 0
      center:=atRow (2*k) (by omega) 2
      later:=5*i+3
      laterBound:=by omega
      early:=by simp [atRow]
      middle:=by simp [atRow]
      p:=fun h=> atRow (2*h.val) (by have:=h.isLt; omega) 1
      q:=fun h=> atRow (2*h.val+1) (by have:=h.isLt; omega) 4
      leftRows:=by intro h; simp [atRow]
      rightRows:=by intro h; change 5*i+3<5*i+4; omega
      arms:=by
        intro h
        have hi:=h.isLt
        constructor <;> apply advance <;> omega
      order:=by
        intro h j lt
        have hh:h.val< j.val:=lt
        have lh:=h.isLt
        have lj:=j.isLt
        apply advance <;> omega
    }
    let g:=atRow (2*k+1) (by omega) 3
    let h:=atRow (2*k+2) (by omega) 3
    exfalso
    exact double_iff.mp ok frame g.col h.col
      (advance (2*k) (2*k+1) (by omega) (by omega) (by omega) 2 3)
      (advance (2*k+1) (2*k+2) (by omega) (by omega) (by omega) 3 3)
      (advance (2*k+2) (2*k+3) (by omega) (by omega) (by omega) 3 0) g.hit h.hit
end DequeHorizontal
end
/- BEGIN source module Audits.HorizontalCost -/
section
variable {α β γ:Type _}
namespace DequeHorizontal
open DequeMatrix DequeOscMatrix
def Tall (xs:List Pixel):Prop:=∀r:Fin 5,r∈xs.map Prod.fst
noncomputable def denseFlag {m:Matrix} {i n:Nat} (a:Piece m i n):Bool:=@decide (¬Thin a.cells) (Classical.propDecidable _)
noncomputable def tallFlag {m:Matrix} {i n:Nat} (a:Piece m i n):Bool:=@decide (Tall a.cells) (Classical.propDecidable _)
noncomputable def endMatrix (m:Matrix) (n:Nat):Matrix:=
  fun i j=> decide (j∈(band m i n).parts.map Piece.hi)
noncomputable def denseMatrix (m:Matrix) (n:Nat):Matrix:=by
  classical
  exact fun i j=> decide (∃a∈(band m i n).parts,a.hi=j ∧ ¬Thin a.cells)
theorem end_avoids {m:Matrix} {k n:Nat} (ok:AvoidDouble k m (5*n) (5*n)) :
    AvoidDouble k (endMatrix m n) n n:=by
  apply starts_avoid ok
  · intro i hi j hj e
    obtain ⟨a,mem,eq⟩:=List.mem_map.mp (of_decide_eq_true e)
    obtain ⟨z,zm,lower⟩:=a.endpoint
    obtain ⟨_,upper⟩:=a.inside z zm
    refine ⟨z.1,z.1.isLt,z.2-5*j,by omega,?_⟩
    have adjust:5*j+(z.2-5*j)=z.2:=by omega
    rw [adjust];exact a.actual z zm
  · intro i hi j hj l hl lt x y
    obtain ⟨a,am,ae⟩:=List.mem_map.mp (of_decide_eq_true x)
    obtain ⟨b,bm,be⟩:=List.mem_map.mp (of_decide_eq_true y)
    let g:=band m i n
    have index (u) (um:u∈g.parts):∃h,∃hh:h< g.parts.length,g.parts[h]=u:=by
      exact List.mem_iff_getElem.mp um
    obtain ⟨ai,ab,ar⟩:=index a am
    obtain ⟨bi,bb,br⟩:=index b bm
    have order:ai< bi:=by
      by_cases same:ai=bi
      · subst bi
        have e:a=b:=ar.symm.trans br
        have samecol:j=l:=ae.symm.trans ((congrArg Piece.hi e).trans be)
        omega
      · apply Nat.lt_of_not_ge
        intro rev
        have h:=g.ordered.rel_getElem_of_lt bb ab (show bi< ai by omega)
        rw [br,ar] at h
        change b.hi< a.lo at h
        have av:=a.ordered;omega
    have pair:=g.pairs.rel_getElem_of_lt ab bb order
    rw [ar,br,ae,be] at pair
    obtain ⟨u,v,w,r⟩:=pair
    exact ⟨u,u.isLt,v,w,r⟩
theorem dense_base {m:Matrix} {k n:Nat} (ok:AvoidDouble k m (5*n) (5*n)) :
    Avoids k (denseMatrix m n) n n:=by
  classical
  apply dense_avoids ok
  intro i hi j hj e
  obtain ⟨a,mem,eq,bad⟩:=of_decide_eq_true e
  obtain ⟨narrow,_⟩:=a.shape.resolve_left bad
  obtain ⟨u,um,v,vm,rows,ord⟩:=row_clash a.distinct bad
  have h:=a.inside u um;have d:=a.inside v vm
  have ea:5*j+(u.2-5*j)=u.2:=by omega
  have eb:5*j+(v.2-5*j)=v.2:=by omega
  refine ⟨u.1,u.1.isLt,u.2-5*j,by omega,v.2-5*j,by omega,by omega,?_,?_⟩
  · rw [ea];exact a.actual u um
  · rw [eb,rows];exact a.actual v vm
private theorem thin_length {xs:List Pixel} (thin:Thin xs):xs.length ≤ 5:=by
  have sub:xs.map Prod.fst ⊆ List.finRange 5:=fun _ _=> List.mem_finRange _
  simpa using thin.length_le_of_subset sub
private theorem short_length {xs:List Pixel} (thin:Thin xs) (short:¬Tall xs):xs.length ≤ 4:=by
  classical
  obtain ⟨r,rh⟩:=Classical.not_forall.mp short
  have sub:xs.map Prod.fst ⊆ (List.finRange 5).filter (fun v=> v != r):=by
    intro q h
    have e:q≠r:=by intro eq;subst q;exact rh h
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by simp [e]⟩
  have cap:∀r:Fin 5,((List.finRange 5).filter (fun v=> v != r)).length=4:=by decide
  simpa [cap] using thin.length_le_of_subset sub
private theorem tall_count {m:Matrix} {k n:Nat} (ok:AvoidDouble k m (5*n) (5*n))
    (i:Nat) (hi:i< n) :
    ((band m i n).parts.filter (tallFlag)).length≤2*k+3:=by
  classical
  let G:=band m i n
  let tall:=G.parts.filter (tallFlag)
  have witness (a:Piece m i n) (ha:Tall a.cells) (r:Fin 5) :
      ∃j,(r,j)∈a.cells:=by
    obtain ⟨⟨x,j⟩,mem,eq⟩:=List.mem_map.mp (ha r)
    exact ⟨j,eq ▸ mem⟩
  let name (a:Piece m i n) (r:Fin 5):=if h:Tall a.cells then Classical.choose (witness a h r) else 0
  have inName (a:Piece m i n) (ha:Tall a.cells) (r:Fin 5):(r,name a r)∈a.cells:=by
    simp only [name,dif_pos ha]
    exact Classical.choose_spec (witness a ha r)
  have yes (p) (mem:p∈tall):Tall p.cells:=of_decide_eq_true (List.mem_filter.mp mem).2
  have all:tall.Pairwise Before:=G.ordered.sublist List.filter_sublist
  have wo:(tall.map name).Pairwise (fun a b =>∀h h',a h< b h'):=by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro j l hj hl lt r s
    have ht:=all.rel_getElem_of_lt hj hl lt
    have pa:=(tall[j]).inside _ (inName _ (yes _ (List.getElem_mem hj)) r)
    have pb:=(tall[l]).inside _ (inName _ (yes _ (List.getElem_mem hl)) s)
    change (tall[j]).hi<(tall[l]).lo at ht
    change name tall[j] r< name tall[l] s
    simp only at pa pb
    omega
  have val:=tall_cap ok i hi (tall.map name) wo (by
    intro w mem r
    obtain ⟨a,am,rfl⟩:=List.mem_map.mp mem
    have actual:=inName a (yes a am) r
    have h:=(a.inside _ actual).2;have b:=a.bound
    exact ⟨by omega,a.actual _ actual⟩)
  simpa [tall,G] using val
private theorem price_parts {m:Matrix} {i n:Nat} (ps:List (Piece m i n)) :
    (ps.map (fun a=> a.cells.length)).sum≤4*ps.length+
      25*(ps.filter (denseFlag)).length+
      (ps.filter (tallFlag)).length:=by
  classical
  induction ps with
  | nil => simp
  | cons a ps ih =>
    by_cases thin:Thin a.cells
    · by_cases tall:Tall a.cells
      · have b:=thin_length thin;simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,denseFlag,tallFlag,thin,tall,not_true_eq_false,not_false_eq_true,decide_true,decide_false,Bool.false_eq_true,if_false,if_true,Nat.mul_succ] at ih ⊢;omega
      · have b:=short_length thin tall;simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,denseFlag,tallFlag,thin,tall,not_true_eq_false,not_false_eq_true,decide_true,decide_false,Bool.false_eq_true,if_false,if_true,Nat.mul_succ] at ih ⊢;omega
    · have b:=(a.shape.resolve_left thin).2
      by_cases tall:Tall a.cells <;> simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,denseFlag,tallFlag,thin,tall,not_true_eq_false,not_false_eq_true,decide_true,decide_false,Bool.false_eq_true,if_false,if_true,Nat.mul_succ] at ih ⊢ <;> omega
private theorem indicator_length (n:Nat) (p:Nat→ Bool) :
    ((List.range n).filter p).length=sum n (fun j=> if p j then 1 else 0):=by
  induction n with
  | zero => rfl
  | succ n ih => cases h:p n <;> simp [List.range_succ,ih,h,sum]
private theorem bound_ends {m:Matrix} {i n:Nat} (ps:List (Piece m i n)) (ord:ps.Pairwise Before)
    (q:Matrix) (hit:∀a∈ps,q i a.hi=true):ps.length≤ rowSum q i n:=by
  have nd:(ps.map Piece.hi).Nodup:=by
    apply List.pairwise_map.mpr
    apply ord.imp
    intro a b h
    have bd:=b.ordered;change a.hi< b.lo at h
    omega
  have sub:ps.map Piece.hi ⊆ (List.range n).filter (q i):=by
    intro j hj;obtain ⟨a,mem,rfl⟩:=List.mem_map.mp hj
    exact List.mem_filter.mpr ⟨List.mem_range.mpr a.bound,hit a mem⟩
  have pay:=nd.length_le_of_subset sub
  simpa [indicator_length,rowSum] using pay
theorem chunk_recurrence {m:Matrix} {k n:Nat} (ok:AvoidDouble k m (5*n) (5*n)) :
    mass m (5*n) (5*n)≤4*mass (endMatrix m n) n n+25*mass (denseMatrix m n) n n+n*(2*k+3):=by
  classical
  have per (i:Nat) (hi:i< n) :
      (((band m i n).parts).map (fun a=> a.cells.length)).sum≤
      4*rowSum (endMatrix m n) i n+25*rowSum (denseMatrix m n) i n+(2*k+3):=by
    let G:=band m i n
    have all:=bound_ends G.parts G.ordered (endMatrix m n) (by
      intro a am;apply decide_eq_true
      exact List.mem_map.mpr ⟨a,am,rfl⟩)
    let ds:=G.parts.filter (denseFlag)
    have d:=bound_ends ds (G.ordered.sublist List.filter_sublist) (denseMatrix m n) (by
      intro a am;apply decide_eq_true
      have h:=List.mem_filter.mp am
      exact ⟨a,h.1,rfl,@of_decide_eq_true _ (Classical.propDecidable _) h.2⟩)
    have t:=tall_count ok i hi
    have base:=price_parts G.parts
    change ds.length≤_ at d
    change G.parts.length≤_ at all
    change (G.parts.map (fun a=> a.cells.length)).sum≤4*G.parts.length+25*ds.length+_ at base
    change (G.parts.filter tallFlag).length≤2*k+3 at t
    change (G.parts.map (fun a=> a.cells.length)).sum≤_
    omega
  rw [partition_mass]
  have total:=sum_le_on per
  have collect (f g:Nat→ Nat) (x n:Nat) :
      (sum n (fun i=>4*f i+25*g i+x))=4*sum n f+25*sum n g+n*x:=by
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      change sum n (fun i=>4*f i+25*g i+x)+(4*f n+25*g n+x)=4*(sum n f+f n)+25*(sum n g+g n)+(n+1)*x
      rw [ih,Nat.add_mul,Nat.one_mul];omega
  exact (collect _ _ _ _ ▸ total)
end DequeHorizontal
end
/- BEGIN source module Audits.HorizontalThinning -/
section
variable {α β γ:Type _}
namespace DequeHorizontal.Thinning
open DequeMatrix
def kept (d:Nat) (m:Matrix):Matrix:=
  fun i j => m i j && decide ((rowSum m i j+1)%d=0)
theorem base {d:Nat} {m:Matrix} {i j:Nat} (h:kept d m i j=true) :
    m i j=true:=by
  simp [kept] at h; exact h.1
private theorem divisible {d:Nat} {m:Matrix} {i j:Nat} (h:kept d m i j=true) :
    (rowSum m i j+1)%d=0:=by
  simp [kept] at h; exact h.2
private theorem step (m:Matrix) (i j:Nat) :
    rowSum m i (j+1)=rowSum m i j+(if m i j then 1 else 0):=rfl
theorem row_kept (m:Matrix) (d i c:Nat) :
    rowSum (kept d m) i c=rowSum m i c/d:=by
  induction c with
  | zero => simp [rowSum,sum]
  | succ c ih =>
    rw [step,step,ih]
    by_cases h:m i c=true
    · by_cases eq:(rowSum m i c+1)%d=0
      · simp [kept,h,eq,Nat.succ_div_of_mod_eq_zero eq]
      · simp [kept,h,eq,Nat.succ_div_of_mod_ne_zero eq]
    · simp [kept,h]
theorem matrix_mass (m:Matrix) {d:Nat} (hd:0< d) (r c:Nat) :
    mass m r c≤ d*mass (kept d m) r c+d*r:=by
  induction r with
  | zero => simp [mass,sum]
  | succ r ih =>
    have a:=Nat.div_add_mod (rowSum m r c) d
    have b:=Nat.mod_lt (rowSum m r c) hd
    have bound:rowSum m r c ≤ d*rowSum (kept d m) r c+d:=by rw [row_kept]; omega
    change mass m r c+rowSum m r c≤ d*(mass (kept d m) r c+rowSum (kept d m) r c)+d*(r+1)
    rw [Nat.mul_add,Nat.mul_succ]
    omega
private theorem monotone (m:Matrix) (i:Nat) {a b:Nat} (h:a≤ b) :
    rowSum m i a≤ rowSum m i b:=by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [step]; omega
private theorem strict {m:Matrix} {i a b:Nat} (h:a< b) (hit:m i a=true) :
    rowSum m i a< rowSum m i b:=by
  have k:=monotone m i (a:=a+1) (b:=b) (by omega)
  rw [step,hit] at k
  simp only [ite_true] at k
  omega
private theorem realize {m:Matrix} {i c t:Nat} (h:t< rowSum m i c) :
    ∃j< c,m i j=true ∧ rowSum m i j=t:=by
  induction c with
  | zero => simp [rowSum,sum] at h
  | succ c ih =>
    by_cases prev:t< rowSum m i c
    · obtain ⟨j,hj,hit,eq⟩:=ih prev
      exact ⟨j,by omega,hit,eq⟩
    · cases hit:m i c with
      | false => rw [step,hit] at h; simp_all
      | true =>
        rw [step,hit] at h
        exact ⟨c,by omega,hit,by simp at h; omega⟩
private theorem multiple_gap {a b d:Nat} (lt:a< b) (one:a%d=0) (two:b%d=0) :
    a+d≤ b:=by
  have m:=Nat.div_add_mod a d
  have n:=Nat.div_add_mod b d
  rw [one,Nat.add_zero] at m
  rw [two,Nat.add_zero] at n
  have order:a/d< b/d:=by
    by_cases h:a/d< b/d
    · exact h
    · have hh:=Nat.mul_le_mul_left d (show b/d≤ a/d by omega)
      omega
  have key:=Nat.mul_le_mul_left d order
  change d*(a/d+1)≤ d*(b/d) at key
  rw [Nat.mul_succ,m,n] at key
  exact key
theorem between {m:Matrix} {d i a b:Nat} (lt:a< b)
    (lo:kept d m i a=true) (hi:kept d m i b=true) :
    ∃js:List Nat,js.Pairwise (·<·) ∧ js.length=d+1 ∧
      ∀j∈js,a≤ j ∧ j≤ b ∧ m i j=true:=by
  classical
  have k:=strict lt (base lo)
  have mg:=multiple_gap (Nat.add_lt_add_right k 1) (divisible lo) (divisible hi)
  have notempty (q:Fin (d+1)):∃j< b+1,m i j=true ∧ rowSum m i j=rowSum m i a+q.val:=by
    apply realize
    rw [step,base hi]
    have:=q.isLt
    simp
    omega
  let col (q:Fin (d+1)):=Classical.choose (notempty q)
  have prop (q:Fin (d+1)):=Classical.choose_spec (notempty q)
  have inside (q:Fin (d+1)):a≤ col q ∧ col q≤ b ∧ m i (col q)=true:=by
    have h:=prop q
    change col q< b+1 ∧ m i (col q)=true ∧ rowSum m i (col q)=rowSum m i a+q.val at h
    have lower:a≤ col q:=by
      by_cases ahead:a≤ col q
      · exact ahead
      · have ff:=strict (show col q< a by omega) h.2.1
        omega
    exact ⟨lower,by omega,h.2.1⟩
  have inc {q v:Fin (d+1)} (h:q< v):col q< col v:=by
    by_cases before:col q< col v
    · exact before
    · have flip:=monotone m i (show col v≤ col q by omega)
      have p:=(prop q).2.2
      have s:=(prop v).2.2
      change rowSum m i (col q)=_ at p
      change rowSum m i (col v)=_ at s
      change q.val< v.val at h
      omega
  refine ⟨List.ofFn col,?_,by simp,?_⟩
  · rw [List.pairwise_iff_getElem]
    intro l u hl hu h
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact inc h
  · intro j hj
    obtain ⟨q,eq⟩:=List.mem_ofFn.mp hj
    exact eq ▸ inside q
theorem avoids {k b d r c:Nat} {m:Matrix} (hb:b≤ d+1)
    (good:AvoidMany k b m r c):AvoidDouble k (kept d m) r c:=by
  rw [double_iff]
  intro G x y left mid right hx hy
  let fill (p:DequeOscMatrix.Mark (kept d m) r c):DequeOscMatrix.Mark m r c:=
    ⟨p.row,p.col,p.rowBound,p.colBound,base p.hit⟩
  let F:=G.map fill G.later G.laterBound (fun _ _ h => h) (fun _ _ h => h)
    (fun _ h => h) (fun _ h => h)
  obtain ⟨js,ord,n,hits⟩:=between mid hx hy
  have count:=good F js ord (by
    intro j hj
    obtain ⟨lo,hi,hit⟩:=hits j hj
    exact ⟨Nat.lt_of_lt_of_le left lo,Nat.lt_of_le_of_lt hi right,hit⟩)
  omega
theorem many_budget {k b r c C:Nat} {m:Matrix} (hb:0< b)
    (good:AvoidMany k b m r c)
    (doubleBound:∀a:Matrix,AvoidDouble k a r c → mass a r c≤ C) :
    mass m r c≤ b*(C+r):=by
  have ok:=avoids (d:=b) (by omega) good
  have h:=Nat.mul_le_mul_left b (doubleBound (kept b m) ok)
  have fee:=matrix_mass m hb r c
  rw [Nat.mul_add]
  omega
end DequeHorizontal.Thinning
end
/- BEGIN source module Audits.HorizontalSquare -/
section
variable {α β γ:Type _}
namespace DequeHorizontal
open DequeMatrix DequeOscMatrix
def singletonCoefficient:Nat:=4*16384*(1+(2*16384+1)*16)
def chunkCoefficient:Nat:=25*singletonCoefficient+5
private theorem power_bound {k:Nat} (pos:0< k) (j:Nat) :
    ∀m:Matrix,AvoidDouble k m (5^j) (5^j) →
      mass m (5^j) (5^j) ≤ chunkCoefficient*(k*5^j):=by
  induction j with
  | zero =>
    intro m _
    have c:1≤ chunkCoefficient:=by decide
    have price:=Nat.mul_le_mul c pos
    cases h:m 0 0 with
    | false => simp [mass,rowSum,sum,h]
    | true => simpa [mass,rowSum,sum,h] using price
  | succ j ih =>
    intro m ok
    rw [Nat.pow_succ'] at ok ⊢
    let n:=5^j
    have raw:=chunk_recurrence ok
    have projected:=ih (endMatrix m n) (end_avoids ok)
    have simple:mass (denseMatrix m n) n n≤ singletonCoefficient*(k*n):=
      DequeOscFinite.square k pos n (denseMatrix m n) (dense_base ok)
    have cap:2*k+3≤5*k:=by omega
    have tall:=Nat.mul_le_mul_left n cap
    have prod:n*(5*k)=5*(k*n):=by ac_rfl
    rw [prod] at tall
    change mass m (5*n) (5*n)≤ chunkCoefficient*(k*(5*n))
    have eq:chunkCoefficient*(k*(5*n))=
        4*(chunkCoefficient*(k*n))+25*(singletonCoefficient*(k*n))+5*(k*n):=by
      let x:=k*n
      rw [show k*(5*n)=5*x by dsimp [x];ac_rfl]
      change chunkCoefficient*(5*x)=4*(chunkCoefficient*x)+25*(singletonCoefficient*x)+5*x
      calc chunkCoefficient*(5*x)=(4*chunkCoefficient+chunkCoefficient)*x:=by
             rw [←Nat.mul_assoc];congr 1
           _ = 4*(chunkCoefficient*x)+chunkCoefficient*x:=by rw [Nat.add_mul,Nat.mul_assoc]
           _ = _:=by
             conv => lhs; rhs; unfold chunkCoefficient
             rw [Nat.add_mul,Nat.mul_assoc 25,Nat.add_assoc]
    rw [eq]
    change mass (endMatrix m n) n n≤ chunkCoefficient*(k*n) at projected
    change mass m (5*n) (5*n)≤4*mass (endMatrix m n) n n+25*mass (denseMatrix m n) n n+n*(2*k+3) at raw
    omega
private def pad (m:Matrix) (r c:Nat):Matrix:=fun i j=> if i< r ∧ j< c then m i j else false
private theorem pad_hit {m:Matrix} {r c i j:Nat} (h:pad m r c i j=true) :
    i< r ∧ j< c ∧ m i j=true:=by
  by_cases e:i< r ∧ j< c
  · exact ⟨e.1,e.2,by simpa [pad,e] using h⟩
  · simp [pad,e] at h
private theorem pad_double {m:Matrix} {k r c a b:Nat} (ok:AvoidDouble k m r c) :
    AvoidDouble k (pad m r c) a b:=by
  apply double_iff.mpr
  intro G x y cx xy yg hx hy
  let f (v:Mark (pad m r c) a b):Mark m r c:=
    ⟨v.row,v.col,(pad_hit v.hit).1,(pad_hit v.hit).2.1,(pad_hit v.hit).2.2⟩
  let F:=G.map f G.later (pad_hit hx).1 (fun _ _ e=> e) (fun _ _ e=> e) (fun _ e=> e) (fun _ e=> e)
  exact double_iff.mp ok F x y cx xy yg (pad_hit hx).2.2 (pad_hit hy).2.2
private theorem sum_prefix {r a:Nat} (h:r≤ a) (f:Nat→ Nat):sum r f≤ sum a f:=by
  induction a with
  | zero =>
    have eq:r=0:=by omega
    subst r;exact Nat.le_refl _
  | succ a ih =>
    by_cases eq:r=a+1
    · subst r;exact Nat.le_refl _
    · have:=ih (by omega);change sum r f≤ sum a f+f a;omega
private theorem pad_dominates {m:Matrix} {r c a:Nat} (hr:r≤ a) (hc:c≤ a) :
    mass m r c≤ mass (pad m r c) a a:=by
  calc mass m r c≤ sum r (fun i=> rowSum (pad m r c) i a):=by
        apply sum_le_on
        intro i hi
        calc rowSum m i c=rowSum (pad m r c) i c:=sum_eq_on (by intro j hj;simp [pad,hi,hj])
             _ ≤ rowSum (pad m r c) i a:=sum_prefix hc _
       _≤_:=sum_prefix hr _
private theorem near_power {n:Nat} (pos:0< n):∃j:Nat,n≤5^j ∧ 5^j≤5*n:=by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e:n=0
    · subst n;exact ⟨0,by decide,by decide⟩
    · obtain ⟨j,lo,hi⟩:=ih (by omega)
      by_cases room:n+1≤5^j
      · exact ⟨j,room,by omega⟩
      · exact ⟨j+1,by rw [Nat.pow_succ'];omega,by rw [Nat.pow_succ'];omega⟩
theorem double_rectangle {k r c:Nat} {m:Matrix} (pos:0< k) (ok:AvoidDouble k m r c) :
    mass m r c ≤ (5*chunkCoefficient)*(k*max r c):=by
  let n:=max r c
  by_cases empty:n=0
  · have rr:r=0:=by simp [n] at empty;omega
    subst r;simp [mass,sum]
  · obtain ⟨j,lo,hi⟩:=near_power (show 0< n by omega)
    have charge:=power_bound pos j (pad m r c) (pad_double ok)
    have cover:=pad_dominates (Nat.le_trans (Nat.le_max_left _ _) lo) (Nat.le_trans (Nat.le_max_right _ _) lo) (m:=m)
    have growth:=Nat.mul_le_mul_left chunkCoefficient (Nat.mul_le_mul_left k hi)
    calc mass m r c ≤ chunkCoefficient*(k*5^j):=Nat.le_trans cover charge
         _ ≤ chunkCoefficient*(k*(5*n)):=growth
         _ = _:=by dsimp [n];ac_rfl
theorem horizontal_rectangle {k r c b:Nat} {m:Matrix}
    (pos:0< k) (bp:0< b) (ok:AvoidMany k b m r c) :
    mass m r c≤ b*((5*chunkCoefficient)*(k*max r c)+r):=
  Thinning.many_budget bp ok (fun _ h=> double_rectangle pos h)
end DequeHorizontal
end
/- BEGIN source module Splay.PhysicalOscillator -/
section
variable {α β γ:Type _}
namespace DequeSplay
open DequeMatrix DequeOscMatrix DequeHorizontal
namespace Trace
structure ReceiptRows (H:Trace) (lagBound activityBound:Nat) where
  entries:Nat→ List H.Receipt
  owner:∀r e,e∈entries r → e.donor=r
  order:∀r,(entries r).Pairwise (fun a b=> a.acquire< b.acquire)
  lag:∀r e,e∈entries r →
    ((entries r).filter (fun b=> decide (e.date< b.acquire ∧ b.acquire< e.acquire))).length< lagBound
  activity:∀r e,e∈entries r → (H.farTimes e.target).length≤ activityBound
namespace ReceiptRows
variable {H:Trace} {k K:Nat}
def straddlers (L:H.ReceiptRows k K) (r s:Nat):=
  (L.entries r).filter (fun e=> decide (e.date< s ∧ s< e.acquire))
theorem straddlers_le (L:H.ReceiptRows k K) (r s:Nat) :
    (L.straddlers r s).length≤ k:=by
  apply straddle_bound _ Receipt.acquire Receipt.date s k
  · exact (L.order r).sublist (List.filter_sublist ..)
  · intro a m
    simpa using (List.mem_filter.mp m).2
  · intro a m
    have bound:=L.lag r a (List.mem_filter.mp m).1
    have sub:=(List.filter_sublist (p:=fun e=> decide (e.date< s ∧ s< e.acquire)) (l:=L.entries r)).filter
      (fun e=> decide (a.date< e.acquire ∧ e.acquire< a.acquire))
    exact Nat.lt_of_le_of_lt sub.length_le bound
end ReceiptRows
end Trace
end DequeSplay
end
/- BEGIN source module Splay.ReceiptSlabs -/
section
variable {α β γ:Type _}
namespace DequeSplay
open DequeMatrix DequeOscMatrix DequeHorizontal
structure TimeSlabs where
  index:Nat → Nat
  upper:Nat → Nat
  contains:∀ t,t ≤ upper (index t)
  separates:∀ {a b},index a < index b → upper (index a) ≤ b
namespace TimeSlabs
theorem time_lt (J:TimeSlabs) {a b} (lt:J.index a < J.index b):a < b:=by
  have le:=Nat.le_trans (J.contains a) (J.separates lt)
  exact Nat.lt_of_le_of_ne le (fun e => by subst b; omega)
end TimeSlabs
namespace Trace
structure SlabReceipts (H:Trace) (J:TimeSlabs) (k K:Nat) where
  entries:Nat → List H.Receipt
  owner:∀ r e,e ∈ entries r → e.donor = r
  order:∀ r,(entries r).Pairwise (fun a b => a.acquire < b.acquire)
  lag:∀ r e,e ∈ entries r →
    ((entries r).filter (fun a => decide
      (J.upper (J.index e.date) < a.acquire ∧ a.acquire < e.acquire))).length < k
  activity:∀ r e,e ∈ entries r → (H.farTimes e.target).length ≤ K
namespace SlabReceipts
variable {H:Trace} {J:TimeSlabs} {k K:Nat}
def matrix (L:H.SlabReceipts J k K) (R:Nat → Nat):Matrix:=
  fun i j => (L.entries (R i)).any (fun e => J.index e.date == j)
theorem hit {L:H.SlabReceipts J k K} {R:Nat → Nat} {i j}
    (h:L.matrix R i j = true) :
    ∃ e,e ∈ L.entries (R i) ∧ e.donor = R i ∧ J.index e.date = j:=by
  obtain ⟨e,m,eq⟩:=List.any_eq_true.mp h
  exact ⟨e,m,L.owner _ _ m,by simpa using eq⟩
def across (L:H.SlabReceipts J k K) (r s:Nat):=
  (L.entries r).filter (fun e => decide (J.upper (J.index e.date) < s ∧ s < e.acquire))
theorem across_le (L:H.SlabReceipts J k K) (r s:Nat):(L.across r s).length ≤ k:=by
  apply straddle_bound _ Receipt.acquire (fun e => J.upper (J.index e.date)) s k
  · exact (L.order r).sublist (List.filter_sublist ..)
  · intro a m
    simpa using (List.mem_filter.mp m).2
  · intro a m
    have bound:=L.lag r a (List.mem_filter.mp m).1
    have sub:=(List.filter_sublist
      (p:=fun e => decide (J.upper (J.index e.date) < s ∧ s < e.acquire))
      (l:=L.entries r)).filter
      (fun b => decide (J.upper (J.index a.date) < b.acquire ∧ b.acquire < a.acquire))
    exact Nat.lt_of_le_of_lt sub.length_le bound
theorem dead_of_columns (L:H.SlabReceipts J k K) {R:Nat → Nat} (x:H.Receipt)
    {laterRow guardDate:Nat} (later:x.donor < R laterRow) (early:guardDate < x.donor)
    (js:List Nat) (distinct:js.Nodup)
    (middle:∀ j ∈ js,J.index x.date < j ∧ j < J.index guardDate ∧
      L.matrix R laterRow j = true) (many:k < js.length):x.target ≤ R laterRow:=by
  apply Nat.le_of_not_gt
  intro survives
  have included:js ⊆ (L.across (R laterRow) x.donor).map (fun y => J.index y.date):=by
    intro j member
    obtain ⟨lt,gt,mark⟩:=middle j member
    obtain ⟨y,row,donor,slab⟩:=hit mark
    have left:x.date < y.date:=J.time_lt (by omega)
    have right:J.upper (J.index y.date) ≤ guardDate:=J.separates (by omega)
    have dateUpper:=J.contains y.date
    have after:=receipt_straddles x y (by omega) left (by omega) (by omega)
    exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨row,by simp; omega⟩,slab⟩
  have byNames:=distinct.length_le_of_subset included
  simp only [List.length_map] at byNames
  have rowBound:=L.across_le (R laterRow) x.donor
  omega
theorem avoids (L:H.SlabReceipts J k K) {r c:Nat} (R:Nat → Nat)
    (rows:∀ a b,a < b → b < r → R a < R b) :
    AvoidMany (K+2) (k+1) (L.matrix R) r c:=by
  classical
  intro G js sorted inside
  apply Nat.lt_of_not_ge
  intro many
  let read:=fun (h:Mark (L.matrix R) r c) => Classical.choose (hit h.hit)
  have info (h:Mark (L.matrix R) r c) :
      read h ∈ L.entries (R h.row) ∧ (read h).donor = R h.row ∧ J.index (read h).date = h.col:=
    Classical.choose_spec (hit h.hit)
  let guard:=read G.guard
  let x:=read G.center
  have guardTime:=guard.tagOnCapture.1
  have guardBefore:=guard.before
  have gx:=(info G.guard).2.1
  have xx:=(info G.center).2.1
  have gFirst:=rows _ _ G.early G.center.rowBound
  have mid:=rows _ _ G.middle G.laterBound
  have early:guard.date < x.donor:=by change (read G.guard).date < (read G.center).donor; dsimp [guard] at guardTime guardBefore; omega
  have dead:x.target ≤ R G.later:=L.dead_of_columns x (by dsimp [x]; omega) early
    js (sorted.imp Nat.ne_of_lt) (fun j mem => by
      obtain ⟨a,b,h⟩:=inside j mem
      simpa only [x,guard,(info G.center).2.2,(info G.guard).2.2] using And.intro a (And.intro b h))
    (by omega)
  let a:=fun i => read (G.p i)
  let b:=fun i => read (G.q i)
  have beforeGuard:x.date < guard.date:=J.time_lt (by
    obtain ⟨j,m⟩:=List.exists_mem_of_ne_nil (l:=js) (by rintro rfl; simp at many)
    obtain ⟨lo,hi,_⟩:=inside j m
    simpa only [x,guard,(info G.center).2.2,(info G.guard).2.2] using Nat.lt_trans lo hi)
  have old:∀ i,x.date < (a i).donor ∧ x.date < (b i).donor:=by
    intro i
    have ha:=(info (G.p i)).2.1
    have hb:=(info (G.q i)).2.1
    have left:=rows _ _ (G.leftRows i).1 (G.p i).rowBound
    have right:=rows _ _ (G.rightRows i) (G.q i).rowBound
    dsimp [a,b,guard] at *
    omega
  have intervals:∀ i,(a i).date < (b i).date ∧ (b i).date < x.date:=by
    intro i
    constructor
    · apply J.time_lt; simpa only [a,b,(info (G.p i)).2.2,(info (G.q i)).2.2] using (G.arms i).1
    · apply J.time_lt; simpa only [b,x,(info (G.q i)).2.2,(info G.center).2.2] using (G.arms i).2
  have lower:∀ i,(a i).target < x.target:=by
    intro i
    have xa:=old i
    have fs:=intervals i
    have stop:=x.target_after
    have upperRow:=rows _ _ (G.leftRows i).2 G.center.rowBound
    have donor:=(info (G.p i)).2.1
    have val:=(a i).valid
    apply H.below_later_tag (by omega:(a i).donor+1 ≤ H.n) (a i).tagOnRelease
      (by omega) (by omega) x.tagOnCapture.2.1 _ (a i).released
    dsimp only [a,x] at *
    omega
  have upper:∀ i,x.target < (b i).target:=by
    intro i
    have beyond:=rows _ _ (G.rightRows i) (G.q i).rowBound
    have last:=(b i).target_after
    have eq:=(info (G.q i)).2.1
    dsimp only [b] at *
    omega
  have apart:∀ i j,i < j → (b i).date < (a j).date:=by
    intro i j less
    apply J.time_lt
    simpa only [a,b,(info (G.q i)).2.2,(info (G.p j)).2.2] using G.order i j less
  have expensive:=flanking_activity x a b lower upper intervals apart old
  have cap:=L.activity _ x (info G.center).1
  omega
theorem rectangle (L:H.SlabReceipts J k K) (r c:Nat) (R:Nat → Nat)
    (rows:∀ a b,a < b → b < r → R a < R b) :
    mass (L.matrix R) r c ≤ (k+1)*((5*chunkCoefficient)*((K+2)*max r c)+r):=
  horizontal_rectangle (by omega) (by omega) (L.avoids R rows)
end SlabReceipts
end Trace
end DequeSplay
end
/- BEGIN source module Splay.ReceiptMultiplicity -/
section
variable {α β γ:Type _}
namespace DequeSplay
open DequeMatrix DequeHorizontal
namespace Trace
namespace ReceiptRows
variable {H:Trace} {k K:Nat}
noncomputable def repeated (L:H.ReceiptRows k K) (J:TimeSlabs) (R:Nat → Nat)
    (r:Nat) (e:H.Receipt):Bool:=by
  classical exact decide (∃ i < r,R i < e.donor ∧
    ∃ x ∈ L.entries (R i),x.target = e.target ∧ J.index x.date = J.index e.date)
theorem repeated_iff {L:H.ReceiptRows k K} {J:TimeSlabs} {R:Nat → Nat}
    {r:Nat} {e:H.Receipt}:L.repeated J R r e ↔
    ∃ i < r,R i < e.donor ∧
      ∃ x ∈ L.entries (R i),x.target = e.target ∧ J.index x.date = J.index e.date:=by
  classical simp [repeated]
theorem other_straddles {x y:H.Receipt} (names:x.target < y.target)
    (alive:y.donor < x.target) (rows:x.donor < y.donor)
    (old:y.date < x.donor):x.donor < y.acquire:=by
  have valid:=y.valid
  have after:=x.target_after
  have dx:=x.tagOnCapture.1
  have bx:=x.before
  have xy:x.date < y.date:=by
    rcases Nat.lt_trichotomy x.date y.date with h | eq | h
    · exact h
    · have l:=x.far
      have m:=y.far
      rw [eq] at l
      cases a:H.op y.date <;> simp [a,Op.Far] at l m <;> omega
    · have reverse:=H.below_later_tag (by omega:y.donor+1 ≤ H.n) y.tagOnRelease h
        (by omega) x.tagOnCapture.2.1 (by omega) y.released
      omega
  exact receipt_straddles x y rows xy old alive
private theorem split_len (xs:List α) (f:α → Bool) :
    (xs.filter f).length+(xs.filter (fun e=>!(f e))).length=xs.length:=by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases h:f a <;> simp [h] <;> omega
private theorem least_name (xs:List α) (key:α → Nat) (ne:xs ≠ []) :
    ∃ x ∈ xs,∀ y ∈ xs,key x ≤ key y:=by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    by_cases empty:rest = []
    · subst rest; exact ⟨a,by simp,by simp⟩
    · obtain ⟨q,hq,least⟩:=ih empty
      by_cases le:key a ≤ key q
      · refine ⟨a,by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | m
        · omega
        · exact Nat.le_trans le (least y m)
      · refine ⟨q,by simp [hq],?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | m
        · omega
        · exact least y m
def inSlab (J:TimeSlabs) (j:Nat) (e:H.Receipt):Bool:=J.index e.date == j
def CutsRows (J:TimeSlabs) (R:Nat → Nat) (r:Nat):Prop:=
  ∀ i < r,∀ t u,t < R i → J.index t = J.index u → u < R i
theorem cell_repeats (L:H.ReceiptRows k K) (J:TimeSlabs) (R:Nat → Nat) (r i j:Nat)
    (cuts:CutsRows J R r)
    (unique:((L.entries (R i)).map Receipt.target).Nodup) :
    (((L.entries (R i)).filter (inSlab J j)).filter (L.repeated J R r)).length ≤ k+1:=by
  classical
  let row:=L.entries (R i)
  let ys:=(row.filter (inSlab J j)).filter (L.repeated J R r)
  change ys.length ≤ k+1
  by_cases empty:ys=[]
  · simp [empty]
  obtain ⟨v,mv,minimum⟩:=least_name ys Receipt.target empty
  have member (z:H.Receipt) (m:z∈ys):z∈row ∧ J.index z.date=j ∧ L.repeated J R r z:=by
    obtain ⟨cell,seen⟩:=List.mem_filter.mp m
    obtain ⟨entry,slab⟩:=List.mem_filter.mp cell
    exact ⟨entry,by simpa [inSlab] using slab,seen⟩
  have vm:=member v mv
  obtain ⟨a,ha,early,x,mx,same,window⟩:=repeated_iff.mp vm.2.2
  have rowx:=L.owner _ _ mx
  have rowv:=L.owner _ _ vm.1
  have datex:=x.tagOnCapture.1
  have prior:=x.before
  have live:=v.target_after
  let isMin:=fun (e:H.Receipt) => e.target == v.target
  let eqs:=ys.filter isMin
  let more:=ys.filter (fun e => !(isMin e))
  have sub:ys.Sublist row:=(List.filter_sublist ..).trans (List.filter_sublist ..)
  have nameOrder:ys.Pairwise (fun a b => a.target ≠ b.target):=
    (List.pairwise_map.mp unique).sublist sub
  have eqNames:(eqs.map Receipt.target).Nodup:=List.pairwise_map.mpr (nameOrder.filter _)
  have eqSub:eqs.map Receipt.target ⊆ [v.target]:=by
    intro z h
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp h
    have sameKey:=(List.mem_filter.mp he).2
    simpa [isMin] using sameKey
  have eqCount:=eqNames.length_le_of_subset eqSub
  simp only [List.length_map,List.length_singleton] at eqCount
  have others:more ⊆ L.straddlers (R i) x.donor:=by
    intro y hy
    obtain ⟨ym,ne⟩:=List.mem_filter.mp hy
    have fields:=member y ym
    have right:=L.owner _ _ fields.1
    have low:=minimum y ym
    have neq:y.target ≠ v.target:=by simpa [isMin] using ne
    have old:=cuts a ha x.date y.date (by omega) (by omega)
    have after:=other_straddles (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega)
    exact List.mem_filter.mpr ⟨fields.1,by simp; omega⟩
  have distinct:more.Nodup:=(nameOrder.filter _).imp (fun h eq=> h (congrArg Receipt.target eq))
  have count:=Nat.le_trans (distinct.length_le_of_subset others) (L.straddlers_le (R i) x.donor)
  have split:eqs.length+more.length=ys.length:=split_len _ _
  omega
end ReceiptRows
end Trace
end DequeSplay
end
/- BEGIN source module Splay.ReceiptWeight -/
section
variable {α β γ:Type _}
namespace DequeSplay
open DequeMatrix DequeHorizontal
namespace Trace
namespace ReceiptRows
variable {H:Trace} {k K:Nat}
private theorem filter_shorter (xs:List α) {p q:α → Bool}
    (incl:∀ a ∈ xs,p a → q a):(xs.filter p).length ≤ (xs.filter q).length:=by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have next:=ih (fun x hx => incl x (by simp [hx]))
    have head:=incl a (by simp)
    cases hp:p a <;> cases hq:q a <;> simp_all <;> omega
def toSlabs (L:H.ReceiptRows k K) (J:TimeSlabs):H.SlabReceipts J k K where
  entries:=L.entries
  owner:=L.owner
  order:=L.order
  lag r e m:=Nat.lt_of_le_of_lt
    (filter_shorter (L.entries r) (by
      intro a _ yes
      have:=J.contains e.date
      simp only [decide_eq_true_eq] at *
      omega)) (L.lag r e m)
  activity:=L.activity
private theorem sum_add' (n:Nat) (f g:Nat → Nat) :
    sum n (fun i => f i + g i) = sum n f + sum n g:=by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih]; omega
private theorem sum_mul' (n a:Nat) (f:Nat → Nat) :
    sum n (fun i => a*f i) = a * sum n f:=by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp [sum,ih,Nat.mul_add]
private theorem point_sum (n v:Nat) (bound:v < n) :
    sum n (fun j => if v = j then 1 else 0) = 1:=by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e:v = n
    · subst v
      have no:sum n (fun j=> if n=j then 1 else 0) = sum n (fun _=>0):=
        sum_eq_on (fun j hj => by simp [Nat.ne_of_gt hj])
      simp [sum,no,constant_sum]
    · have lt:v< n:=by omega
      simp [sum,e,ih lt]
private theorem bins (xs:List α) (f:α → Nat) (c:Nat) (bounded:∀ e ∈ xs,f e < c) :
    xs.length = sum c (fun j => (xs.filter (fun e=> f e == j)).length):=by
  induction xs with
  | nil => simp [constant_sum]
  | cons e xs ih =>
    have small:=bounded e (by simp)
    have eq:=ih (fun x m=> bounded x (by simp [m]))
    have step:=sum_eq_on (n:=c) (f:=fun j=>((e::xs).filter (fun e=> f e==j)).length)
      (g:=fun j=>(if f e=j then 1 else 0)+(xs.filter (fun e=> f e==j)).length) (by
        intro j hj; by_cases h:f e=j <;> simp [h,Nat.add_comm])
    rw [step,sum_add',point_sum c (f e) small,←eq]
    simp [Nat.add_comm]
theorem far_same {a b:H.Receipt} (eq:a.date=b.date):a.target=b.target:=by
  have x:=a.far
  have y:=b.far
  rw [eq] at x
  cases q:H.op b.date <;> simp [q,Op.Far] at x y <;> omega
noncomputable def newMarks (L:H.ReceiptRows k K) (J:TimeSlabs) (R:Nat → Nat)
    (r i:Nat):=(L.entries (R i)).filter (fun e=>!(L.repeated J R r e))
theorem first_charge (L:H.ReceiptRows k K) (J:TimeSlabs) (R:Nat → Nat) (r:Nat)
    (D:List Nat) (selected:∀ i < r,∀ e ∈ L.entries (R i),e.target ∈ D)
    (rows:∀ i j,i < j → j < r → R i < R j)
    (unique:∀ i < r,((L.entries (R i)).map Receipt.target).Nodup) :
    sum r (fun i => (L.newMarks J R r i).length) ≤
      (D.map (fun x => (H.farTimes x).length)).sum:=by
  classical
  let dates:=fun i => (L.newMarks J R r i).map Receipt.date
  let all:=(List.range r).flatMap dates
  have within (i:Nat) (hi:i< r):(dates i).Nodup:=by
    have names:=(List.pairwise_map.mp (unique i hi)).filter (fun e=>!(L.repeated J R r e))
    exact List.pairwise_map.mpr (names.imp (fun neq eq => neq (far_same eq)))
  have distinct:all.Nodup:=by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i hi; exact within i (List.mem_range.mp hi)
    · apply List.pairwise_lt_range.imp_of_mem
      intro i j hi hj lt a ma b mb eq
      obtain ⟨x,mx,xa⟩:=List.mem_map.mp ma
      obtain ⟨y,my,yb⟩:=List.mem_map.mp mb
      obtain ⟨xm,_⟩:=List.mem_filter.mp mx
      obtain ⟨ym,newY⟩:=List.mem_filter.mp my
      have donor:=L.owner _ _ ym
      have sameDate:x.date=y.date:=by omega
      have repeated:L.repeated J R r y:=repeated_iff.mpr
        ⟨i,List.mem_range.mp hi,by have:=rows _ _ lt (List.mem_range.mp hj); omega,
          x,xm,far_same sameDate,congrArg J.index sameDate⟩
      simp [repeated] at newY
  have contained:all ⊆ D.flatMap H.farTimes:=by
    intro t m
    obtain ⟨i,hi,mt⟩:=List.mem_flatMap.mp m
    obtain ⟨x,mx,rfl⟩:=List.mem_map.mp mt
    have member:=(List.mem_filter.mp mx).1
    have valid:=x.valid
    have before:=x.before
    have date:=x.tagOnCapture.1
    exact List.mem_flatMap.mpr ⟨x.target,selected i (List.mem_range.mp hi) _ member,
      mem_farTimes.mpr ⟨by omega,x.far⟩⟩
  have cost:=distinct.length_le_of_subset contained
  simpa [all,dates,List.length_flatMap,range_sum] using cost
private theorem partition_len (xs:List α) (f:α → Bool) :
    xs.length=(xs.filter (fun e=>!(f e))).length+(xs.filter f).length:=by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e:f a <;> simp [e] <;> omega
theorem target_weight (L:H.ReceiptRows k K) (J:TimeSlabs) (R:Nat → Nat) (r c:Nat)
    (D:List Nat) (selected:∀ i < r,∀ e ∈ L.entries (R i),e.target ∈ D)
    (rows:∀ i j,i < j → j < r → R i < R j)
    (cuts:CutsRows J R r) (bounded:∀ i < r,∀ e ∈ L.entries (R i),J.index e.date< c)
    (unique:∀ i < r,((L.entries (R i)).map Receipt.target).Nodup) :
    sum r (fun i => (L.entries (R i)).length) ≤
      (D.map (fun x => (H.farTimes x).length)).sum +
      (k+1)*((k+1)*((5*chunkCoefficient)*((K+2)*max r c)+r)):=by
  classical
  let B:=L.toSlabs J
  let seen:=L.repeated J R r
  let old:=fun i => (L.entries (R i)).filter seen
  have cell (i j:Nat) (hi:i< r) :
      ((old i).filter (fun e=> J.index e.date==j)).length ≤
        (k+1)*(if B.matrix R i j then 1 else 0):=by
    have comm:(old i).filter (fun e=> J.index e.date==j) =
        ((L.entries (R i)).filter (inSlab J j)).filter seen:=by
      simp only [old,List.filter_filter,inSlab]
      apply List.filter_congr
      intro e _; simp [Bool.and_comm]
    rw [comm]
    by_cases hit:B.matrix R i j = true
    · simpa [hit,seen] using L.cell_repeats J R r i j cuts (unique i hi)
    · have vacant:(L.entries (R i)).filter (inSlab J j) = []:=by
        apply List.filter_eq_nil_iff.mpr
        intro e m yes
        exact hit (List.any_eq_true.mpr ⟨e,m,yes⟩)
      simp [vacant,hit]
  have repeatBound:sum r (fun i=>(old i).length) ≤ (k+1)*mass (B.matrix R) r c:=by
    rw [mass,←sum_mul']
    apply sum_le_on
    intro i hi
    rw [bins (old i) (fun e=> J.index e.date) c (fun e m=> bounded _ hi e (List.mem_filter.mp m).1)]
    rw [rowSum,←sum_mul']
    exact sum_le_on (fun j _ => cell i j hi)
  have split:=sum_eq_on (n:=r) (f:=fun i=>(L.entries (R i)).length)
    (g:=fun i=>(L.newMarks J R r i).length+(old i).length)
    (fun i _=> partition_len (L.entries (R i)) seen)
  rw [split,sum_add']
  exact Nat.add_le_add (L.first_charge J R r D selected rows unique)
    (Nat.le_trans repeatBound (Nat.mul_le_mul_left (k+1) (B.rectangle r c R rows)))
end ReceiptRows
end Trace
end DequeSplay
end
/- BEGIN source module Splay.ReceiptCuts -/
section
variable {α β γ:Type _}
namespace DequeSplay
namespace TimeSlabs
private def crossed (cuts:List Nat) (t:Nat):=
  (cuts.filter (fun b=> decide (b≤ t))).length
private theorem crossed_mono (cuts:List Nat) {s t:Nat} (le:s≤ t) :
    crossed cuts s ≤ crossed cuts t:=by
  induction cuts with
  | nil => simp [crossed]
  | cons x xs ih =>
    change ((x::xs).filter _).length ≤ ((x::xs).filter _).length
    change (xs.filter _).length ≤ (xs.filter _).length at ih
    by_cases a:x≤ s <;> by_cases b:x≤ t <;> simp_all <;> omega
private theorem crossed_strict (cuts:List Nat) {s d t:Nat} (cut:d∈cuts)
    (before:s< d) (after:d≤ t):crossed cuts s < crossed cuts t:=by
  induction cuts with
  | nil => simp at cut
  | cons x xs ih =>
    change ((x::xs).filter _).length < ((x::xs).filter _).length
    rcases List.mem_cons.mp cut with h|m
    · subst x
      have base:=crossed_mono xs (Nat.le_trans (Nat.le_of_lt before) after)
      unfold crossed at base
      simp [Nat.not_le_of_gt before,after]; omega
    · have next:=ih m
      unfold crossed at next
      by_cases a:x≤ s <;> by_cases b:x≤ t <;> simp_all <;> omega
def cutIndex (cuts:List Nat) (n t:Nat):=crossed cuts t + (t-n)
theorem index_mono (cuts:List Nat) (n:Nat) {s t:Nat} (le:s≤ t) :
    cutIndex cuts n s ≤ cutIndex cuts n t:=
  Nat.add_le_add (crossed_mono cuts le) (by omega)
theorem index_cut (cuts:List Nat) (n:Nat) {s d t:Nat}
    (cut:d∈cuts) (before:s< d) (after:d≤ t) :
    cutIndex cuts n s < cutIndex cuts n t:=by
  have a:=crossed_strict cuts cut before after
  unfold cutIndex
  omega
private def bucket (cuts:List Nat) (n j:Nat):=
  (List.range (n+j+1)).filter (fun t=> cutIndex cuts n t == j)
private theorem in_bucket (cuts:List Nat) (n t:Nat):t∈bucket cuts n (cutIndex cuts n t):=by
  have le:t≤ n+cutIndex cuts n t:=by unfold cutIndex; omega
  simp [bucket]; omega
def cutUpper (cuts:List Nat) (n j:Nat):=
  ((bucket cuts n j).max?).getD 0
theorem cut_upper_spec (cuts:List Nat) (n t:Nat) :
    t≤ cutUpper cuts n (cutIndex cuts n t) ∧
      cutIndex cuts n (cutUpper cuts n (cutIndex cuts n t)) = cutIndex cuts n t:=by
  let b:=bucket cuts n (cutIndex cuts n t)
  have member:t∈b:=in_bucket cuts n t
  have ne:b≠[]:=by intro e; simp [e] at member
  have top:=List.max_mem ne
  have ht:=List.le_max_of_mem member
  have same:cutUpper cuts n (cutIndex cuts n t) = b.max ne:=by
    change b.max?.getD 0=_
    rw [List.max?_eq_some_max ne]
    rfl
  rw [same]
  exact ⟨ht,by simpa using (List.mem_filter.mp top).2⟩
def ofCuts (cuts:List Nat) (n:Nat):TimeSlabs where
  index:=cutIndex cuts n
  upper:=cutUpper cuts n
  contains t:=(cut_upper_spec cuts n t).1
  separates:=by
    intro a b ord
    apply Nat.le_of_not_gt; intro wrong
    have le:=index_mono cuts n (Nat.le_of_lt wrong)
    rw [(cut_upper_spec cuts n a).2] at le
    omega
theorem within (cuts:List Nat) (n:Nat) {t:Nat} (valid:t≤ n) :
    (ofCuts cuts n).index t ≤ cuts.length:=by
  simpa [ofCuts,cutIndex,crossed,Nat.sub_eq_zero_of_le valid] using
    List.length_filter_le (fun d=> decide (d≤ t)) cuts
theorem before_upper_cut (cuts:List Nat) (n:Nat) {a d:Nat} (member:d∈cuts) (early:a< d) :
    (ofCuts cuts n).upper ((ofCuts cuts n).index a) < d:=by
  apply Nat.lt_of_not_ge
  intro wrong
  have strict:=index_cut cuts n member early wrong
  change cutIndex cuts n a < cutIndex cuts n (cutUpper cuts n (cutIndex cuts n a)) at strict
  rw [(cut_upper_spec cuts n a).2] at strict
  omega
end TimeSlabs
namespace Trace.ReceiptRows
open DequeMatrix DequeHorizontal
private def rowAt (ds:List Nat) (i:Nat):=ds[i]?.getD 0
private theorem row_spec (ds:List Nat) (i:Nat) (hi:i< ds.length) :
    rowAt ds i=ds[i]:=by simp [rowAt,List.getElem?_eq_getElem hi]
private theorem row_sum (ds:List Nat) (f:Nat→ Nat) :
    sum ds.length (fun i=> f (rowAt ds i)) = (ds.map f).sum:=by
  rw [←range_sum]
  have eq:(List.range ds.length).map (rowAt ds) = ds:=by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range]
      exact row_spec _ _ hj
  calc _ = (((List.range ds.length).map (rowAt ds)).map f).sum:=by simp [List.map_map,Function.comp_def]
       _ = _:=by rw [eq]
theorem on_donors {H:Trace} {k K:Nat} (L:H.ReceiptRows k K)
    (ds:List Nat) (sort:ds.Pairwise (·<·)) (D:List Nat)
    (selected:∀ d∈ds,∀ e∈L.entries d,e.target∈D)
    (unique:∀ d∈ds,((L.entries d).map Receipt.target).Nodup) :
    (ds.map (fun d=>(L.entries d).length)).sum ≤
      (D.map (fun x=>(H.farTimes x).length)).sum +
      (k+1)*((k+1)*((5*chunkCoefficient)*((K+2)*(ds.length+1))+ds.length)):=by
  let J:=TimeSlabs.ofCuts ds H.n
  let R:=rowAt ds
  have withRow (i:Nat) (hi:i< ds.length):R i ∈ ds:=by
    simpa only [R,row_spec _ _ hi] using List.getElem_mem (l:=ds) hi
  have rows:∀i j,i< j → j< ds.length → R i< R j:=by
    intro i j lt hj
    have hi:=Nat.lt_trans lt hj
    simpa only [R,row_spec ds i hi,row_spec ds j hj] using sort.rel_getElem_of_lt hi hj lt
  have cuts:CutsRows J R ds.length:=by
    intro i hi a b early equal
    apply Nat.lt_of_not_ge; intro late
    have strict:=TimeSlabs.index_cut ds H.n (withRow i hi) early late
    change J.index a < J.index b at strict
    omega
  have bounded:∀i< ds.length,∀e∈L.entries (R i),J.index e.date< ds.length+1:=by
    intro i _ e _
    have t:=e.tagOnCapture.1
    have v:=e.before
    have cap:=e.valid
    exact Nat.lt_succ_of_le (TimeSlabs.within ds H.n (by omega))
  have cost:=L.target_weight J R ds.length (ds.length+1) D
    (fun i h=> selected _ (withRow i h)) rows cuts bounded (fun i h=> unique _ (withRow i h))
  rw [Nat.max_eq_right (Nat.le_succ _)] at cost
  change sum ds.length (fun i=>(L.entries (rowAt ds i)).length)≤_ at cost
  rw [row_sum ds (fun d=>(L.entries d).length)] at cost
  exact cost
end Trace.ReceiptRows
end DequeSplay
end
/- BEGIN source module Splay.CohortBudgetReceipts -/
section
variable {α β γ:Type _}
namespace DequeSplay
open CohortBudget DequeHorizontal
namespace Trace
noncomputable def activity (H:Trace) (x:Nat):=(H.farTimes x).length
theorem activity_le (H:Trace) (x:Nat):H.activity x ≤ H.n:=by
  classical
  simpa [activity,farTimes] using
    (List.length_filter_le (fun t => decide ((H.op t).Far x)) (List.range H.n))
theorem activity_budget (H:Trace):bill (List.range H.n) (fun x => 1+H.activity x) ≤ 2*H.n:=by
  classical
  have far (x:Nat):H.activity x =
      bill (List.range H.n) (fun t => if (H.op t).Far x then 1 else 0):=by
    simp [activity,farTimes,filter_len]
  have byDate (t:Nat):bill (List.range H.n) (fun x => if (H.op t).Far x then 1 else 0) ≤ 1:=by
    cases h:H.op t with
    | push x => simp [Op.Far,bill]
    | pop x => simp [Op.Far,bill]
    | shift y =>
      simp only [Op.Far,Op.shift.injEq,reduceCtorEq,or_false]
      rw [one_bin]; split <;> omega
    | pushMax y =>
      simp only [Op.Far,Op.pushMax.injEq,reduceCtorEq,false_or]
      rw [one_bin]; split <;> omega
  rw [bill_add]
  rw [show H.activity = fun x => bill (List.range H.n) (fun t => if (H.op t).Far x then 1 else 0) from funext far]
  rw [bill_swap]
  have total:=bill_mono (xs:=List.range H.n) (fun t _ => byDate t)
  have fees:bill (List.range H.n) (fun _ => 1) = H.n:=by simp [bill]
  rw [fees] at total ⊢
  omega
namespace ReceiptRows
variable {H:Trace} {k K:Nat}
noncomputable def byRank (L:H.ReceiptRows k K) (j:Nat):H.ReceiptRows k (2^(j+1)) where
  entries p:=(L.entries p).filter (fun e => rank H.activity e.target == j)
  owner p e m:=L.owner p e (List.mem_filter.mp m).1
  order p:=(L.order p).filter _
  lag:=by
    intro p e m
    have orig:=L.lag p e (List.mem_filter.mp m).1
    exact Nat.lt_of_le_of_lt (((List.filter_sublist ..).filter _).length_le) orig
  activity:=by
    intro p e m
    have jv:rank H.activity e.target = j:=by simpa using (List.mem_filter.mp m).2
    have high:=Nat.lt_log2_self (n:=1+H.activity e.target)
    change (1+H.activity e.target).log2 = j at jv
    rw [jv] at high
    change H.activity e.target ≤ _
    omega
def rectCoeff (k:Nat):=(k+1)*(k+1)*(40*chunkCoefficient+1)
theorem layer_price (L:H.ReceiptRows k K) (j:Nat)
    (unique:∀ p< H.n,((L.entries p).map Receipt.target).Nodup) :
    bill (donors H.activity H.n j) (fun p => ((L.byRank j).entries p).length) ≤
      bill (targets H.activity H.n j) H.activity +
        rectCoeff k*2^j*(donors H.activity H.n j).length:=by
  classical
  let ds:=donors H.activity H.n j
  let D:=targets H.activity H.n j
  have ord:ds.Pairwise (·<·):=List.pairwise_lt_range.filter _
  have selected:∀ p∈ds,∀ e∈(L.byRank j).entries p,e.target∈D:=by
    intro p _ e m
    have eq:=(List.mem_filter.mp m).2
    have valid:=e.valid
    have targetBound:=(H.exact_death (by omega:e.donor+1≤ H.n) (Forest.root_mem e.released)).1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr targetBound,eq⟩
  have uq:∀p∈ds,((((L.byRank j).entries p).map Receipt.target).Nodup):=by
    intro p m
    have mp:=List.mem_range.mp (List.mem_filter.mp m).1
    exact List.pairwise_map.mpr ((List.pairwise_map.mp (unique p mp)).filter _)
  have est:=(L.byRank j).on_donors ds ord D selected uq
  change bill ds _ ≤ bill D H.activity + _ at est
  change bill ds _ ≤ bill D H.activity + rectCoeff k*2^j*ds.length
  by_cases empty:ds=[]
  · simp [empty]
  · have dp:0< ds.length:=List.length_pos_iff.mpr empty
    have pp:0<2^j:=Nat.two_pow_pos j
    have cpos:0 < chunkCoefficient:=by decide
    have upper:(2^(j+1)+2)*(ds.length+1) ≤ 8*2^j*ds.length:=by
      have s1:2^(j+1)+2 ≤ 4*2^j:=by rw [pow_succ]; omega
      have s2:ds.length+1 ≤ 2*ds.length:=by omega
      exact (Nat.mul_le_mul s1 s2).trans_eq (by ring)
    have cheap:ds.length ≤ 2^j*ds.length:=by
      simpa using (Nat.mul_le_mul_right ds.length (show 1≤2^j by omega))
    have price:(5*chunkCoefficient)*((2^(j+1)+2)*(ds.length+1))+ds.length ≤
        (40*chunkCoefficient+1)*(2^j*ds.length):=by
      have n:=Nat.mul_le_mul_left (5*chunkCoefficient) upper
      nlinarith only [n,cheap]
    have out:=Nat.mul_le_mul_left (k+1) (Nat.mul_le_mul_left (k+1) price)
    have eq:(k+1)*((k+1)*((40*chunkCoefficient+1)*(2^j*ds.length))) =
        rectCoeff k*2^j*ds.length:=by unfold rectCoeff; ring
    rw [eq] at out
    exact est.trans (Nat.add_le_add_left out _)
noncomputable def nonGrowingMarks (L:H.ReceiptRows k K) (p:Nat):=
  (L.entries p).filter (fun e => decide (rank H.activity e.target ≤ rank H.activity p))
theorem nonGrowing_total (L:H.ReceiptRows k K)
    (unique:∀ p< H.n,((L.entries p).map Receipt.target).Nodup) :
    bill (List.range H.n) (fun p => (L.nonGrowingMarks p).length) ≤
      (1+2*rectCoeff k)*(2*H.n):=by
  classical
  let cap:=H.n+1
  let D:=fun j => targets H.activity H.n j
  let R:=fun j => donors H.activity H.n j
  let grouped:=fun j => bill (R j) (fun p => ((L.byRank j).entries p).length)
  have localMass (p:Nat) :
      (L.nonGrowingMarks p).length =
      bill (List.range cap) (fun j => if j≤ rank H.activity p then ((L.byRank j).entries p).length else 0):=by
    let xs:=L.nonGrowingMarks p
    let lvl:=fun e:H.Receipt => rank H.activity e.target
    have bound:∀e∈xs,lvl e< cap:=by
      intro e _
      have b:=H.activity_le e.target
      have a:(1+H.activity e.target).log2 < 1+H.activity e.target:=
        (Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self
      dsimp [lvl,cap,rank]; omega
    rw [←sum_layers xs lvl cap bound]
    unfold bill
    congr 1
    apply List.map_congr_left
    intro j _
    by_cases hj:j≤ rank H.activity p
    · rw [if_pos hj]
      congr 1
      simp only [xs,nonGrowingMarks,List.filter_filter,byRank]
      apply List.filter_congr
      intro e _
      by_cases he:lvl e=j <;> simp_all [lvl]
    · rw [if_neg hj]
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro e mem test
      have m:=(List.mem_filter.mp mem).2
      have eJ:lvl e=j:=by simpa using test
      simp only [decide_eq_true_eq] at m
      dsimp [lvl] at eJ
      omega
  have all:bill (List.range H.n) (fun p => (L.nonGrowingMarks p).length) =
      bill (List.range cap) grouped:=by
    simp_rw [localMass]
    rw [bill_swap]
    unfold grouped R donors
    simp only [bill_filter,decide_eq_true_eq]
  rw [all]
  have p:=bill_mono (xs:=List.range cap) (fun j _ => L.layer_price j unique)
  have mult:(fun j => rectCoeff k*2^j*(R j).length) =
      (fun j => rectCoeff k*(2^j*(R j).length)):=by funext j; ring
  change bill (List.range cap) grouped ≤ bill (List.range cap) (fun j=> bill (D j) H.activity +
    rectCoeff k*2^j*(R j).length) at p
  rw [bill_add,mult,bill_mul] at p
  have d:=target_bank H.activity H.n cap
  have a:=Nat.mul_le_mul_left (rectCoeff k) (donor_bank H.activity H.n cap)
  have f:=H.activity_budget
  have b:bill (List.range H.n) H.activity ≤ bill (List.range H.n) (fun x => 1+H.activity x):=
    bill_mono (fun _ _ => by omega)
  dsimp only [D,R] at p
  nlinarith only [p,d,a,b,f,Nat.mul_le_mul_left (2*rectCoeff k) f]
end ReceiptRows
end Trace
end DequeSplay
end
/- BEGIN source module Splay.CohortBudgetPool -/
section
variable {α β γ:Type _}
namespace DequeSplay
open CohortBudget
namespace Trace
def rawPairs (H:Trace):=(List.range H.n).flatMap H.pairs
theorem rawPairs_length (H:Trace):H.rawPairs.length=H.cost:=by
  simp [rawPairs,cost,List.length_flatMap]
private theorem forest_links_nodup {s:Forest} (ord:s.Ordered):s.links.Nodup:=by
  induction s using Forest.pairOff.induct with
  | case1 | case2 => simp [Forest.links]
  | case3 a A b B rest ih =>
    have oa:=List.pairwise_cons.mp ord
    have ob:=(List.pairwise_append.mp oa.2).2.1
    have old:=(List.pairwise_append.mp (List.pairwise_cons.mp ob).2).2.1
    apply List.nodup_cons.mpr
    refine ⟨?_,ih old⟩
    intro h
    have m:=Forest.root_mem (rest.links_inputs _ _ h).1
    have lt:=oa.1 a (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ m)))
    omega
theorem pairs_nodup (H:Trace) {t} (v:t< H.n):(H.pairs t).Nodup:=by
  have ord:=H.ordered t (by omega)
  cases op:H.op t <;> cases pre:H.atTime t <;> simp [pairs,op,pre]
  case pop.cons x a c r =>
    rw [pre] at ord
    exact forest_links_nodup (List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.1
theorem pool_iff (H:Trace) {t p z:Nat} :
    (⟨t,(p,z)⟩:PairCode) ∈ H.pairPool ↔ t< H.n ∧ H.Capture t p z:=by
  simp [pairPool,Capture]
def dirtyCode (H:Trace) (a:PairCode):=∃f,a.1< f ∧ f< a.2.1 ∧ (H.op f).Far a.2.2
noncomputable def dirtyPairs (H:Trace):Finset PairCode:=by
  classical
  exact H.pairPool.filter (H.dirtyCode ·)
theorem dirty_count (H:Trace):H.dirtyPairs.card≤ H.n:=by
  classical
  let fn (a:PairCode):=if h:H.dirtyCode a then (H.firstFar_exists h).choose else 0
  have first (a:PairCode) (m:a∈H.dirtyPairs):H.FirstFar a.1 a.2.1 a.2.2 (fn a):=by
    have d:=(Finset.mem_filter.mp m).2
    simpa only [fn,dif_pos d] using (H.firstFar_exists d).choose_spec
  have admiss (a:PairCode) (m:a∈H.dirtyPairs):a.1< H.n ∧ H.Capture a.1 a.2.1 a.2.2:=
    H.pool_iff.mp (Finset.mem_filter.mp m).1
  have bound:=Finset.card_le_card_of_injOn (s:=H.dirtyPairs) (t:=Finset.range H.n) fn (by
    intro a m
    obtain ⟨v,cap⟩:=admiss a m
    have live:=(H.exact_death (by omega:a.1+1≤ H.n)
      ((H.atTime (a.1+1)).edge_labels (H.capture_installs v cap).2).1).1
    have early:=(first a m).2.1
    exact Finset.mem_range.mpr (by omega)) (by
    rintro ⟨u,p,z⟩ m ⟨v,q,y⟩ n eq
    obtain ⟨uu,pp⟩:=admiss _ m
    obtain ⟨vv,qq⟩:=admiss _ n
    obtain ⟨uv,pq,zy⟩:=H.firstFar_unique uu vv pp qq (first _ m) (eq.symm ▸ first _ n)
    dsimp at uv pq zy
    subst v; subst q; subst y; rfl)
  simpa using bound
theorem pool_card (H:Trace):H.pairPool.card=H.rawPairs.length:=by
  classical
  rw [pairPool,Finset.card_sigma,H.rawPairs_length]
  have one:∀t∈Finset.range H.n,(H.pairs t).toFinset.card=(H.pairs t).length:=
    fun t m => List.toFinset_card_of_nodup (H.pairs_nodup (Finset.mem_range.mp m))
  rw [Finset.sum_congr rfl one]
  have same:(List.range H.n).toFinset=Finset.range H.n:=by ext a; simp
  simpa only [same,cost] using List.sum_toFinset (fun t=>(H.pairs t).length) (List.nodup_range (n:=H.n))
theorem all_receipts_cost (H:Trace) :
    Fintype.card H.Receipt ≤ H.rawPairs.length ∧ H.rawPairs.length ≤ H.n+Fintype.card H.Receipt:=by
  classical
  have lower:=Finset.card_le_card_of_injOn (s:=(Finset.univ:Finset H.Receipt)) (t:=H.pairPool)
    Receipt.pairCode (fun e _=> e.in_pool) (Receipt.pairCode_inj H).injOn
  rw [H.pool_card,Finset.card_univ] at lower
  refine ⟨lower,?_⟩
  have sub:H.pairPool ⊆ H.dirtyPairs ∪ (Finset.univ:Finset H.Receipt).image Receipt.pairCode:=by
    rintro ⟨v,p,z⟩ m
    by_cases d:H.dirtyCode ⟨v,(p,z)⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,d⟩)
    · obtain ⟨vH,cap⟩:=H.pool_iff.mp m
      obtain ⟨e,da,ta,ac⟩:=H.clean_receipt vH cap (fun t lo hi f=> d ⟨t,lo,hi,f⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,by
        simp only [Receipt.pairCode,da,ta,ac]⟩)
  rw [←H.pool_card,←Finset.card_univ (α:=H.Receipt)]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add H.dirty_count Finset.card_image_le))
noncomputable def nonGrowPool (H:Trace):=
  H.pairPool.filter (fun a => rank H.activity a.2.2 ≤ rank H.activity a.2.1)
theorem raw_nongrowth_exact (H:Trace) :
    bill H.rawPairs (nongrowth (rank H.activity))=H.nonGrowPool.card:=by
  classical
  let test:=fun a:Nat×Nat => decide (rank H.activity a.2 ≤ rank H.activity a.1)
  let rows:=Finset.range H.n
  have same:H.nonGrowPool = rows.sigma (fun t => ((H.pairs t).filter test).toFinset):=by
    ext a
    rcases a with ⟨v,p,z⟩
    simp [nonGrowPool,pairPool,rows,test,and_assoc]
  rw [same,Finset.card_sigma]
  have card (t) (m:t∈rows):((H.pairs t).filter test).toFinset.card =
      bill (H.pairs t) (nongrowth (rank H.activity)):=by
    rw [List.toFinset_card_of_nodup ((H.pairs_nodup (Finset.mem_range.mp m)).filter _),filter_len]
    simp only [test,decide_eq_true_eq]
    rfl
  rw [Finset.sum_congr rfl card]
  have eq:=List.sum_toFinset (fun t=> bill (H.pairs t) (nongrowth (rank H.activity)))
    (List.nodup_range (n:=H.n))
  change bill ((List.range H.n).flatMap H.pairs) _ = _
  rw [bill_flatMap]
  have natRange:(List.range H.n).toFinset=rows:=by ext x; simp [rows]
  rw [natRange] at eq
  exact eq.symm
noncomputable def nonGrowReceipts (H:Trace):Finset H.Receipt:=by
  classical
  exact Finset.univ.filter (fun e => rank H.activity e.target ≤ rank H.activity e.donor)
theorem raw_nongrowth_le (H:Trace) :
    bill H.rawPairs (nongrowth (rank H.activity)) ≤ H.n+H.nonGrowReceipts.card:=by
  classical
  have sub:H.nonGrowPool ⊆ H.dirtyPairs ∪ H.nonGrowReceipts.image Receipt.pairCode:=by
    rintro ⟨v,p,z⟩ m
    obtain ⟨inP,ng⟩:=Finset.mem_filter.mp m
    by_cases d:H.dirtyCode ⟨v,(p,z)⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inP,d⟩)
    · obtain ⟨vH,cap⟩:=H.pool_iff.mp inP
      obtain ⟨e,da,ta,ac⟩:=H.clean_receipt vH cap (fun t lo hi f=> d ⟨t,lo,hi,f⟩)
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨e,by simpa [nonGrowReceipts,da,ta] using ng,by
        simp only [Receipt.pairCode,da,ta,ac]⟩
  rw [raw_nongrowth_exact]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add H.dirty_count Finset.card_image_le))
end Trace
end DequeSplay
end
/- BEGIN source module Splay.NeighborCalendar -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Trace
theorem consecutive_seals (H:Trace) {v p x z t}
    (path:(H.atTime v).Consecutive p z) (vt:v≤ t) (valid:t≤ H.n)
    (early:t≤ p) (px:p< x) (xz:x< z):x∉(H.atTime t).roots:=by
  obtain ⟨pr,zr,_,K,own,outside,interior⟩:=path.interior (H.ordered v (by omega))
  intro xr
  have old:=H.between_cut vt valid early px xz (root_mem pr) (root_mem zr) (root_mem xr)
  have kept:(H.atTime v).Prefix p K:=⟨.nil,by simpa using own⟩
  have hidden:=H.protected_until vt valid early (show p< z by omega) kept (root_mem zr) outside
  exact hidden.hidden (H.ordered t valid) (interior x old px xz) xr
theorem consecutive_successor_mono (H:Trace) {v t c z y}
    (old:(H.atTime v).Consecutive c z) (now:(H.atTime t).Consecutive c y)
    (vt:v≤ t) (valid:t≤ H.n):z≤ y:=by
  obtain ⟨cr,yr,cy,_⟩:=now.interior (H.ordered t valid)
  have tc:=H.live_before_death valid (root_mem cr)
  exact Nat.le_of_not_gt (fun small=> H.consecutive_seals old vt valid tc cy small yr)
structure NeighborMark (H:Trace) where
  donor:Nat
  target:Nat
  date:Nat
  seen:Nat
  seen_le:seen≤ date
  valid:date< H.n
  live:date< donor
  path:(H.atTime seen).Consecutive donor target
  far:(H.op date).Far target
namespace NeighborMark
theorem target_after {H:Trace} (a:H.NeighborMark):a.donor< a.target:=
  (a.path.interior (H.ordered _ (by have:=a.seen_le; have:=a.valid; omega))).2.2.1
theorem global_on_date {H:Trace} (a:H.NeighborMark) :
    (H.atTime (a.date+1)).Global a.target:=
  (H.step _ a.valid).root_after (.inr a.far)
theorem soft_increasing {H:Trace} (a b:H.NeighborMark)
    (rank:a.donor< b.donor) (dates:a.date< b.date) (overlap:b.date< a.donor) :
    a.target≤ b.donor ∨ a.target=b.target:=by
  have da:=a.seen_le
  have db:=b.seen_le
  have va:=a.valid
  have vb:=b.valid
  have bt:=b.target_after
  by_cases late:a.target≤ b.donor
  · exact .inl late
  · right
    rcases Nat.lt_trichotomy a.target b.target with small|same|big
    · rcases Nat.le_total a.seen b.seen with first|first
      · have br:=(b.path.interior (H.ordered _ (by omega))).1
        exact (H.consecutive_seals a.path first (by omega) (by omega) rank (by omega) br).elim
      · have ar:=(a.path.interior (H.ordered _ (by omega))).2.1
        exact (H.consecutive_seals b.path first (by omega) (by omega) (by omega) small ar).elim
    · exact same
    · exact (H.consecutive_seals a.path (by omega:a.seen≤ b.date+1) (by omega) (by omega)
        (by omega) big b.global_on_date.visible).elim
theorem weak_flanking_activity {H:Trace} {K:Nat} (x:H.NeighborMark)
    (a b:Fin (K+2)→ H.NeighborMark)
    (lower:∀i,(a i).target≤ x.target) (upper:∀i,x.target<(b i).target)
    (ranges:∀i,(a i).date<(b i).date ∧ (b i).date< x.date)
    (apart:∀i j,i< j → (b i).date<(a j).date)
    (old:∀i,x.date<(a i).donor ∧ x.date<(b i).donor) :
    K<(H.farTimes x.target).length:=by
  classical
  have valid:=x.valid
  obtain ⟨u,early,birth⟩:=H.exists_birth (by omega:x.date+1≤ H.n) (global_live x.global_on_date)
  have born:=(H.step u (by omega)).born birth
  have bAfter:∀i,u≤(b i).date:=by
    intro i
    apply Nat.le_of_not_gt; intro bad
    have aTime:=ranges i
    have ages:=old i
    have aKey:=(a i).target_after
    have bKey:=(b i).target_after
    have alg:=H.survives_until (by omega:(a i).date+1≤ u) (by omega)
      (global_live (a i).global_on_date) (by omega)
    have blg:=H.survives_until (by omega:(b i).date+1≤ u) (by omega)
      (global_live (b i).global_on_date) (by omega)
    rcases Nat.lt_or_eq_of_le (lower i) with lt|eq
    · exact (H.step u (by omega)).not_between_birth birth alg blg lt (upper i)
    · rw [eq] at alg; exact born.2.1 alg
  have force:∀i:Fin (K+1),∃t,(a i.succ).date≤ t ∧ t≤(b i.succ).date ∧ (H.op t).Far x.target:=by
    intro i
    rcases Nat.lt_or_eq_of_le (lower i.succ) with lt|eq
    · have bOld:=bAfter i.castSucc
      have gap:=apart i.castSucc i.succ (show i.val< i.val+1 from Nat.lt_succ_self _)
      have times:=ranges i.succ
      have ok:=old i.succ
      have aEnd:=(a i.succ).target_after
      have xEnd:=x.target_after
      have xCurrent:=H.survives_until (by omega:u+1≤(a i.succ).date+1) (by omega)
        born.2.2 (by have:=x.live; omega)
      obtain ⟨t,left,right,far⟩:=H.root_switch (by omega:(a i.succ).date+1≤(b i.succ).date+1)
        (by omega:(b i.succ).date+1≤ x.date+1) (by omega) (by omega:x.date+1≤(a i.succ).target)
        lt (upper i.succ) (a i.succ).global_on_date xCurrent
        (b i.succ).global_on_date.visible x.global_on_date.visible
      exact ⟨t,by omega,by omega,far⟩
    · exact ⟨_,Nat.le_refl _,Nat.le_of_lt (ranges i.succ).1,eq ▸ (a i.succ).far⟩
  let hit:=fun i=> Classical.choose (force i)
  have bounds (i:Fin (K+1)):(a i.succ).date≤ hit i ∧ hit i≤(b i.succ).date ∧ (H.op (hit i)).Far x.target:=
    Classical.choose_spec (force i)
  have strictly {i j:Fin (K+1)} (lt:i< j):hit i< hit j:=by
    have h:=apart i.succ j.succ (Fin.succ_lt_succ_iff.mpr lt)
    have:=bounds i; have:=bounds j; omega
  have distinct:(List.ofFn hit).Nodup:=by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [List.getElem_ofFn]
    exact Nat.ne_of_lt (strictly (show (⟨i,by simpa using hi⟩:Fin (K+1))<⟨j,by simpa using hj⟩ from lt))
  have subset:List.ofFn hit ⊆ H.farTimes x.target:=by
    intro t ht
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ht
    have h:=bounds i; have:=ranges i.succ
    exact mem_farTimes.mpr ⟨by omega,h.2.2⟩
  have count:=distinct.length_le_of_subset subset
  rw [List.length_ofFn] at count
  omega
theorem excludes_oscillator {H:Trace} {K:Nat}
    (guard x:H.NeighborMark) (a b:Fin (K+2)→ H.NeighborMark)
    (m:Fin (K+1)→ H.NeighborMark)
    (cap:(H.farTimes x.target).length≤ K)
    (leftRows:∀i,guard.donor<(a i).donor ∧ (a i).donor< x.donor)
    (middleRows:∀j,x.donor<(m j).donor)
    (rightRows:∀i j,(m j).donor<(b i).donor)
    (middleCols:∀j,x.date<(m j).date ∧ (m j).date< guard.date)
    (middleOrder:∀i j,i< j → (m i).date<(m j).date)
    (arms:∀i,(a i).date<(b i).date ∧ (b i).date< x.date)
    (apart:∀i j,i< j→(b i).date<(a j).date):False:=by
  classical
  have clock:=guard.live
  have first:=middleCols 0
  have left:∀i,(a i).target≤ x.target:=by
    intro i
    have lr:=leftRows i
    have ac:=arms i
    rcases (a i).soft_increasing x lr.2 (by omega) (by omega) with low|same
    · exact Nat.le_trans low (Nat.le_of_lt x.target_after)
    · exact Nat.le_of_eq same
  have flanks:∃j,x.target≤(m j).donor:=by
    apply Classical.byContradiction
    intro none
    have names (j):x.target=(m j).target:=by
      have limits:=middleCols j
      have guardBeforeX:=Nat.lt_trans (leftRows 0).1 (leftRows 0).2
      exact (x.soft_increasing (m j) (middleRows j) limits.1 (by omega)).resolve_left
        (fun ok=> none ⟨j,ok⟩)
    let times:=List.ofFn (fun j=>(m j).date)
    have uniq:times.Nodup:=by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj ij
      simp only [times,List.getElem_ofFn]
      exact Nat.ne_of_lt (middleOrder _ _ (show (⟨i,by simpa [times] using hi⟩:Fin (K+1))<
        ⟨j,by simpa [times] using hj⟩ from ij))
    have subset:times⊆H.farTimes x.target:=by
      intro t mbr
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mbr
      exact mem_farTimes.mpr ⟨(m j).valid,(names j) ▸ (m j).far⟩
    have count:=uniq.length_le_of_subset subset
    simp [times] at count; omega
  obtain ⟨j,high⟩:=flanks
  have upper (i):x.target<(b i).target:=by
    have:=rightRows i j; have:=(b i).target_after; omega
  have old (i):x.date<(a i).donor ∧ x.date<(b i).donor:=by
    have:=leftRows i; have:=middleRows j; have:=rightRows i j; omega
  exact Nat.not_lt_of_ge cap (x.weak_flanking_activity a b left upper arms apart old)
end NeighborMark
end Trace
end DequeSplay
end
/- BEGIN source module Splay.AllAgeCases -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Forest
theorem paired_or_left_loses (pre C Z post:Forest) (c z:Nat) :
    (c,z)∈(pre++cons c C (cons z Z post)).links ∨
    ∃q,(q,c)∈(pre++cons c C (cons z Z post)).links:=by
  induction pre using pairOff.induct with
  | case1 => exact .inl (by simp [links])
  | case2 x X => exact .inr ⟨x,by simp [links]⟩
  | case3 x X y Y rest ih =>
    rcases ih with h|⟨q,h⟩
    · exact .inl (by simp [links,h])
    · exact .inr ⟨q,by simp [links,h]⟩
end Forest
namespace Trace
theorem adjacent_pop_outcome (H:Trace) {t c z}
    (valid:t< H.n) (pop:H.op t=.pop t) (adj:(H.atTime t).Consecutive c z) :
    c=t ∨ H.Capture t c z ∨ ∃q,H.Capture t q c:=by
  obtain ⟨pre,C,Z,endList,state⟩:=adj
  have step:=H.step t valid
  rw [pop] at step
  obtain ⟨_,kids,rest,head,_⟩:=step.next_pop
  cases pre with
  | nil =>
    rw [state] at head
    exact .inl (Forest.cons.inj head).1
  | cons q Q pre =>
    have pairs:H.pairs t=(pre++cons c C (cons z Z endList)).links:=by
      simp [pairs,pop,state]
    simpa [Capture,pairs] using (Or.inr (a:=c=t) (paired_or_left_loses pre C Z endList c z))
namespace Receipt
variable {H:Trace}
def residentAt (e:H.Receipt) (t:Nat):Prop:=
  e.donor< t ∧ t≤ H.n ∧ ∀s,e.donor< s → s< t →
    ¬(H.op s).Far e.target ∧ ∀q,¬H.Capture s q e.target
theorem edge_through (e:H.Receipt) {t:Nat} (started:e.acquire< t) (held:t≤ e.donor) :
    (e.donor,e.target)∈(H.atTime t).edges:=by
  have before:=e.before
  have valid:=e.valid
  have date:=e.tagOnCapture.1
  have no:=e.tagOnRelease.2.2
  have first:=(H.capture_installs (by omega) e.pair).2
  exact interval_induction (P:=fun u=>(e.donor,e.target)∈(H.atTime u).edges)
    (by omega:e.acquire+1≤ t) first (fun u lo hi eg=>
      (H.step u (by omega)).keep_edge eg (by omega)
        (fun hit=> no _ (by omega) (by omega) (.inr hit)))
theorem hidden_while_held (e:H.Receipt) {t} (early:e.acquire< t) (late:t≤ e.donor) :
    e.target∉(H.atTime t).roots:=by
  obtain ⟨C,own,m⟩:=edge_owner (e.edge_through early late)
  apply root_not_below (H.ordered t (by have:=e.valid; omega)) own (root_mem m)
theorem next_acquisition (a b:H.Receipt) (target:a.target=b.target) (lt:a.donor< b.donor) :
    a.donor< b.acquire:=by
  have av:=a.valid
  have bv:=b.valid
  have earlyA:=a.before
  have earlyB:=b.before
  have atA:=((H.capture_path a.pair).interior (H.ordered _ (by omega))).2.1
  have atB:=((H.capture_path b.pair).interior (H.ordered _ (by omega))).2.1
  rcases Nat.lt_trichotomy a.acquire b.acquire with ab|eq|ba
  · exact Nat.lt_of_not_ge (fun overlap=> a.hidden_while_held ab overlap (target ▸ atB))
  · have pairB:H.Capture a.acquire b.donor a.target:=by simpa [eq,target] using b.pair
    have same:=H.capture_donor_unique (by omega) a.pair pairB
    omega
  · exact (b.hidden_while_held ba (by omega) (target ▸ atA)).elim
theorem donor_at_cut (a b:H.Receipt) {cut} (target:a.target=b.target)
    (al:a.acquire≤ cut) (ar:cut≤ a.donor) (bl:b.acquire≤ cut) (br:cut≤ b.donor) :
    a.donor=b.donor:=by
  rcases Nat.lt_trichotomy a.donor b.donor with lt|eq|lt
  · have:=a.next_acquisition b target lt; omega
  · exact eq
  · have:=b.next_acquisition a target.symm lt; omega
theorem resident_before (e:H.Receipt) {s t:Nat} (r:e.residentAt t)
    (old:e.donor< s) (st:s≤ t):e.residentAt s:=by
  obtain ⟨_,val,no⟩:=r
  exact ⟨old,by omega,fun u lo hi=> no u lo (by omega)⟩
theorem resident_back_to_root (e:H.Receipt) {s t:Nat} (r:e.residentAt t)
    (st:s≤ t) (a:e.acquire< s) (root:e.target∈(H.atTime s).roots) :
    e.residentAt s:=by
  exact e.resident_before r (Nat.lt_of_not_ge (fun hold=> e.hidden_while_held a hold root)) st
theorem resident_donor_unique (a b:H.Receipt) {t}
    (target:a.target=b.target) (ar:a.residentAt t) (br:b.residentAt t) :
    a.donor=b.donor:=by
  have small (x y:H.Receipt) (same:x.target=y.target) (r:x.residentAt t)
      (before:y.donor< t):¬x.donor< y.donor:=by
    intro lt
    have when:=x.next_acquisition y same lt
    have yA:=y.before
    exact (r.2.2 y.acquire when (by omega)).2 y.donor (by simpa [same] using y.pair)
  have:=small a b target ar br.1
  have:=small b a target.symm br ar.1
  omega
theorem first_cut_donor_unique (a b:H.Receipt) {u v t:Nat}
    (target:a.target=b.target) (ar:a.residentAt u) (br:b.residentAt v)
    (au:t≤ u) (bv:t≤ v) (ao:a.acquire< t) (bo:b.acquire< t)
    (root:a.target∈(H.atTime t).roots):a.donor=b.donor:=
  a.resident_donor_unique b target (a.resident_back_to_root ar au ao root)
    (b.resident_back_to_root br bv bo (target ▸ root))
theorem capture_order_same_donor (a b:H.Receipt) (owner:a.donor=b.donor)
    (keys:a.target< b.target):a.acquire< b.acquire:=by
  have va:=a.valid; have vb:=b.valid
  have beforeA:=a.before; have beforeB:=b.before
  have above:=a.target_after
  have visible:=((H.capture_path a.pair).interior (H.ordered _ (by omega))).2.1
  exact Nat.lt_of_not_ge (fun bad=> H.capture_seals b.pair bad (by omega) (by omega)
    (by omega) keys visible)
theorem resident_tag (e:H.Receipt) {t} (res:e.residentAt t)
    (live:e.target∈(H.atTime t).labels):H.Tag t e.target e.date:=by
  have val:=res.2.1
  have stop:=H.live_before_death val live
  have lo:=e.tagOnRelease.1
  have past:=e.tagOnRelease.2.2
  refine ⟨by have:=res.1; omega,e.tagOnRelease.2.1,?_⟩
  intro s fs st event
  by_cases old:s≤ e.donor
  · exact past _ fs (by omega) event
  · rcases event with born|far
    · have atS:=H.survives_until (by omega:e.donor+1≤ s) (by omega)
        (root_mem e.released) (by omega)
      exact ((H.step s (by omega)).born (Or.inl born)).2.1 atS
    · exact (res.2.2 s (by omega) st).1 far
theorem same_pair (a b:H.Receipt) (owner:a.donor=b.donor) (name:a.target=b.target):a=b:=by
  have va:=a.valid; have vb:=b.valid
  have ba:=a.before; have bb:=b.before
  have ar:=((H.capture_path a.pair).interior (H.ordered _ (by omega))).2.1
  have br:=((H.capture_path b.pair).interior (H.ordered _ (by omega))).2.1
  have same:a.acquire=b.acquire:=by
    rcases Nat.lt_trichotomy a.acquire b.acquire with lt|eq|lt
    · exact (a.hidden_while_held lt (by omega) (name ▸ br)).elim
    · exact eq
    · exact (b.hidden_while_held lt (by omega) (name ▸ ar)).elim
  have tag:=H.tag_unique a.tagOnCapture (show H.Tag a.acquire a.target b.date by
    simpa [same,name] using b.tagOnCapture)
  cases a; cases b
  simp_all
end Receipt
structure ResidentObservation (H:Trace) where
  left:H.Receipt
  right:H.Receipt
  sameDonor:left.donor=right.donor
  row:Nat
  leftLive:left.residentAt row
  rightLive:right.residentAt row
  pop:H.op row=.pop row
  adjacent:(H.atTime row).Consecutive left.target right.target
namespace ResidentObservation
variable {H:Trace}
theorem ordered (a:H.ResidentObservation):a.left.target< a.right.target:=
  (a.adjacent.interior (H.ordered _ a.leftLive.2.1)).2.2.1
theorem captures_ordered (a:H.ResidentObservation):a.left.acquire< a.right.acquire:=
  a.left.capture_order_same_donor a.right a.sameDonor a.ordered
theorem observed_tag (a:H.ResidentObservation):H.Tag a.row a.right.target a.right.date:=
  a.right.resident_tag a.rightLive (root_mem (a.adjacent.interior
    (H.ordered _ a.leftLive.2.1)).2.1)
theorem row_lt_bound (a:H.ResidentObservation):a.row< H.n:=by
  have bound:=a.leftLive.2.1
  have root:=(a.adjacent.interior (H.ordered _ bound)).1
  have after:=H.live_before_death bound (root_mem root)
  have death:=(H.exact_death bound (root_mem root)).1
  omega
theorem unpaired_exit (a:H.ResidentObservation)
    (unpaired:¬H.Capture a.row a.left.target a.right.target) :
    a.left.target=a.row ∨ ∃q,H.Capture a.row q a.left.target:=by
  rcases H.adjacent_pop_outcome a.row_lt_bound a.pop a.adjacent with h|h|h
  · exact .inl h
  · exact (unpaired h).elim
  · exact .inr h
theorem no_later_unpaired (a b:H.ResidentObservation)
    (same:a.left=b.left) (later:a.row< b.row)
    (unpaired:¬H.Capture a.row a.left.target a.right.target):False:=by
  have own:=a.leftLive.1
  have leftB:a.left.residentAt b.row:=same ▸ b.leftLive
  rcases a.unpaired_exit unpaired with death|⟨q,lost⟩
  · have br:=(b.adjacent.interior (H.ordered _ b.leftLive.2.1)).1
    have life:=H.live_before_death b.leftLive.2.1 (root_mem br)
    rw [←same,death] at life
    omega
  · exact ((leftB.2.2 a.row own later).2 q) lost
theorem unique_row (a b:H.ResidentObservation)
    (left:a.left=b.left) (right:a.right=b.right):a.row=b.row:=by
  have cannot (u v:H.ResidentObservation) (l:u.left=v.left) (r:u.right=v.right)
      (later:u.row< v.row):False:=by
    by_cases paired:H.Capture u.row u.left.target u.right.target
    · have alive:u.right.residentAt v.row:=r ▸ v.rightLive
      exact (alive.2.2 u.row u.rightLive.1 later).2 _ paired
    · exact u.no_later_unpaired v l later paired
  exact Nat.le_antisymm (Nat.le_of_not_gt (cannot b a left.symm right.symm))
    (Nat.le_of_not_gt (cannot a b left right))
theorem extent {a b:H.ResidentObservation} (left:a.left=b.left)
    (right:a.right=b.right) (row:a.row=b.row):a=b:=by
  cases a; cases b; simp_all
theorem keys_determine (a b:H.ResidentObservation)
    (p:a.left.donor=b.left.donor) (c:a.left.target=b.left.target)
    (z:a.right.target=b.right.target):a=b:=by
  have l:=a.left.same_pair b.left p c
  have r:=a.right.same_pair b.right (a.sameDonor.symm.trans (p.trans b.sameDonor)) z
  exact extent l r (a.unique_row b l r)
theorem root_and_row_unique (a b:H.ResidentObservation)
    (name:a.left.target=b.left.target) (eq:a.row=b.row):a=b:=by
  have resident:b.left.residentAt a.row:=eq ▸ b.leftLive
  have donor:=a.left.resident_donor_unique b.left name a.leftLive resident
  have between:(H.atTime a.row).Consecutive a.left.target b.right.target:=by
    rw [eq,name]; exact b.adjacent
  have m:=H.consecutive_successor_mono a.adjacent between (Nat.le_refl _) a.leftLive.2.1
  have n:=H.consecutive_successor_mono between a.adjacent (Nat.le_refl _) a.leftLive.2.1
  exact a.keys_determine b donor name (Nat.le_antisymm m n)
theorem unpaired_cut_injective (a b:H.ResidentObservation) {cut}
    (name:a.left.target=b.left.target)
    (ac:a.left.acquire≤ cut) (ap:cut≤ a.left.donor)
    (bc:b.left.acquire≤ cut) (bp:cut≤ b.left.donor)
    (unA:¬H.Capture a.row a.left.target a.right.target)
    (unB:¬H.Capture b.row b.left.target b.right.target):a=b:=by
  have owner:=a.left.donor_at_cut b.left name ac ap bc bp
  have l:=a.left.same_pair b.left owner name
  have ab:a.row≤ b.row:=Nat.le_of_not_gt (fun lt=> b.no_later_unpaired a l.symm lt unB)
  have ba:b.row≤ a.row:=Nat.le_of_not_gt (fun lt=> a.no_later_unpaired b l lt unA)
  exact a.root_and_row_unique b name (Nat.le_antisymm ab ba)
theorem paired_recapture_unique (a b:H.ResidentObservation) (ea eb:H.Receipt)
    (aC:ea.donor=a.left.target) (aZ:ea.target=a.right.target)
    (atA:ea.acquire=a.row) (bC:eb.donor=b.left.target)
    (bZ:eb.target=b.right.target) (atB:eb.acquire=b.row)
    (c:a.left.target=b.left.target) (z:a.right.target=b.right.target):a=b:=by
  have same:=ea.same_pair eb (aC.trans (c.trans bC.symm)) (aZ.trans (z.trans bZ.symm))
  have dates:=congrArg Receipt.acquire same
  exact a.root_and_row_unique b c (atA.symm.trans (dates.trans atB))
end ResidentObservation
end Trace
end DequeSplay
end
/- BEGIN source module Audits.SoftPattern -/
section
variable {α β γ:Type _}
namespace DequeSoft
open DequeMatrix DequeOscMatrix
structure Witness (k b:Nat) {α:Type} (row col:α→ Nat) where
  guard:α
  center:α
  p:Fin k→α
  q:Fin k→α
  mid:Fin b→α
  guardRow:row guard< row center
  leftRows:∀i,row guard< row (p i) ∧ row (p i)< row center
  middleRows:∀i,row center< row (mid i)
  rightRows:∀i j,row (mid j)< row (q i)
  middleCols:∀i,col center< col (mid i) ∧ col (mid i)< col guard
  middleOrder:∀i j,i< j→ col (mid i)< col (mid j)
  arms:∀i,col (p i)< col (q i) ∧ col (q i)< col center
  order:∀i j,i< j→ col (q i)< col (p j)
def Avoids (k b:Nat) (m:Matrix) (r c:Nat):Prop:=
  Witness k b (fun z:Mark m r c=> z.row) (fun z=> z.col) → False
def Witness.map {k b:Nat} {α β:Type} {r c:α→ Nat} {r' c':β→ Nat}
    (W:Witness k b r c) (f:α→β)
    (rows:∀x y,r x< r y→ r' (f x)< r' (f y))
    (cols:∀x y,c x< c y→ c' (f x)< c' (f y)):Witness k b r' c' where
  guard:=f W.guard
  center:=f W.center
  p:=fun i=> f (W.p i)
  q:=fun i=> f (W.q i)
  mid:=fun i=> f (W.mid i)
  guardRow:=rows _ _ W.guardRow
  leftRows i:=⟨rows _ _ (W.leftRows i).1,rows _ _ (W.leftRows i).2⟩
  middleRows i:=rows _ _ (W.middleRows i)
  rightRows i j:=rows _ _ (W.rightRows i j)
  middleCols i:=⟨cols _ _ (W.middleCols i).1,cols _ _ (W.middleCols i).2⟩
  middleOrder i j lt:=cols _ _ (W.middleOrder i j lt)
  arms i:=⟨cols _ _ (W.arms i).1,cols _ _ (W.arms i).2⟩
  order i j lt:=cols _ _ (W.order i j lt)
end DequeSoft
namespace DequeSoft
open DequeMatrix DequeOscMatrix
theorem reflects {k b r c s t} {m a:Matrix} (h:Avoids k b m r c)
    (f:Mark a s t→ Mark m r c)
    (rows:∀x y,x.row< y.row→(f x).row<(f y).row)
    (cols:∀x y,x.col< y.col→(f x).col<(f y).col) :
    Avoids k b a s t:=fun W=> h (W.map f rows cols)
theorem diagonal_avoids {k b r c t} {m:Matrix} (bp:0< b) (h:Avoids k b m r c) :
    Avoids k b (diagonal m r c) (t*r) (t*c):=by
  intro W
  let M:=Mark (diagonal m r c) (t*r) (t*c)
  have hr:0< r:=by have:=W.guard.rowBound;by_cases z:r=0 <;> simp_all <;> omega
  have hc:0< c:=by have:=W.guard.colBound;by_cases z:c=0 <;> simp_all <;> omega
  have equal (z:M):z.row/r=z.col/c:=of_decide_eq_true (Bool.and_eq_true_iff.mp z.hit).1
  let Block (z:M):=z.row/r=W.guard.row/r
  have inside (z:M) (early:W.guard.row≤ z.row) (left:z.col≤ W.guard.col):Block z:=by
    have x:=Nat.div_le_div_right (c:=r) early
    have y:=Nat.div_le_div_right (c:=c) left
    rw [←equal z,←equal W.guard] at y
    exact Nat.le_antisymm y x
  let zero:Fin b:=⟨0,bp⟩
  have mc:=W.middleCols zero
  have gr:=W.guardRow
  let G:Witness k b (fun z:Subtype Block=> z.val.row) (fun z=> z.val.col):={
    guard:=⟨W.guard,rfl⟩
    center:=⟨W.center,inside _ (by omega) (by omega)⟩
    p:=fun i=>⟨W.p i,inside _ (Nat.le_of_lt (W.leftRows i).1) (by have:=W.arms i; omega)⟩
    q:=fun i=>⟨W.q i,inside _ (by have:=W.middleRows zero;have:=W.rightRows i zero;omega)
      (by have:=W.arms i;omega)⟩
    mid:=fun i=>⟨W.mid i,inside _ (by have:=W.middleRows i;omega) (Nat.le_of_lt (W.middleCols i).2)⟩
    guardRow:=W.guardRow
    leftRows:=W.leftRows
    middleRows:=W.middleRows
    rightRows:=W.rightRows
    middleCols:=W.middleCols
    middleOrder:=W.middleOrder
    arms:=W.arms
    order:=W.order }
  let f:Subtype Block→ Mark m r c:=fun z=>
    ⟨z.val.row%r,z.val.col%c,Nat.mod_lt _ hr,Nat.mod_lt _ hc,(Bool.and_eq_true_iff.mp z.val.hit).2⟩
  apply h (G.map f _ _)
  · intro x y lt
    have same:x.val.row/r=y.val.row/r:=x.property.trans y.property.symm
    have a:=Nat.div_add_mod x.val.row r
    have d:=Nat.div_add_mod y.val.row r
    rw [same] at a
    change x.val.row%r< y.val.row%r
    omega
  · intro x y lt
    have same:x.val.row/r=y.val.row/r:=x.property.trans y.property.symm
    rw [equal x.val,equal y.val] at same
    have a:=Nat.div_add_mod x.val.col c
    have d:=Nat.div_add_mod y.val.col c
    rw [same] at a
    change x.val.col%c< y.val.col%c
    omega
end DequeSoft
end
/- BEGIN source module Audits.SoftShared -/
section
variable {α β γ:Type _}
namespace DequeSoft
open DequeMatrix DequeOscMatrix DequeOscFinite
open DequeOscFinite.Field
abbrev SoftField (k b:Nat):=
  DequeOscFinite.Field (2*k) (fun _=> DequeSoft.Avoids k b)
private theorem forbidden {k b} (F:SoftField k b)
    (H A:Mark F.m F.r F.c) (pre:H.row< A.row)
    (low high:List Nat) (rows:List Nat)
    (lowOrd:low.Pairwise (·<·)) (highOrd:high.Pairwise (·<·))
    (nl:2*k≤ low.length) (nh:b≤ high.length)
    (lows:∀v∈low,v< A.col ∧
      (∃u:Mark F.m F.r F.c,u.col=v ∧ H.row< u.row ∧ u.row< A.row) ∧
      ∃w:Mark F.m F.r F.c,w.col=v ∧ ∀t∈rows,t< w.row)
    (highs:∀v∈high,A.col< v ∧ v< H.col ∧
      ∃u:Mark F.m F.r F.c,u.col=v ∧ u.row∈rows ∧ A.row< u.row):False:=by
  classical
  let l (i:Fin k):=low[2*i.val]'(by have:=i.isLt;omega)
  let r (i:Fin k):=low[2*i.val+1]'(by have:=i.isLt;omega)
  let d (i:Fin b):=high[i.val]'(by have:=i.isLt;omega)
  have lm (i):l i∈low:=List.getElem_mem _
  have rm (i):r i∈low:=List.getElem_mem _
  have dm (i):d i∈high:=List.getElem_mem _
  let p (i:Fin k):=Classical.choose (lows (l i) (lm i)).2.1
  let q (i:Fin k):=Classical.choose (lows (r i) (rm i)).2.2
  let mid (i:Fin b):=Classical.choose (highs (d i) (dm i)).2.2
  have lp (i:Fin k):=Classical.choose_spec (lows (l i) (lm i)).2.1
  have rq (i:Fin k):=Classical.choose_spec (lows (r i) (rm i)).2.2
  have mg (i:Fin b):=Classical.choose_spec (highs (d i) (dm i)).2.2
  apply F.excludes
  exact {
    guard:=H,center:=A,p:=p,q:=q,mid:=mid,guardRow:=pre
    leftRows:=fun i=>(lp i).2
    middleRows:=fun i=>(mg i).2.2
    rightRows:=fun i j=>(rq i).2 _ (mg j).2.1
    middleCols:=fun i=> by
       change A.col<(mid i).col ∧ (mid i).col< H.col
       rw [(mg i).1]
       exact ⟨(highs _ (dm i)).1,(highs _ (dm i)).2.1⟩
    middleOrder:=fun i j lt=> by
       change (mid i).col<(mid j).col
       rw [(mg i).1,(mg j).1]
       exact highOrd.rel_getElem_of_lt _ _ lt
    arms:=fun i=> by
       change (p i).col<(q i).col ∧ (q i).col< A.col
       rw [(lp i).1,(rq i).1]
       exact ⟨lowOrd.rel_getElem_of_lt _ _ (by omega),(lows _ (rm i)).1⟩
    order:=fun i j lt=> by
       change (q i).col<(p j).col
       rw [(rq i).1,(lp j).1]
       exact lowOrd.rel_getElem_of_lt _ _ (by have:i.val< j.val:=lt;omega) }
theorem shared {k b} (F:SoftField k b) (small:b≤ k):F.Shared:=by
  intro rows cols ndR ordC common future
  obtain ⟨H,hrows,hcols⟩:=common
  let old:=fun u x=> rows.any (fun t=> decide (t< u) && F.m t x)
  let later:=fun u x=> rows.any (fun t=> decide (u< t) && F.m t x)
  have old_iff (u x:Nat):old u x ↔ ∃t∈rows,t< u ∧ F.m t x:=by simp [old,List.any_eq_true]
  have later_iff (u x:Nat):later u x ↔ ∃t∈rows,u< t ∧ F.m t x:=by simp [later,List.any_eq_true]
  let lower:=fun u x=> cols.filter (fun a=> old u a && decide (a< x))
  let rich:=fun u x=> decide (2*k≤(lower u x).length)
  let major:=fun u x=> F.m u x && rich u x
  let minor:=fun u x=> F.m u x && !rich u x
  have cover:=hit_split rows cols F.m major minor (by intro u _ v _ h; cases a:rich u v <;> simp [a,h,major,minor])
  let last:=fun u x=> F.m u x && !later u x
  let active:=fun u x=> major u x && later u x
  have split:=hit_split rows cols major last active (by
    intro u _ v _ m
    have actual:=(Bool.and_eq_true_iff.mp m).1
    cases h:later u v <;> simp [last,active,m,actual,h])
  have lastCost:hits rows cols last≤ cols.length:=by
    apply singletons _ _ ndR
    intro x _ u hu v hv t z
    have rule (a b:Nat) (hb:b∈rows) (ab:a< b) (oldH:last b x):¬last a x:=by
      have found:=(later_iff a x).2 ⟨b,hb,ab,(Bool.and_eq_true_iff.mp oldH).1⟩
      simp [last,found]
    rcases Nat.lt_trichotomy u v with lt|eq|gt
    · exact False.elim (rule u v hv lt z t)
    · exact eq
    · exact False.elim (rule v u hu gt t z)
  have perRow (u:Nat) (hu:u∈rows):(cols.filter (active u)).length≤ b:=by
    let xs:=cols.filter (active u)
    have sorted:xs.Pairwise (·<·):=List.Pairwise.filter _ ordC
    apply Nat.le_of_not_gt
    intro long
    cases eq:xs with
    | nil => change b< xs.length at long; rw [eq] at long; simp at long
    | cons a big =>
      have included (v:Nat) (hm:v∈a::big):v∈cols ∧ F.m u v ∧ rich u v ∧ later u v:=by
        rw [←eq] at hm
        obtain ⟨inside,yes⟩:=List.mem_filter.mp (show v∈cols.filter (active u) from hm)
        obtain ⟨ma,la⟩:=Bool.and_eq_true_iff.mp yes
        obtain ⟨mark,ri⟩:=Bool.and_eq_true_iff.mp ma
        exact ⟨inside,mark,ri,la⟩
      obtain ⟨_ha,ma,ri,_⟩:=included a List.mem_cons_self
      rw [eq] at sorted
      obtain ⟨first,tail⟩:=List.pairwise_cons.mp sorted
      have nb:b≤ big.length:=by change b< xs.length at long;rw [eq] at long;simp at long;omega
      let A:=F.mark u a ma
      apply forbidden F H A (hrows u hu) (lower u a) big rows (List.Pairwise.filter _ ordC) tail
        (of_decide_eq_true ri) nb
      · intro v m
        obtain ⟨bound,test⟩:=List.mem_filter.mp m
        obtain ⟨pr,less⟩:=Bool.and_eq_true_iff.mp test
        obtain ⟨w,hw,wu,mw⟩:=(old_iff u v).1 pr
        exact ⟨of_decide_eq_true less,⟨F.mark w v mw,rfl,hrows w hw,wu⟩,future v bound⟩
      · intro v m
        obtain ⟨bound,_,_,la⟩:=included v (List.mem_cons_of_mem _ m)
        obtain ⟨w,hw,uw,mw⟩:=(later_iff u v).1 la
        exact ⟨first _ m,hcols _ bound,⟨F.mark w v mw,rfl,hw,uw⟩⟩
  have firstCost:hits rows cols major≤ b*rows.length+cols.length:=by
    have activeCost:hits rows cols active≤ b*rows.length:=
      Nat.le_trans (sum_le rows _ _ perRow) (Nat.le_of_eq (sum_const _ _))
    omega
  let newHit:=fun u x=> F.m u x && !old u x
  let repeated:=fun u x=> old u x && !rich u x
  have pieces:=hit_split rows cols minor newHit repeated (by
    intro u _ x _ m; obtain ⟨t,hm⟩:=Bool.and_eq_true_iff.mp m
    cases o:old u x <;> simp_all [newHit,repeated])
  have initial:hits rows cols newHit≤ cols.length:=by
    apply singletons _ _ ndR
    intro x _ u hu v hv t z
    have rule (a b:Nat) (ha:a∈rows) (ear:a< b) (oldH:newHit a x):¬newHit b x:=by
      have oldB:=(old_iff b x).2 ⟨a,ha,ear,(Bool.and_eq_true_iff.mp oldH).1⟩
      simp [newHit,oldB]
    rcases Nat.lt_trichotomy u v with lt | eq | gt
    · exact False.elim (rule u v hu lt t z)
    · exact eq
    · exact False.elim (rule v u hv gt z t)
  have limited (u:Nat) (_:u∈rows):(cols.filter (repeated u)).length≤2*k:=by
    let xs:=cols.filter (repeated u)
    apply Nat.le_of_not_gt
    intro long
    have hx:xs[2*k]∈xs:=List.getElem_mem long
    have casesX (x:Nat) (mem:x∈xs):x∈cols ∧ old u x ∧ ¬rich u x:=by
      obtain ⟨h,a⟩:=List.mem_filter.mp mem
      have item:=Bool.and_eq_true_iff.mp (show (old u x && !(rich u x))=true from a)
      exact ⟨h,item.1,by simpa using item.2⟩
    have low:=prefix_count xs cols (List.Pairwise.filter _ ordC) (2*k) long (old u)
      (fun x h=>⟨(casesX x h).1,(casesX x h).2.1⟩)
    exact (casesX _ hx).2.2 (decide_eq_true low)
  have repCost:hits rows cols repeated≤(2*k)*rows.length:=
    Nat.le_trans (sum_le rows _ _ limited) (Nat.le_of_eq (sum_const _ _))
  change hits rows cols F.m≤_
  have size:b*rows.length≤ k*rows.length:=Nat.mul_le_mul_right _ small
  simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul] at cover repCost firstCost size ⊢
  omega
end DequeSoft
end
/- BEGIN source module Audits.SoftSquare -/
section
variable {α β γ:Type _}
namespace DequeSoft
open DequeMatrix DequeOscMatrix DequeOscFinite
def rule (k b:Nat) (bp:0< b):OrderedRule where
  allows:=DequeSoft.Avoids k b
  zero:=by intro r c p;have:=p.guard.hit; contradiction
  pull:=fun h f rows cols=> reflects h f rows cols
  copies:=fun h _=> diagonal_avoids bp h
private def clipped (m:Matrix) (r c:Nat):Matrix:=
  fun u v=> decide (u< r ∧ v< c) && m u v
private def field {k b r c} {m:Matrix} (h:DequeSoft.Avoids k b m r c):SoftField k b where
  m:=clipped m r c
  r:=r
  c:=c
  valid:=fun _ _ p=> of_decide_eq_true (Bool.and_eq_true_iff.mp p).1
  excludes:=by
    let f:Mark (clipped m r c) r c→ Mark m r c:=fun z=>
      ⟨z.row,z.col,z.rowBound,z.colBound,(Bool.and_eq_true_iff.mp z.hit).2⟩
    exact reflects h f (fun _ _ lt=> lt) (fun _ _ lt=> lt)
private theorem literal {k b r c} {m:Matrix} (h:DequeSoft.Avoids k b m r c) :
    (field h).count (List.range r) (List.range c)=mass m r c:=by
  unfold Field.count
  have rows (i:Nat) (hi:i∈List.range r) :
      ((List.range c).filter ((field h).m i)).length=rowSum m i c:=by
    rw [count_filter]
    unfold total rowSum
    rw [range_sum]
    apply sum_eq_on
    intro j hj
    simp [field,clipped,bit,List.mem_range.mp hi,hj]
  unfold total
  rw [List.map_congr_left rows]
  exact range_sum _ _
theorem finite_rect {k b r c} {m:Matrix} (bp:0< b) (small:b≤ k)
    (B d:Nat) (Bpos:0< B) (size:r≤ B^d) (h:DequeSoft.Avoids k b m r c) :
    mass m r c≤4*(d+1)^2*((2*k)*r+(B*B)*c):=by
  rw [←literal h]
  exact finite_field (field h) (shared _ small) B d (by omega) Bpos size
def coefficient:Nat:=2*(4*H*(1+(2*H+1)*16))
theorem soft_rectangle {k b r c} {m:Matrix} (bp:0< b) (small:b≤ k)
    (h:DequeSoft.Avoids k b m r c) :
    mass m r c≤ coefficient*(k*max r c):=by
  let p:=2*k
  let B:=arity p
  let g:=B*B
  let A:=rule k b bp
  have pp:0< p:=by dsimp [p];omega
  have lb:2≤ B:=arity_lower _
  have gp:0< g:=Nat.mul_pos (by omega) (by omega)
  have test (u v:Nat) (cap:u≤ B^50) :
      A.limit u v≤ H*(p*u+g*v):=by
    have present:=A.valid u v
    have base:=finite_rect bp small B 50 (by omega) cap present
    exact Nat.le_trans base (Nat.mul_le_mul_right _ (by decide:4*(50+1)^2≤ H))
  have rowTest (v:Nat) (_hv:v≤ sampleSize H p) :
      A.limit (stripSize H p g) v≤ H*(p*stripSize H p g+g*v):=
    test _ _ (sized p).1
  have colTest (u:Nat) (hu:u≤ sampleSize H g) :
      A.limit u (stripSize H p g)≤ H*(p*u+g*stripSize H p g):=
    test _ _ (Nat.le_trans hu (sized p).2)
  have ext:=extremal_bootstrap A.extremal H p g pp gp rowTest colTest r c
  have first:=Nat.le_trans (A.bound _ _ _ h) ext
  have row:=Nat.mul_le_mul_left p (Nat.le_max_left r c)
  have col:=Nat.mul_le_mul (Nat.mul_le_mul_left (2*H+1) (square_arity p pp)) (Nat.le_max_right r c)
  have hi:=Nat.le_trans first (Nat.mul_le_mul_left (4*H) (Nat.add_le_add row col))
  have eq:4*H*(p*max r c+(2*H+1)*(16*p)*max r c)=coefficient*(k*max r c):=by
    unfold coefficient
    have add:p*max r c+(2*H+1)*(16*p)*max r c=(1+(2*H+1)*16)*(p*max r c):=by
      rw [Nat.add_mul 1 ((2*H+1)*16) (p*max r c),Nat.one_mul];ac_rfl
    rw [add]
    dsimp [p]
    ac_rfl
  exact Nat.le_trans hi (Nat.le_of_eq eq)
end DequeSoft
end
/- BEGIN source module Splay.NeighborMatrix -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open DequeMatrix DequeOscMatrix DequeSoft
noncomputable def neighborMatrix (H:DequeSplay.Trace) (K:Nat)
    (rowIndex colIndex:Nat→ Nat):Matrix:=by
  classical exact fun i j=> decide (∃e:H.NeighborMark,rowIndex e.donor=i ∧
    colIndex e.date=j ∧ (H.farTimes e.target).length≤ K)
theorem neighborMatrix_avoids (H:DequeSplay.Trace) (K r c:Nat)
    (rowIndex colIndex:Nat→ Nat)
    (rows:∀{x y},rowIndex x< rowIndex y→ x< y)
    (cols:∀{x y},colIndex x< colIndex y→ x< y) :
    Avoids (K+2) (K+1) (H.neighborMatrix K rowIndex colIndex) r c:=by
  classical
  let M:=Mark (H.neighborMatrix K rowIndex colIndex) r c
  have obtainHit (a:M):∃e:H.NeighborMark,rowIndex e.donor=a.row ∧
      colIndex e.date=a.col ∧ (H.farTimes e.target).length≤ K:=by
    simpa [neighborMatrix] using a.hit
  let read (a:M):=Classical.choose (obtainHit a)
  have spec (a:M):rowIndex (read a).donor=a.row ∧ colIndex (read a).date=a.col ∧
      (H.farTimes (read a).target).length≤ K:=Classical.choose_spec (obtainHit a)
  intro W
  let Q:=W.map read (r':=NeighborMark.donor) (c':=NeighborMark.date)
    (fun a b h=> rows (by simpa [(spec a).1,(spec b).1] using h))
    (fun a b h=> cols (by simpa [(spec a).2.1,(spec b).2.1] using h))
  exact NeighborMark.excludes_oscillator Q.guard Q.center Q.p Q.q Q.mid
    (spec W.center).2.2 Q.leftRows Q.middleRows Q.rightRows Q.middleCols Q.middleOrder Q.arms Q.order
theorem neighborMatrix_budget (H:DequeSplay.Trace) (K r c:Nat)
    (rowIndex colIndex:Nat→ Nat)
    (rows:∀{x y},rowIndex x< rowIndex y→ x< y)
    (cols:∀{x y},colIndex x< colIndex y→ x< y) :
    mass (H.neighborMatrix K rowIndex colIndex) r c ≤
      DequeSoft.coefficient*((K+2)*max r c):=
  DequeSoft.soft_rectangle (by omega) (by omega)
    (H.neighborMatrix_avoids K r c rowIndex colIndex rows cols)
end DequeSplay.Trace
end
/- BEGIN source module Splay.ReceiptSites -/
section
variable {α β γ:Type _}
namespace DequeSplay
open DequeMatrix DequeHorizontal
namespace ReceiptGrid
def support (m:Matrix) (r c:Nat):Finset (Nat × Nat):=
  ((Finset.range r) ×ˢ (Finset.range c)).filter (fun p => m p.1 p.2)
theorem nat_sum (f:Nat → Nat) (n:Nat):(∑ i ∈ Finset.range n,f i) = DequeMatrix.sum n f:=by
  induction n with
  | zero => simp [DequeMatrix.sum]
  | succ n ih => rw [Finset.sum_range_succ,ih]; rfl
theorem support_size (m:Matrix) (r c:Nat):(support m r c).card = mass m r c:=by
  rw [support,Finset.card_filter,Finset.sum_product,nat_sum]
  apply sum_eq_on
  intro i _
  exact nat_sum (fun j => if m i j then 1 else 0) c
theorem encode (sites:Finset (Nat × Nat)) (rank:Nat → Nat) (m:Matrix) (r c:Nat)
    (allowed:∀ p ∈ sites,rank p.1 < r ∧ p.2 < c ∧ m (rank p.1) p.2 = true)
    (inj:∀ p ∈ sites,∀ q ∈ sites,rank p.1 = rank q.1 → p.1 = q.1) :
    sites.card ≤ mass m r c:=by
  rw [←support_size]
  apply Finset.card_le_card_of_injOn (fun (p:Nat×Nat) => (rank p.1,p.2))
  · intro p mem
    obtain ⟨row,col,hit⟩:=allowed p mem
    simpa [support,row,col] using hit
  · intro p mp q mq eq
    have h₁:rank p.1 = rank q.1:=congrArg (fun v:Nat × Nat => v.1) eq
    have h₂:=congrArg (Prod.snd (β:=Nat) (α:=Nat)) eq
    exact Prod.ext (inj p mp q mq h₁) h₂
end ReceiptGrid
namespace Trace
namespace Receipt
variable {H:Trace}
theorem equal_of_acquire (a b:H.Receipt) (donor:a.donor = b.donor)
    (eq:a.acquire = b.acquire):a=b:=by
  apply a.same_pair b donor
  rcases Nat.lt_trichotomy a.target b.target with lt|same|gt
  · have:=a.capture_order_same_donor b donor lt
    omega
  · exact same
  · have:=b.capture_order_same_donor a donor.symm gt
    omega
end Receipt
namespace ReceiptSites
variable {H:Trace}
noncomputable def sortedRow (E:Finset H.Receipt) (s:Nat):List H.Receipt:=
  ((E.filter (fun e => e.donor = s)).toList).mergeSort (fun a b => decide (a.acquire ≤ b.acquire))
theorem sorted_mem {E:Finset H.Receipt} {s:Nat} {e:H.Receipt} :
    e ∈ sortedRow E s ↔ e ∈ E ∧ e.donor=s:=by
  simp [sortedRow]
theorem sorted_unique (E:Finset H.Receipt) (s:Nat):(sortedRow E s).Nodup:=by
  unfold sortedRow
  exact (List.mergeSort_perm ..).nodup_iff.mpr (Finset.nodup_toList _)
theorem sorted_order (E:Finset H.Receipt) (s:Nat) :
    (sortedRow E s).Pairwise (fun a b => a.acquire < b.acquire):=by
  have ascending:=List.pairwise_mergeSort
    (le:=fun a b:H.Receipt => decide (a.acquire ≤ b.acquire))
    (by simp only [decide_eq_true_eq]; omega)
    (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega)
    ((E.filter (fun e => e.donor=s)).toList)
  change (sortedRow E s).Pairwise _ at ascending
  apply (ascending.and (sorted_unique E s)).imp_of_mem
  intro a b ma mb cond
  have le:a.acquire ≤ b.acquire:=of_decide_eq_true cond.1
  have neq:=cond.2
  have da:=(sorted_mem.mp ma).2
  have db:=(sorted_mem.mp mb).2
  exact Nat.lt_of_le_of_ne le (fun eq => neq (a.equal_of_acquire b (da.trans db.symm) eq))
def lag (E:Finset H.Receipt) (J:TimeSlabs) (e:H.Receipt):Nat:=
  (E.filter (fun a => a.donor=e.donor ∧ J.upper (J.index e.date)< a.acquire ∧ a.acquire< e.acquire)).card
noncomputable def rows (E:Finset H.Receipt) (J:TimeSlabs) (k K:Nat)
    (short:∀ e ∈ E,lag E J e < k)
    (cap:∀ e ∈ E,(H.farTimes e.target).length ≤ K):H.SlabReceipts J k K where
  entries:=sortedRow E
  owner:=fun _ _ m => (sorted_mem.mp m).2
  order:=sorted_order E
  lag s e mem:=by
    classical
    obtain ⟨inE,donor⟩:=sorted_mem.mp mem
    let test:=fun a:H.Receipt => decide
      (J.upper (J.index e.date)< a.acquire ∧ a.acquire< e.acquire)
    let xs:=(sortedRow E s).filter test
    have nd:xs.Nodup:=(sorted_unique E s).filter _
    have whole:xs.toFinset =
        E.filter (fun a => a.donor=e.donor ∧ J.upper (J.index e.date)< a.acquire ∧ a.acquire< e.acquire):=by
      ext a
      simp [xs,test,sorted_mem,donor,and_assoc]
    change xs.length < k
    rw [← List.toFinset_card_of_nodup nd,whole]
    exact short e inE
  activity:=fun _ e m => cap e (sorted_mem.mp m).1
noncomputable def sites (E:Finset H.Receipt) (J:TimeSlabs):=
  E.image (fun e => (e.donor,J.index e.date))
theorem budget (E:Finset H.Receipt) (J:TimeSlabs) (A:Finset Nat) (c k K:Nat)
    (short:∀ e ∈ E,lag E J e < k)
    (cap:∀ e ∈ E,(H.farTimes e.target).length ≤ K)
    (donors:∀ e ∈ E,e.donor ∈ A) (columns:∀ e ∈ E,J.index e.date < c) :
    (sites E J).card ≤ (k+1)*((5*chunkCoefficient)*((K+2)*max A.card c)+A.card):=by
  classical
  let L:=rows E J k K short cap
  let ds:=A.sort (·≤·)
  let rank:=ds.idxOf
  let R:=fun (i:Nat) => ds[i]?.getD 0
  have len:ds.length = A.card:=by simp [ds]
  have rd (i j:Nat) (lt:i< j) (hj:j< A.card):R i < R j:=by
    have hi:i< ds.length:=by omega
    have endj:j< ds.length:=by omega
    have inc:=(Finset.sortedLT_sort A) (a:=⟨i,hi⟩) (b:=⟨j,endj⟩) lt
    change ds[i] < ds[j] at inc
    simpa only [R,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem endj,Option.getD_some] using inc
  have rankFacts (s:Nat) (inside:s∈A):rank s < A.card ∧ R (rank s)=s:=by
    have m:s∈ds:=by simpa [ds] using inside
    have lt:=List.idxOf_lt_length_iff.mpr m
    exact ⟨by dsimp [rank]; omega,by simp [R,rank,List.getElem?_idxOf m]⟩
  have money:=L.rectangle A.card c R rd
  apply Nat.le_trans _ money
  apply ReceiptGrid.encode (sites E J) rank (L.matrix R) A.card c
  · intro p m
    obtain ⟨e,me,rfl⟩:=Finset.mem_image.mp m
    obtain ⟨early,same⟩:=rankFacts _ (donors e me)
    refine ⟨early,columns _ me,List.any_eq_true.mpr ⟨e,?_,by simp⟩⟩
    change e ∈ sortedRow E (R (rank e.donor))
    exact sorted_mem.mpr ⟨me,same.symm⟩
  · intro p mp q mq eq
    obtain ⟨e,me,rfl⟩:=Finset.mem_image.mp mp
    obtain ⟨f,mf,rfl⟩:=Finset.mem_image.mp mq
    have a:=(rankFacts _ (donors e me)).2
    have b:=(rankFacts _ (donors f mf)).2
    exact a.symm.trans ((congrArg R eq).trans b)
end ReceiptSites
end Trace
end DequeSplay
end
/- BEGIN source module Splay.SpineExtent -/
section
variable {α β γ:Type _}
namespace DequeSplay.Forest
def Top (s:Forest) (x u:Nat):Prop:=
  x∈s.roots ∧ ∃y,y∈s.roots ∧ y≤ u
def Private (s:Forest) (x u:Nat):Prop:=
  ∃p K,s.Has p K ∧ K.Top x u
def Reaches (s:Forest) (x u:Nat):Prop:=s.Top x u ∨ s.Private x u
theorem Top.mono {s:Forest} {x u v} (h:s.Top x u) (uv:u≤ v):s.Top x v:=by
  obtain ⟨hx,y,r,le⟩:=h
  exact ⟨hx,y,r,Nat.le_trans le uv⟩
theorem Reaches.mono {s:Forest} {x u v} (h:s.Reaches x u) (uv:u≤ v):s.Reaches x v:=by
  rcases h with top|⟨p,K,own,child⟩
  · exact .inl (top.mono uv)
  · exact .inr ⟨p,K,own,child.mono uv⟩
theorem Top.self {s:Forest} {x u} (root:x∈s.roots) (le:x≤ u):s.Top x u:=
  ⟨root,x,root,le⟩
theorem Reaches.key {s:Forest} {x u} (h:s.Reaches x u):x∈s.labels:=by
  rcases h with top|⟨p,K,own,child⟩
  · exact root_mem top.1
  · exact has_descendant own (root_mem child.1)
theorem owner_after_visible {s K:Forest} {p x owner:Nat} (o:s.Ordered)
    (root:p∈s.roots) (px:p< x) (own:s.Has owner K) (child:x∈K.labels):p≤ owner:=by
  induction s with
  | nil => simp [roots] at root
  | cons a A rest ih jh =>
    obtain ⟨lo,tail⟩:=List.pairwise_cons.mp o
    obtain ⟨_,ord,apart⟩:=List.pairwise_append.mp tail
    rcases List.mem_cons.mp root with rfl|r
    · have key:=has_key own
      simp only [labels,List.mem_cons,List.mem_append] at key
      rcases key with eq|m|m
      · omega
      · exact Nat.le_of_lt (lo _ (List.mem_append_left _ m))
      · exact Nat.le_of_lt (lo _ (List.mem_append_right _ m))
    · rcases has_cons.mp own with ⟨rfl,rfl⟩|inside|inside
      · have:=apart _ child _ (root_mem r); omega
      · have:=apart _ (has_descendant inside child) _ (root_mem r); omega
      · exact jh ord r inside
theorem outer_visible {s:Forest} {p x:Nat} (o:s.Ordered) (pLive:p∈s.roots)
    (px:p< x) (h:s.Reaches x p):x∈s.roots:=by
  rcases h with top|⟨owner,K,own,child⟩
  · exact top.1
  · obtain ⟨xr,y,yr,below⟩:=child
    have lo:=owner_after_visible o pLive px own (root_mem xr)
    have hi:=owner_lt o own (root_mem yr)
    omega
theorem unique_parent {s K L:Forest} {a b x:Nat} (o:s.Ordered)
    (ha:s.Has a K) (hb:s.Has b L) (ka:x∈K.roots) (lb:x∈L.roots):a=b:=by
  induction s with
  | nil => simp at ha
  | cons p C rest ih jh =>
    obtain ⟨_,tail⟩:=List.pairwise_cons.mp o
    obtain ⟨oc,orr,sep⟩:=List.pairwise_append.mp tail
    rcases has_cons.mp ha with ⟨rfl,rfl⟩|a|a <;> rcases has_cons.mp hb with ⟨rfl,rfl⟩|b|b
    · rfl
    · exact (root_not_below oc b (root_mem lb) ka).elim
    · have:=sep x (root_mem ka) x (has_descendant b (root_mem lb)); omega
    · exact (root_not_below oc a (root_mem ka) lb).elim
    · exact ih oc a b
    · have:=sep x (has_descendant a (root_mem ka)) x (has_descendant b (root_mem lb)); omega
    · have:=sep x (root_mem lb) x (has_descendant a (root_mem ka)); omega
    · have:=sep x (has_descendant b (root_mem lb)) x (has_descendant a (root_mem ka)); omega
    · exact jh orr a b
theorem edge_blocks {s:Forest} {p x:Nat} (o:s.Ordered) (edge:(p,x)∈s.edges) :
    ¬s.Reaches x p:=by
  obtain ⟨K,own,child⟩:=edge_owner edge
  rintro (top|⟨q,L,other,xr,y,yr,yp⟩)
  · exact root_not_below o own (root_mem child) top.1
  · obtain rfl:=unique_parent o own other child xr
    have:=owner_lt o other (root_mem yr); omega
end DequeSplay.Forest
end
/- BEGIN source module Splay.ExtentPop -/
section
variable {α β γ:Type _}
namespace DequeSplay.Forest
@[simp] theorem private_nil {x u}:¬nil.Private x u:=by simp [Private]
@[simp] theorem private_cons {a C r x u} :
    (cons a C r).Private x u ↔ C.Top x u ∨ C.Private x u ∨ r.Private x u:=by
  constructor
  · rintro ⟨p,K,own,top⟩
    rcases has_cons.mp own with ⟨rfl,rfl⟩|h|h
    · exact .inl top
    · exact .inr (.inl ⟨p,K,h,top⟩)
    · exact .inr (.inr ⟨p,K,h,top⟩)
  · rintro (top|⟨p,K,own,top⟩|⟨p,K,own,top⟩)
    · exact ⟨a,C,by simp,top⟩
    · exact ⟨p,K,by simp [own],top⟩
    · exact ⟨p,K,by simp [own],top⟩
@[simp] theorem private_one {a C x u} :
    (one a C).Private x u ↔ C.Top x u ∨ C.Private x u:=by simp [one]
@[simp] theorem private_append {s r:Forest} {x u} :
    (s++r).Private x u ↔ s.Private x u ∨ r.Private x u:=by
  induction s <;> simp_all [or_assoc]
@[simp] theorem top_nil {x u}:¬nil.Top x u:=by simp [Top,roots]
theorem Top.append_left {s r:Forest} {x u} (h:s.Top x u):(s++r).Top x u:=by
  obtain ⟨xr,y,yr,le⟩:=h
  exact ⟨by simp [xr],y,by simp [yr],le⟩
theorem Top.extend {s r:Forest} {x u} (sub:s.roots⊆r.roots) (h:s.Top x u):r.Top x u:=by
  obtain ⟨xr,y,yr,le⟩:=h
  exact ⟨sub xr,y,sub yr,le⟩
theorem Top.before_last {s:Forest} {y x u} {Y:Forest} (top:(s++one y Y).Top x u)
    (ne:x≠y) (upper:∀k∈s.roots,k< y):s.Top x u:=by
  obtain ⟨xr,v,vr,le⟩:=top
  simp only [roots_append,one,roots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at xr vr
  have xold:=xr.resolve_right ne
  rcases vr with old|rfl
  · exact ⟨xold,v,old,le⟩
  · exact Top.self xold (Nat.le_trans (Nat.le_of_lt (upper x xold)) le)
theorem paired_reach {s:Forest} {x u} (o:s.Ordered) (h:s.pairOff.Private x u) :
    s.Private x u ∨ s.Top x u:=by
  induction s using pairOff.induct with
  | case1 => simp [pairOff] at h
  | case2 => exact .inl (by simpa only [pairOff,one] using h)
  | case3 a A b B r ih =>
    have ordA:=List.pairwise_cons.mp o
    have tail:=List.pairwise_append.mp ordA.2
    have ordB:=List.pairwise_cons.mp tail.2.1
    have ordR:=(List.pairwise_append.mp ordB.2).2.1
    simp only [pairOff,private_cons,private_append,private_one] at h
    rcases h with ab|(ha|hb)|hr
    · by_cases eq:x=b
      · subst x; obtain ⟨_,w,wr,wu⟩:=ab
        have lo:a< w:=by
          simp only [roots_append,one,roots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at wr
          rcases wr with old|rfl
          · exact ordA.1 _ (List.mem_append_left _ (root_mem old))
          · exact ordA.1 _ (List.mem_append_right _ (List.mem_cons_self ..))
        exact .inr ⟨by simp [roots],a,by simp [roots],by omega⟩
      · have back:=ab.before_last eq (fun z mz=> tail.2.2 z (root_mem mz) b (by simp [labels]))
        exact .inl (by simp [back])
    · exact .inl (by simp [ha])
    · rcases hb with top|inside
      · exact .inl (by simp [top])
      · exact .inl (by simp [inside])
    · rcases ih ordR hr with hr|hr
      · exact .inl (by simp [hr])
      · exact .inr (hr.extend (fun _ m=> by simp [roots,m]))
theorem pop_reach {p:Nat} {K r:Forest} {x u} (o:(cons p K r).Ordered)
    (h:(K++r.pairOff).Reaches x u):(cons p K r).Reaches x u:=by
  obtain ⟨lower,rest⟩:=List.pairwise_cons.mp o
  obtain ⟨_,ord,apart⟩:=List.pairwise_append.mp rest
  rcases h with ⟨xr,y,yr,yu⟩|inside
  · simp only [roots_append,List.mem_append] at xr yr
    rcases xr with xk|rs
    · apply Or.inr; apply private_cons.mpr; apply Or.inl
      rcases yr with yk|rr
      · exact ⟨xk,y,yk,yu⟩
      · have:=apart _ (root_mem xk) _ (root_mem (r.pairOff_roots _ rr))
        exact Top.self xk (by omega)
    · have w:=r.pairOff_roots x rs
      have pre:p< y:=by
        rcases yr with yl|yr
        · exact lower _ (List.mem_append_left _ (root_mem yl))
        · exact lower _ (List.mem_append_right _ (root_mem (r.pairOff_roots _ yr)))
      exact .inl ⟨by simp [roots,w],p,by simp [roots],by omega⟩
  · rcases private_append.mp inside with fromK|fromR
    · exact .inr (by simp [fromK])
    · rcases paired_reach ord fromR with rPriv|rTop
      · exact .inr (by simp [rPriv])
      · exact .inl (rTop.extend (fun _ m=> by simp [roots,m]))
end DequeSplay.Forest
end
/- BEGIN source module Splay.ExtentStep -/
section
variable {α β γ:Type _}
namespace DequeSplay.Step
open Forest
theorem extent_step {t a op b x u} (e:Step t a op b) (o:a.Ordered)
    (old:x∈a.labels) (no:¬op.Far x) (now:b.Reaches x u):a.Reaches x u:=by
  cases e with
  | push y s future small =>
    rcases now with h|inner
    · have eq:x=y:=by simpa [one,roots] using h.1
      have:=small x old; omega
    · exact private_one.mp inner
  | pushMax y s future big =>
    rcases now with h|inner
    · have ne:x≠y:=Nat.ne_of_lt (big x old)
      exact .inl (h.before_last ne (fun z m=> big z (root_mem m)))
    · rcases private_append.mp inner with earlier|empty
      · exact .inr earlier
      · simp at empty
  | pop => exact pop_reach o now
  | shift pre kids Y p y =>
    let smaller:=pre++one p kids
    have afterOrd:=(Step.shift (t:=t) pre kids Y p y).ordered o
    have listOrd:(smaller.labels++y::Y.labels).Pairwise (·<·):=by
      simpa only [Ordered,labels_append,one,labels,List.append_nil,smaller] using afterOrd
    have upper:∀z∈smaller.roots,z< y:=fun z m=>
      (List.pairwise_append.mp listOrd).2.2 _ (root_mem m) _ List.mem_cons_self
    have ne:x≠y:=fun eq=> no (.inl (eq ▸ rfl))
    rcases now with h|inner
    · have keep:=h.before_last ne upper
      apply Or.inl
      simpa only [Forest.Top,roots_append,one,roots] using keep
    · apply Or.inr
      simp only [private_append,private_one] at inner ⊢
      rcases inner with (pr|top|kid)|topY|kidY
      · exact .inl pr
      · exact .inr (.inl top.append_left)
      · exact .inr (.inr (.inl kid))
      · exact .inr (.inr (.inr (.inl topY)))
      · exact .inr (.inr (.inr (.inr kidY)))
end DequeSplay.Step
end
/- BEGIN source module Splay.Snapshot -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open Forest
def Follow (H:Trace) (u t x:Nat):Prop:=
  x∈(H.atTime u).roots ∧ ∀s,u≤ s → s< t → ¬(H.op s).Far x
noncomputable def cutPairs (H:Trace) (u t:Nat):List (Nat×Nat):=by
  classical exact if u≤ t then (H.pairs t).filter (fun p=> decide (H.Follow u t p.1 ∧ H.Follow u t p.2)) else []
noncomputable def cutCost (H:Trace) (u:Nat):Nat:=
  ((List.range H.n).map (fun t=>(H.cutPairs u t).length)).sum
theorem mem_cutPairs {H:Trace} {u t p z} :
    (p,z)∈H.cutPairs u t ↔ u≤ t ∧ H.Capture t p z ∧ H.Follow u t p ∧ H.Follow u t z:=by
  classical by_cases left:u≤ t <;> simp [cutPairs,left,Capture]
theorem earlier_visible (H:Trace) {u t a z} (time:u≤ t) (v:t≤ H.n)
    (early:t≤ a) (az:a< z) (small:a∈(H.atTime u).roots)
    (live:z∈(H.atTime u).labels) (far:∀s,u≤ s→ s< t→¬(H.op s).Far z)
    (visible:z∈(H.atTime t).roots):z∈(H.atTime u).roots:=by
  apply Classical.byContradiction; intro hidden
  obtain ⟨p,K,own,child,edge⟩:=(H.atTime u).parent_of_hidden live hidden
  have lo:=owner_after_visible (H.ordered u (by omega)) small az own (root_mem child)
  have endEdge:=interval_induction (P:=fun s=>(p,z)∈(H.atTime s).edges) time edge
    (fun s us st m=>(H.step s (by omega)).keep_edge m (by omega) (far s us st))
  obtain ⟨K',held,member⟩:=edge_owner endEdge
  exact root_not_below (H.ordered t v) held (root_mem member) visible
theorem follow_between (H:Trace) {u t a x b} (time:u≤ t) (v:t≤ H.n)
    (ax:a< x) (xb:x< b) (small:H.Follow u t a) (large:H.Follow u t b)
    (ar:a∈(H.atTime t).roots) (xr:x∈(H.atTime t).roots) (br:b∈(H.atTime t).roots) :
    H.Follow u t x:=by
  have early:=H.live_before_death v (root_mem ar)
  have live:=H.between_cut time v early ax xb (root_mem small.1) (root_mem large.1) (root_mem xr)
  have no:∀s,u≤ s→ s< t→¬(H.op s).Far x:=by
    intro s lo hi hit
    have global:=(H.step s (by omega)).root_after (Or.inr hit)
    obtain ⟨f,start,stop,new⟩:=H.global_witness (by omega:s+1≤ t) v global (by omega) xb br
    exact large.2 f (by omega) stop new
  exact ⟨H.earlier_visible time v early ax small.1 live no xr,no⟩
theorem lag_pair_of_visit {H:Trace} (e:H.Receipt) {u} (old:e.date< u)
    (later:u< e.acquire) (owner:e.donor∈(H.atTime u).roots) :
    (e.donor,e.target)∈H.cutPairs u e.acquire:=by
  have before:=e.before; have valid:=e.valid
  have xy:=e.target_after
  obtain ⟨pr,zr,_,_⟩:=(H.capture_path e.pair).interior (H.ordered e.acquire (by omega))
  obtain ⟨prior,event,noNew⟩:=e.tagOnCapture
  have global:=(H.step e.date (by omega)).root_after event
  have live:=H.survives_until (by omega:e.date+1≤ u) (by omega) (global_live global) (by omega)
  have noZ:∀s,u≤ s→ s< e.acquire→¬(H.op s).Far e.target:=
    fun s lo stop hit=> noNew s (by omega) stop (.inr hit)
  have zearly:=H.earlier_visible (by omega:u≤ e.acquire) (by omega) (Nat.le_of_lt before) xy owner live noZ zr
  refine mem_cutPairs.mpr ⟨by omega,e.pair,⟨owner,?_⟩,⟨zearly,noZ⟩⟩
  intro s lu sv refreshed
  have pglobal:=(H.step s (by omega)).root_after (Or.inr refreshed)
  obtain ⟨f,prior,stop,found⟩:=H.global_witness (by omega:s+1≤ e.acquire) (by omega) pglobal
    (by omega) xy zr
  exact noZ f (by omega) stop found
theorem lag_pair_paid {H:Trace} (e:H.Receipt) {u z} (old:e.date< u)
    (later:u< e.acquire) (other:H.Capture u e.donor z) :
    (e.donor,e.target)∈H.cutPairs u e.acquire:=
  lag_pair_of_visit e old later ((H.capture_path other).interior
    (H.ordered u (by have:=e.before; have:=e.valid; omega))).1
end DequeSplay.Trace
end
/- BEGIN source module Splay.ActualLagSnapshot -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
theorem actual_lag_via_cut (H:Trace) (receipts:Finset H.Receipt) (B:ℕ)
    (tariff:∀ u,u< H.n → H.cutCost u ≤ B*(H.atTime u).roots.length) :
    (∑ e∈receipts,e.trueLag) ≤ (2*B)*(H.cost+H.n):=by
  apply true_lag_moment_of_snapshots H receipts H.cutPairs B
  · intro e _ u row
    obtain ⟨_,early,late,z,won⟩:=e.lagRows_iff.mp row
    exact lag_pair_paid e early late won
  · intro u hu _
    exact tariff u hu
end DequeSplay.Trace
end
/- BEGIN source module Splay.PaidInterval -/
section
variable {α β γ:Type _}
namespace DequeSplay.Forest
theorem roots_sublist (s:Forest):s.roots.Sublist s.labels:=by
  induction s with
  | nil => exact List.Sublist.refl _
  | cons x C r _ ih =>
    apply List.Sublist.cons_cons
    exact ih.trans (List.sublist_append_right ..)
theorem roots_ordered {s:Forest} (o:s.Ordered):s.roots.Pairwise (·<·):=
  o.sublist s.roots_sublist
theorem links_ordered {s:Forest} (o:s.Ordered) :
    s.links.Pairwise (fun a b=> a.2< b.1):=by
  induction s using pairOff.induct with
  | case1 | case2 => simp [links]
  | case3 a A b B r ih =>
    have oa:=(List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
    have ob:=List.pairwise_cons.mp oa
    have ors:=(List.pairwise_append.mp ob.2).2.1
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih ors⟩; rintro ⟨x,y⟩ h
    exact ob.1 _ (List.mem_append_right _ (root_mem (r.links_inputs _ _ h).1))
def Interval (P:Nat→ Prop) (xs:List Nat):Prop:=
  ∀x∈xs,∀y∈xs,∀z∈xs,x< y → y< z → P x → P z → P y
def Initial (P:Nat→ Prop) (xs:List Nat):Prop:=
  ∀x∈xs,∀y∈xs,x< y → P y → P x
private theorem initial_count {s:Forest} (o:s.Ordered) (P:Nat→ Bool)
    (initial:Initial (fun x=> P x=true) s.roots) :
    (s.roots.filter P).length≤2*(s.links.filter (fun p=> P p.1 && P p.2)).length+1:=by
  induction s using pairOff.induct with
  | case1 => simp [roots,links]
  | case2 x => cases h:P x <;> simp [roots,links,h]
  | case3 a A b B r ih =>
    have ord:=roots_ordered o
    have p:=List.pairwise_cons.mp ord
    have after:=List.pairwise_cons.mp p.2
    have tail:=(List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
    have ors:=(List.pairwise_append.mp (List.pairwise_cons.mp tail).2).2.1
    have sub:r.roots⊆(cons a A (cons b B r)).roots:=fun _ h=> by simp [roots,h]
    have sliced:=ih ors (fun x hx y hy=> initial x (sub hx) y (sub hy))
    by_cases aa:P a=true <;> by_cases bb:P b=true
    · simp [roots,links,aa,bb] at *; omega
    · have empty:r.roots.filter P=[]:=List.filter_eq_nil_iff.mpr (by
        intro x m
        have bx:=after.1 _ m
        have impossible:P x≠true:=fun t=> bb (initial b (by simp [roots]) x (sub m) bx t)
        simpa using impossible)
      simp [roots,links,aa,bb,empty]
    · exact (aa (initial a (by simp [roots]) b (by simp [roots]) (p.1 _ (by simp [roots])) bb)).elim
    · simp [roots,links,aa,bb]; omega
theorem interval_count {s:Forest} (o:s.Ordered) (P:Nat→ Bool)
    (intv:Interval (fun x=> P x=true) s.roots) :
    (s.roots.filter P).length≤2*(s.links.filter (fun p=> P p.1 && P p.2)).length+2:=by
  induction s using pairOff.induct with
  | case1 => simp [roots,links]
  | case2 x => cases h:P x <;> simp [roots,links,h]
  | case3 a A b B r ih =>
    have ord:=roots_ordered o
    have p:=List.pairwise_cons.mp ord
    have after:=List.pairwise_cons.mp p.2
    have tail:=(List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
    have ors:=(List.pairwise_append.mp (List.pairwise_cons.mp tail).2).2.1
    have sub:r.roots⊆(cons a A (cons b B r)).roots:=fun _ h=> by simp [roots,h]
    have sliced:=ih ors (fun x hx y hy z hz=> intv x (sub hx) y (sub hy) z (sub hz))
    by_cases aa:P a=true <;> by_cases bb:P b=true
    · simp [roots,links,aa,bb] at *; omega
    · have empty:r.roots.filter P=[]:=List.filter_eq_nil_iff.mpr (by
        intro x m
        have bx:=after.1 _ m
        have impossible:P x≠true:=fun t=> bb (intv a (by simp [roots]) b (by simp [roots])
          x (sub m) (p.1 _ (by simp [roots])) bx aa t)
        simpa using impossible)
      simp [roots,links,aa,bb,empty]
    · have prefixOk:Initial (fun x=> P x=true) r.roots:=fun x xm y ym lt py=>
        intv b (by simp [roots]) x (sub xm) y (sub ym) (after.1 _ xm) lt bb py
      have bound:=initial_count ors P prefixOk
      simp [roots,links,aa,bb]; omega
    · simp [roots,links,aa,bb]; omega
end DequeSplay.Forest
end
/- BEGIN source module Splay.ScalarMatching -/
section
variable {α β γ:Type _}
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section
structure Field (n:ℕ) where
  coord:Fin n → ℕ
  sorted:Monotone coord
  seen:ℕ → Fin n → ℕ → Prop
  upper:∀ t j,Monotone (seen t j)
  later:∀ t j a,seen (t+1) j a → seen t j a
namespace Field
variable {n:ℕ}
def cone (A:Field n) (t:ℕ) (p:Fin n):Finset (Fin n):=by
  classical exact univ.filter (fun j=> p≤ j ∧ A.seen t j (A.coord p))
def depth (A:Field n) (t:ℕ) (p:Fin n):=(A.cone t p).card
@[simp] theorem mem_cone {A:Field n} {t p j}:j∈A.cone t p ↔ p≤ j ∧ A.seen t j (A.coord p):=by
  classical simp [cone]
theorem cone_decreases (A:Field n) (t:ℕ) (p:Fin n):A.cone (t+1) p ⊆ A.cone t p:=
  fun _ m=> mem_cone.mpr ⟨(mem_cone.mp m).1,A.later _ _ _ (mem_cone.mp m).2⟩
theorem depth_decreases (A:Field n) (t:ℕ) (p:Fin n):A.depth (t+1) p≤ A.depth t p:=
  card_le_card (A.cone_decreases t p)
end Field
structure Batch {n:ℕ} (A:Field n) (d t h:ℕ) where
  u:ℕ
  p:Fin h → Fin n
  z:Fin h → Fin n
  az:∀i,p i< z i
  apart:∀i j,i< j → z i< p j
  low:∀i,u≤ A.coord (p i)
  pSeen:∀i,A.seen t (p i) u
  zSeen:∀i,A.seen t (z i) u
  moved:∀i,¬A.seen (t+1) (z i) (A.coord (p i))
  clean:∀i j,p i< j → A.seen t j (A.coord (p i)) → A.seen t j u
  shallow:∀i,A.depth t (p i)≤ d*h
namespace Batch
variable {n d t h:ℕ} {A:Field n} (B:Batch A d t h)
include B
theorem pStrict:StrictMono B.p:=
  fun i j lt=> lt_trans (B.az i) (B.apart i j lt)
theorem zStrict:StrictMono B.z:=
  fun i j lt=> lt_trans (B.apart i j lt) (B.az j)
theorem lost {i j:Fin h} (ij:i≤ j) :
    B.z j ∈ A.cone t (B.p i) \ A.cone (t+1) (B.p i):=by
  classical
  apply mem_sdiff.mpr
  have ordered:=B.pStrict.monotone ij
  refine ⟨Field.mem_cone.mpr ⟨le_trans ordered (B.az j).le,A.upper _ _ (B.low i) (B.zSeen j)⟩,?_⟩
  intro m
  exact B.moved j (A.upper _ _ (A.sorted ordered) (Field.mem_cone.mp m).2)
theorem lost_count (i:Fin h) :
    h-i.val≤ A.depth t (B.p i)-A.depth (t+1) (B.p i):=by
  classical
  let sel:Finset (Fin h):=Finset.Ici i
  have sub:sel.image B.z ⊆ A.cone t (B.p i) \ A.cone (t+1) (B.p i):=by
    intro k hk
    obtain ⟨j,m,rfl⟩:=mem_image.mp hk
    exact B.lost (Finset.mem_Ici.mp m)
  have bound:=card_le_card sub
  rw [Finset.card_image_of_injective _ B.zStrict.injective,
    Finset.card_sdiff_of_subset (A.cone_decreases _ _)] at bound
  simpa [sel,Field.depth] using bound
end Batch
end
end DequeSplay.ScalarMatching
end
/- BEGIN source module Splay.ScalarRows -/
section
variable {α β γ:Type _}
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section
def credit (d x:ℕ):ℚ:=16*(d:ℚ)^2/((d:ℚ)+x)
theorem credit_mono {d x y:ℕ} (pos:0< d) (xy:y≤ x):credit d x≤ credit d y:=by
  unfold credit
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.add_le_add_left xy d)
theorem credit_zero_le (d x:ℕ):0≤ credit d x:=by unfold credit; positivity
theorem credit_cap {d:ℕ} (pos:0< d) (x:ℕ):credit d x≤16*d:=by
  unfold credit
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (show 0≤(d:ℚ) by positivity) (show 0≤(x:ℚ) by positivity)]
private theorem cash {d h x y:ℕ} (dp:0< d) (hp:0< h) (bound:x≤ d*h) (debit:h+2*y≤2*x) :
    2/(h:ℚ) ≤ credit d y-credit d x:=by
  have dpos:0<(d:ℚ):=by exact_mod_cast dp
  have hpos:0<(h:ℚ):=by exact_mod_cast hp
  have unit:1≤(h:ℚ):=by exact_mod_cast hp
  have amt:(x:ℚ)≤ d*h:=by exact_mod_cast bound
  have loss:(h:ℚ)+2*y≤2*x:=by exact_mod_cast debit
  have tx:(x:ℚ)+d ≤ 2*d*h:=by nlinarith [mul_le_mul_of_nonneg_left unit dpos.le]
  have ty:(y:ℚ)+d ≤ 2*d*h:=by linarith
  have ident:credit d y-credit d x =
      16*(d:ℚ)^2*(x-y)/((d+y)*(d+x)):=by
    unfold credit
    field_simp; ring
  rw [ident]
  apply (div_le_div_iff₀ hpos (by positivity)).mpr
  calc
    2*(((d:ℚ)+y)*(d+x)) ≤ 2*((2*d*h)*(2*d*h)):=by
      gcongr <;> linarith
    _ ≤ 16*d^2*(x-y)*h:=by
      have pay:=mul_le_mul_of_nonneg_left (show (h:ℚ)≤2*(x-y) by linarith)
        (show 0≤8*(d:ℚ)^2*h by positivity)
      nlinarith
def totalCredit {n:ℕ} (A:Field n) (d t:ℕ):ℚ:=∑j,credit d (A.depth t j)
theorem batch_gain {n d t h} {A:Field n} (B:Batch A d t h) (dp:0< d) (hp:0< h) :
    1+totalCredit A d t ≤ totalCredit A d (t+1):=by
  classical
  let front:Fin ((h+1)/2) → Fin h:=fun i=>⟨i.val,by have:=i.isLt; omega⟩
  let key:=fun i=> B.p (front i)
  have inj:Function.Injective key:=by
    intro i j eq
    have hf:front i=front j:=B.pStrict.injective eq
    exact Fin.ext (congrArg (fun x:Fin h=> x.val) hf)
  let gain:=fun j=> credit d (A.depth (t+1) j)-credit d (A.depth t j)
  have nonneg (j:Fin n):0≤ gain j:=sub_nonneg.mpr (credit_mono dp (A.depth_decreases t j))
  have pay (i:Fin ((h+1)/2)):2/(h:ℚ)≤ gain (key i):=by
    apply cash dp hp (B.shallow (front i))
    have left:=B.lost_count (front i)
    have ordered:=A.depth_decreases t (B.p (front i))
    have limit:=i.isLt
    change h-i.val ≤ _ at left
    change h+2*A.depth (t+1) (B.p (front i))≤2*A.depth t (B.p (front i))
    omega
  have somegain:(∑i:Fin ((h+1)/2),(2/(h:ℚ)))≤∑j:Fin n,gain j:=by
    calc
      _ ≤ ∑i:Fin ((h+1)/2),gain (key i):=Finset.sum_le_sum (fun i _=> pay i)
      _ = ∑j∈univ.image key,gain j:=(Finset.sum_image (f:=gain) (g:=key) (fun _ _ _ _ eq=> inj eq)).symm
      _ ≤ ∑j:Fin n,gain j:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=> nonneg j)
  have half:h≤2*((h+1)/2):=by omega
  have one:(1:ℚ)≤∑i:Fin ((h+1)/2),(2/(h:ℚ)):=by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by exact_mod_cast hp)).mpr
    simpa [mul_comm] using (show (h:ℚ)≤2*(((h+1)/2:ℕ):ℚ) by exact_mod_cast half)
  have bound:=one.trans somegain
  unfold totalCredit
  simp only [gain,Finset.sum_sub_distrib] at bound
  linarith
end
end DequeSplay.ScalarMatching
end
/- BEGIN source module Splay.ScalarLedger -/
section
variable {α β γ:Type _}
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section
structure Program (n d:ℕ) where
  field:Field n
  count:ℕ→ℕ
  batch:∀t,Batch field d t (count t)
namespace Batch
def empty {n} (A:Field n) (d t:ℕ):Batch A d t 0 where
  u:=0
  p:=Fin.elim0
  z:=Fin.elim0
  az i:=i.elim0
  apart i:=i.elim0
  low i:=i.elim0
  pSeen i:=i.elim0
  zSeen i:=i.elim0
  moved i:=i.elim0
  clean i:=i.elim0
  shallow i:=i.elim0
end Batch
namespace Program
variable {n d:ℕ} (P:Program n d)
def cost (m:ℕ):ℕ:=∑t∈range m,P.count t
def paid (m:ℕ):Finset ℕ:=(range m).filter (fun t=>0< P.count t)
theorem credit_increases (A:Field n) (dp:0< d) (t:ℕ) :
    totalCredit A d t≤ totalCredit A d (t+1):=
  sum_le_sum (fun j _=> credit_mono dp (A.depth_decreases t j))
theorem paid_bill (dp:0< d) (m:ℕ):(P.paid m).card≤16*d*n:=by
  classical
  have bound:∀r,((P.paid r).card:ℚ)≤ totalCredit P.field d r:=by
    intro r; induction r with
    | zero => simpa [paid,totalCredit] using (sum_nonneg (s:=Finset.univ) (fun j _=> credit_zero_le d (P.field.depth 0 j)))
    | succ r ih =>
      rw [paid,range_add_one,filter_insert]
      by_cases h:0< P.count r
      · simp only [h,ite_true]
        rw [card_insert_of_notMem (by simp)]
        have gain:=batch_gain (P.batch r) dp h
        change ((_:ℕ):ℚ)≤_
        push_cast
        change ((P.paid r).card:ℚ)+1≤_
        linarith
      · simp only [h,ite_false]
        exact ih.trans (credit_increases P.field dp r)
  have cap:totalCredit P.field d m≤16*(d:ℚ)*n:=by
    calc
      _ ≤ ∑_j:Fin n,16*(d:ℚ):=sum_le_sum (fun j _=> credit_cap dp _)
      _ = _:=by simp; ring
  exact_mod_cast (bound m).trans cap
theorem time_mono {u v:ℕ} (lt:u≤ v) {j a} (h:P.field.seen v j a):P.field.seen u j a:=by
  induction lt with
  | refl => exact h
  | step _ ih => exact ih (P.field.later _ _ _ h)
theorem pair_injective {t u:ℕ} {i:Fin (P.count t)} {j:Fin (P.count u)}
    (p:(P.batch t).p i=(P.batch u).p j) (z:(P.batch t).z i=(P.batch u).z j) :
    t=u:=by
  have earlier:∀{t u:ℕ} {i:Fin (P.count t)} {j:Fin (P.count u)},
      (P.batch t).p i=(P.batch u).p j → (P.batch t).z i=(P.batch u).z j → ¬t< u:=by
    intro t u i j pw zw lt
    apply (P.batch t).moved i
    apply P.time_mono (u:=t+1) (v:=u) (by omega)
    rw [pw,zw]
    exact P.field.upper _ _ ((P.batch u).low j) ((P.batch u).zSeen j)
  have:=earlier p z; have:=earlier p.symm z.symm; omega
def locals (w:ℕ) (t:ℕ):Finset (Fin (P.count t)):=
  univ.filter (fun i=>((P.batch t).p i).val/w=((P.batch t).z i).val/w)
theorem local_bill {w:ℕ} (wp:0< w) (m:ℕ) :
    ∑t∈range m,(P.locals w t).card≤ n*w:=by
  classical
  let records:=(range m).sigma (fun t=> P.locals w t)
  let code:=fun z:(Σ t,Fin (P.count t))=>
    ((P.batch z.1).p z.2,(⟨((P.batch z.1).z z.2).val%w,Nat.mod_lt _ wp⟩:Fin w))
  have inj:Set.InjOn code records:=by
    rintro ⟨t,i⟩ mi ⟨u,j⟩ mj eq
    have peq:=congrArg Prod.fst eq
    have rem:=congrArg (fun a:Fin n×Fin w=> a.2.val) eq
    change (P.batch t).p i=(P.batch u).p j at peq
    change ((P.batch t).z i).val%w=((P.batch u).z j).val%w at rem
    have ti:=(Finset.mem_filter.mp (Finset.mem_sigma.mp mi).2).2
    have uj:=(Finset.mem_filter.mp (Finset.mem_sigma.mp mj).2).2
    change ((P.batch t).p i).val / w = ((P.batch t).z i).val / w at ti
    change ((P.batch u).p j).val / w = ((P.batch u).z j).val / w at uj
    have block:((P.batch t).z i).val/w=((P.batch u).z j).val/w:=by rw [←ti,←uj,peq]
    have zeq:(P.batch t).z i=(P.batch u).z j:=Fin.ext (by
      calc
        _ = ((P.batch t).z i).val%w+w*(((P.batch t).z i).val/w):=(Nat.mod_add_div _ _).symm
        _ = _:=by rw [rem,block,Nat.mod_add_div])
    obtain rfl:=P.pair_injective peq zeq
    obtain rfl:=(P.batch t).pStrict.injective peq
    rfl
  have a:=card_le_univ (records.image code)
  rw [Finset.card_image_of_injOn inj] at a
  simpa [records] using a
end Program
end
end DequeSplay.ScalarMatching
end
/- BEGIN source module Splay.ScalarBlocks -/
section
variable {α β γ:Type _}
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section
structure Partition (n:ℕ) where
  size:ℕ
  slots:ℕ
  npos:0< n
  sizePos:0< size
  slotsPos:0< slots
namespace Partition
variable {n:ℕ} (D:Partition n)
def blocks:=(n-1)/D.size+1
def total:=D.blocks*D.slots
def group (j:Fin n):=j.val / D.size
def block (j:Fin D.total):=j.val / D.slots
def level (j:Fin D.total):=D.slots-j.val%D.slots
theorem group_lt (j:Fin n):D.group j< D.blocks:=by
  have:=Nat.div_le_div_right (show j.val≤ n-1 by omega) (c:=D.size)
  unfold group blocks; omega
theorem block_lt (j:Fin D.total):D.block j< D.blocks:=by
  apply (Nat.div_lt_iff_lt_mul D.slotsPos).mpr
  exact j.isLt
theorem groups_mono:Monotone D.group:=fun _ _ lt=> Nat.div_le_div_right lt
theorem blocks_mono:Monotone D.block:=fun _ _ lt=> Nat.div_le_div_right lt
theorem group_lt_key {a b:Fin n} (lt:D.group a< D.group b):a< b:=by
  by_contra h
  exact (not_le_of_gt lt) (D.groups_mono (le_of_not_gt h))
theorem block_lt_key {a b:Fin D.total} (lt:D.block a< D.block b):a< b:=by
  by_contra h
  exact (not_le_of_gt lt) (D.blocks_mono (le_of_not_gt h))
def first (g:ℕ) (ok:g< D.blocks):Fin n:=
  ⟨g*D.size,by
    have h:g≤(n-1)/D.size:=by unfold blocks at ok; omega
    have b:=(Nat.le_div_iff_mul_le D.sizePos).mp h; have:=D.npos; omega⟩
theorem first_le (j:Fin n) :
    D.first (D.group j) (D.group_lt j)≤ j:=Nat.div_mul_le_self ..
def proxy (g:ℕ) (ok:g< D.blocks) (r:ℕ) (low:0< r) (high:r≤ D.slots):Fin D.total:=
  ⟨g*D.slots+(D.slots-r),by
    have lt:g*D.slots+(D.slots-r)<(g+1)*D.slots:=by
      rw [Nat.add_mul]; simp; omega
    exact lt_of_lt_of_le lt (Nat.mul_le_mul_right _ ok)⟩
@[simp] theorem block_proxy {g r} {ok:g< D.blocks} {low:0< r} {high:r≤ D.slots} :
    D.block (D.proxy g ok r low high)=g:=by
  unfold block proxy; dsimp
  rw [Nat.mul_comm g D.slots,Nat.mul_add_div D.slotsPos,Nat.div_eq_of_lt (by omega:D.slots-r< D.slots)]
  omega
@[simp] theorem level_proxy {g r} {ok:g< D.blocks} {low:0< r} {high:r≤ D.slots} :
    D.level (D.proxy g ok r low high)=r:=by
  unfold level proxy; dsimp
  rw [Nat.mul_comm g D.slots,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega:D.slots-r< D.slots)]
  omega
def last (p:Fin n):=D.proxy (D.group p) (D.group_lt p) 1 (by decide) D.slotsPos
@[simp] theorem block_last (p:Fin n):D.block (D.last p)=D.group p:=D.block_proxy
@[simp] theorem level_last (p:Fin n):D.level (D.last p)=1:=D.level_proxy
theorem after_last {p:Fin n} {j:Fin D.total} (later:D.last p< j) :
    D.group p< D.block j:=by
  apply (Nat.le_div_iff_mul_le D.slotsPos).mpr
  have old:=later
  change D.group p*D.slots+(D.slots-1)< j.val at old
  rw [Nat.succ_mul]; have:=D.slotsPos; omega
def state (D:Partition n) (A:Field n) (t g u:ℕ):Finset (Fin n):=by
  classical exact univ.filter (fun j=> D.group j=g ∧ A.seen t j u)
@[simp] theorem mem_state {A:Field n} {t g u:ℕ} {j:Fin n} :
    j∈D.state A t g u ↔ D.group j=g ∧ A.seen t j u:=by classical simp [state]
theorem state_up {A:Field n} {t g u v:ℕ} (uv:u≤ v) :
    D.state A t g u ⊆ D.state A t g v:=fun _ h=>
  D.mem_state.mpr ⟨(D.mem_state.mp h).1,A.upper _ _ uv (D.mem_state.mp h).2⟩
theorem state_later {A:Field n} {t g u:ℕ} :
    D.state A (t+1) g u ⊆ D.state A t g u:=fun _ h=>
  D.mem_state.mpr ⟨(D.mem_state.mp h).1,A.later _ _ _ (D.mem_state.mp h).2⟩
def field (A:Field n):Field D.total where
  coord j:=A.coord (D.first (D.block j) (D.block_lt j))
  sorted:=fun _ _ le=> A.sorted (Nat.mul_le_mul_right _ (D.blocks_mono le))
  seen t j u:=D.level j≤(D.state A t (D.block j) u).card
  upper:=fun _ _ _ _ le h=> le_trans h (card_le_card (D.state_up le))
  later:=fun _ _ _ h=> le_trans h (card_le_card D.state_later)
theorem last_coord {A:Field n} (p:Fin n) :
    (D.field A).coord (D.last p)≤ A.coord p:=by
  change A.coord (D.first _ _)≤_
  apply A.sorted
  simpa only [block_last] using D.first_le p
theorem proxy_ext {i j:Fin D.total} (b:D.block i=D.block j) (r:D.level i=D.level j):i=j:=by
  apply Fin.ext
  have bi:=D.slotsPos
  have ri:=Nat.mod_lt i.val bi; have rj:=Nat.mod_lt j.val bi
  unfold level at r; unfold block at b
  have rem:i.val%D.slots=j.val%D.slots:=by omega
  calc
    _ = i.val%D.slots+D.slots*(i.val/D.slots):=(Nat.mod_add_div ..).symm
    _ = _:=by rw [rem,b,Nat.mod_add_div]
theorem level_pos (i:Fin D.total):0< D.level i:=by
  have:=Nat.mod_lt i.val D.slotsPos; unfold level; omega
end Partition
end
end DequeSplay.ScalarMatching
end
/- BEGIN source module Splay.ScalarDepth -/
section
variable {α β γ:Type _}
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section
namespace Partition
variable {n:ℕ} (D:Partition n) {A:Field n}
private def memberAt (s:Finset (Fin n)) (r:ℕ) (h:r< s.card):Fin n:=
  s.orderEmbOfFin rfl ⟨r,h⟩
private theorem memberAt_mem (s:Finset (Fin n)) (r:ℕ) (h:r< s.card) :
    memberAt s r h∈s:=Finset.orderEmbOfFin_mem ..
private theorem memberAt_index {s:Finset (Fin n)} {r a} {v:r< s.card} {w:a< s.card}
    (eq:memberAt s r v=memberAt s a w):r=a:=by
  have same:=(s.orderEmbOfFin rfl).injective eq
  exact congrArg Fin.val same
def represented {t u} (j:Fin D.total) (h:(D.field A).seen t j u):Fin n:=
  memberAt (D.state A t (D.block j) u) (D.level j-1) (by
    change D.level j≤_ at h; have:=D.level_pos j; omega)
theorem represented_ok {t u} {j:Fin D.total} (h:(D.field A).seen t j u) :
    D.group (D.represented j h)=D.block j ∧ A.seen t (D.represented j h) u:=
  D.mem_state.mp (memberAt_mem ..)
theorem represented_inj {t u} {i j:Fin D.total} (hi:(D.field A).seen t i u)
    (hj:(D.field A).seen t j u) (eq:D.represented i hi=D.represented j hj):i=j:=by
  have groups:D.block i=D.block j:=by
    rw [←(D.represented_ok hi).1,eq,(D.represented_ok hj).1]
  apply D.proxy_ext groups
  unfold represented at eq
  simp only [groups] at eq
  have ranks:=memberAt_index eq
  have:=D.level_pos i; have:=D.level_pos j
  omega
theorem last_depth (p:Fin n) (t:ℕ) (pSeen:A.seen t p (A.coord p)) :
    (D.field A).depth t (D.last p)≤ A.depth t p:=by
  classical
  let old:=(D.field A).cone t (D.last p)
  let witnesses (j:Fin D.total) (h:j∈old):Fin n:=
    if j=D.last p then p else D.represented j (Field.mem_cone.mp h).2
  apply Finset.card_le_card_of_injOn (f:=fun j:Fin D.total=> if h:j∈old then witnesses j h else p)
  · intro j hj
    change j∈old at hj
    change (if h:j∈old then witnesses j h else p) ∈ A.cone t p
    simp only [dif_pos hj,Field.mem_cone]
    by_cases last:j=D.last p
    · subst j
      simp [witnesses,pSeen]
    · have order:D.group p< D.block j:=D.after_last (lt_of_le_of_ne (Field.mem_cone.mp hj).1 (Ne.symm last))
      have rep:=D.represented_ok (Field.mem_cone.mp hj).2
      rw [←rep.1] at order
      simp only [witnesses,if_neg last]
      exact ⟨(D.group_lt_key order).le,A.upper _ _ (D.last_coord p) rep.2⟩
  · intro i mi j mj eq
    change i∈old at mi
    change j∈old at mj
    change (if h:i∈old then witnesses i h else p)=(if h:j∈old then witnesses j h else p) at eq
    simp only [dif_pos mi,dif_pos mj] at eq
    by_cases li:i=D.last p <;> by_cases lj:j=D.last p
    · exact li.trans lj.symm
    · have k:=D.after_last (lt_of_le_of_ne (Field.mem_cone.mp mj).1 (Ne.symm lj))
      have rep:=D.represented_ok (Field.mem_cone.mp mj).2
      simp [witnesses,li,lj] at eq
      rw [←rep.1,←eq] at k
      exact (lt_irrefl _ k).elim
    · have k:=D.after_last (lt_of_le_of_ne (Field.mem_cone.mp mi).1 (Ne.symm li))
      have rep:=D.represented_ok (Field.mem_cone.mp mi).2
      simp [witnesses,li,lj] at eq
      rw [←rep.1,eq] at k
      exact (lt_irrefl _ k).elim
    · simp [witnesses,li,lj] at eq
      exact D.represented_inj _ _ eq
end Partition
end
end DequeSplay.ScalarMatching
end
/- BEGIN source module Splay.ScalarProjection -/
section
variable {α β γ:Type _}
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section
namespace Partition
variable {n d t h:ℕ} {A:Field n} (D:Partition n) (B:Batch A d t h)
def amount (i:Fin h):=(D.state A t (D.group (B.z i)) B.u).card
theorem z_present (i:Fin h):B.z i∈D.state A t (D.group (B.z i)) B.u:=
  D.mem_state.mpr ⟨rfl,B.zSeen i⟩
theorem amount_pos (i:Fin h):0< D.amount B i:=Finset.card_pos.mpr ⟨_,D.z_present B i⟩
structure Eligible (i:Fin h):Prop where
  cross:D.group (B.p i)< D.group (B.z i)
  threshold:B.u≤(D.field A).coord (D.last (B.p i))
  few:D.amount B i≤ D.slots
def loser (i:Fin h) (good:D.Eligible B i):Fin D.total:=
  D.proxy _ (D.group_lt (B.z i)) _ (D.amount_pos B i) good.few
@[simp] theorem loser_block {i} (g:D.Eligible B i):D.block (D.loser B i g)=D.group (B.z i):=
  D.block_proxy
@[simp] theorem loser_level {i} (g:D.Eligible B i):D.level (D.loser B i g)=D.amount B i:=
  D.level_proxy
theorem winner_seen (i:Fin h):(D.field A).seen t (D.last (B.p i)) B.u:=by
  change D.level _≤(D.state A t (D.block _) _).card
  rw [D.block_last,D.level_last]
  exact Finset.card_pos.mpr ⟨_,D.mem_state.mpr ⟨rfl,B.pSeen i⟩⟩
theorem loser_seen {i} (g:D.Eligible B i):(D.field A).seen t (D.loser B i g) B.u:=by
  change D.level _≤(D.state A t (D.block _) _).card
  rw [D.loser_block,D.loser_level]; rfl
theorem no_middle (i:Fin h) {group:ℕ} (after:D.group (B.p i)< group) :
    D.state A t group ((D.field A).coord (D.last (B.p i))) ⊆ D.state A t group B.u:=by
  intro old hidden
  obtain ⟨eq,small⟩:=D.mem_state.mp hidden
  have outer:=D.group_lt_key (eq ▸ after)
  exact D.mem_state.mpr ⟨eq,B.clean i old outer (A.upper _ _ (D.last_coord _) small)⟩
theorem winner_clean (i:Fin h) {j:Fin D.total} (later:D.last (B.p i)< j)
    (active:(D.field A).seen t j ((D.field A).coord (D.last (B.p i)))) :
    (D.field A).seen t j B.u:=
  active.trans (Finset.card_le_card (D.no_middle B i (D.after_last later)))
theorem loser_moved {i} (g:D.Eligible B i) :
    ¬(D.field A).seen (t+1) (D.loser B i g) ((D.field A).coord (D.last (B.p i))):=by
  let group:=D.group (B.z i)
  let co:=(D.field A).coord (D.last (B.p i))
  let before:=D.state A t group B.u
  let after:=D.state A (t+1) group co
  have sub:after⊆before:=Finset.Subset.trans D.state_later (D.no_middle B i g.cross)
  have lost:B.z i∉after:=fun m=> B.moved i (A.upper _ _ (D.last_coord _) (D.mem_state.mp m).2)
  have strict:after⊂before:=Finset.ssubset_iff_of_subset sub |>.mpr ⟨B.z i,D.z_present B i,lost⟩
  have decrease:=Finset.card_lt_card strict
  change ¬D.level _≤(D.state A (t+1) (D.block _) co).card
  rw [D.loser_level,D.loser_block]
  exact not_le_of_gt decrease
theorem separated {i j:Fin h} (ig:D.Eligible B i) (ij:i< j) :
    D.loser B i ig< D.last (B.p j):=by
  classical
  have order:=B.apart i j ij
  have blocks:=D.groups_mono order.le
  rcases lt_or_eq_of_le blocks with lt|eq
  · exact D.block_lt_key (by simpa using lt)
  · have two:1< D.amount B i:=by
      apply Finset.one_lt_card.mpr
      exact ⟨_,D.z_present B i,_,D.mem_state.mpr ⟨eq.symm,B.pSeen j⟩,order.ne⟩
    change D.group (B.z i)*D.slots+(D.slots-D.amount B i) <
      D.group (B.p j)*D.slots+(D.slots-1)
    rw [eq]; have bound:=ig.few; omega
def transfer (S:Finset (Fin h)) (good:∀i∈S,D.Eligible B i) {dd:ℕ}
    (tall:d*h≤ dd*S.card):Batch (D.field A) dd t S.card where
  u:=B.u
  p i:=D.last (B.p (S.orderEmbOfFin rfl i))
  z i:=D.loser B (S.orderEmbOfFin rfl i) (good _ (Finset.orderEmbOfFin_mem ..))
  az i:=D.block_lt_key (by simp; exact (good _ (Finset.orderEmbOfFin_mem ..)).cross)
  apart _ _ ij:=D.separated B _ ((S.orderEmbOfFin rfl).strictMono ij)
  low i:=(good _ (Finset.orderEmbOfFin_mem ..)).threshold
  pSeen i:=D.winner_seen B _
  zSeen i:=D.loser_seen B _
  moved i:=D.loser_moved B _
  clean i _ lt active:=D.winner_clean B _ lt active
  shallow i:=(D.last_depth _ _ (A.upper _ _ (B.low _) (B.pSeen _))).trans ((B.shallow _).trans tall)
end Partition
end
end DequeSplay.ScalarMatching
end
/- BEGIN source module Splay.ScalarCrossings -/
section
variable {α β γ:Type _}
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section
namespace Partition
variable {n d t h:ℕ} {A:Field n} (D:Partition n) (B:Batch A d t h)
@[simp] theorem group_first {g} (ok:g< D.blocks):D.group (D.first g ok)=g:=by
  unfold group first; dsimp
  exact Nat.mul_div_cancel _ D.sizePos
def cross (i:Fin h):Prop:=D.group (B.p i)< D.group (B.z i)
def interior:Finset (Fin h):=univ.filter (fun i=> D.group (B.p i)=D.group (B.z i))
def below:Finset (Fin h):=by
  classical exact univ.filter (fun i=> D.cross B i ∧ (D.field A).coord (D.last (B.p i))< B.u)
def crowded:Finset (Fin h):=by
  classical exact univ.filter (fun i=> D.cross B i ∧ D.slots< D.amount B i)
def kept:Finset (Fin h):=by classical exact univ.filter (D.Eligible B)
@[simp] theorem mem_interior {i}:i∈D.interior B ↔ D.group (B.p i)=D.group (B.z i):=by
  classical simp [interior]
@[simp] theorem mem_below {i}:i∈D.below B ↔ D.cross B i ∧ (D.field A).coord (D.last (B.p i))< B.u:=by
  classical simp [below]
@[simp] theorem mem_crowded {i}:i∈D.crowded B ↔ D.cross B i ∧ D.slots< D.amount B i:=by
  classical simp [crowded]
@[simp] theorem mem_kept {i}:i∈D.kept B ↔ D.Eligible B i:=by classical simp [kept]
theorem ordered_groups {i j:Fin h} (lt:i< j):D.group (B.z i)≤ D.group (B.p j):=
  D.groups_mono (B.apart i j lt).le
theorem receiver_inj {i j:Fin h} (a:D.cross B i) (b:D.cross B j)
    (eq:D.group (B.z i)=D.group (B.z j)):i=j:=by
  rcases lt_trichotomy i j with lt|eq'|gt
  · exact ((D.ordered_groups B lt).not_gt (eq.symm ▸ b)).elim
  · exact eq'
  · exact ((D.ordered_groups B gt).not_gt (eq ▸ a)).elim
theorem below_cap:(D.below B).card≤1:=by
  apply card_le_one.mpr
  intro i mi j mj
  have rule:∀{i j},i∈D.below B → j∈D.below B → ¬i< j:=by
    intro i j ci cj lt
    obtain ⟨gap,_⟩:=(D.mem_below B).mp ci
    have failed:=((D.mem_below B).mp cj).2
    have across:=lt_of_lt_of_le gap (D.ordered_groups B lt)
    have larger:B.p i< D.first (D.group (B.p j)) (D.group_lt _):=
      D.group_lt_key (by simpa using across)
    have pos:A.coord (B.p i)≤(D.field A).coord (D.last (B.p j)):=by
      change A.coord _≤ A.coord (D.first (D.block _) _)
      simpa only [block_last] using A.sorted larger.le
    exact (not_lt_of_ge ((B.low i).trans pos)) failed
  exact le_antisymm (le_of_not_gt (rule mj mi)) (le_of_not_gt (rule mi mj))
theorem crowd_cap:(D.crowded B).card*D.slots≤ d*h:=by
  classical
  by_cases hp:h=0
  · subst h; have zero:D.crowded B=∅:=by ext i; exact i.elim0
    simp [zero]
  let rootIdx:Fin h:=⟨0,Nat.pos_of_ne_zero hp⟩
  let pool:=fun i:Fin h=> D.state A t (D.group (B.z i)) B.u
  have dis:∀i∈D.crowded B,∀j∈D.crowded B,i≠j → Disjoint (pool i) (pool j):=by
    intro i hi j hj ne
    apply disjoint_left.mpr; intro x xi xj
    exact ne (D.receiver_inj B ((D.mem_crowded B).mp hi).1 ((D.mem_crowded B).mp hj).1
      ((D.mem_state.mp xi).1.symm.trans (D.mem_state.mp xj).1))
  have sub:(D.crowded B).biUnion pool ⊆ A.cone t (B.p rootIdx):=by
    intro x m; obtain ⟨i,hi,xi⟩:=mem_biUnion.mp m
    have minIdx:rootIdx ≤ i:=Nat.zero_le _
    have groupLt:=(D.groups_mono (B.pStrict.monotone minIdx)).trans_lt ((D.mem_crowded B).mp hi).1
    obtain ⟨eq,yes⟩:=D.mem_state.mp xi
    exact Field.mem_cone.mpr ⟨(D.group_lt_key (by rw [eq]; exact groupLt)).le,A.upper _ _ (B.low _) yes⟩
  calc
    _ = ∑_i∈D.crowded B,D.slots:=by simp
    _ ≤ ∑i∈D.crowded B,(pool i).card:=
      sum_le_sum (fun i hi=>((D.mem_crowded B).mp hi).2.le)
    _ = ((D.crowded B).biUnion pool).card:=(Finset.card_biUnion dis).symm
    _ ≤ A.depth _ _:=card_le_card sub
    _ ≤ d*h:=B.shallow rootIdx
theorem cover :
    h≤(D.interior B).card+(D.below B).card+(D.crowded B).card+(D.kept B).card:=by
  classical
  let I:=D.interior B; let L:=D.below B; let C:=D.crowded B; let G:=D.kept B
  have sub:(univ:Finset (Fin h))⊆I∪L∪C∪G:=by
    intro i _
    simp only [mem_union]
    by_cases eq:D.group (B.p i)=D.group (B.z i)
    · exact .inl (.inl (.inl ((D.mem_interior B).mpr eq)))
    have cross:D.cross B i:=lt_of_le_of_ne (D.groups_mono (B.az i).le) eq
    by_cases early:(D.field A).coord (D.last (B.p i))< B.u
    · exact .inl (.inl (.inr ((D.mem_below B).mpr ⟨cross,early⟩)))
    by_cases crowd:D.slots< D.amount B i
    · exact .inl (.inr ((D.mem_crowded B).mpr ⟨cross,crowd⟩))
    exact .inr ((D.mem_kept B).mpr ⟨cross,le_of_not_gt early,le_of_not_gt crowd⟩)
  have size:=card_le_card sub
  have a:=card_union_le I L
  have b:=card_union_le (I∪L) C
  have c:=card_union_le (I∪L∪C) G
  simp only [card_univ,Fintype.card_fin] at size
  change h≤ I.card+L.card+C.card+G.card
  omega
end Partition
end
end DequeSplay.ScalarMatching
end
/- BEGIN source module Splay.ScalarLinear -/
section
variable {α β γ:Type _}
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section
namespace Partition
variable {n d:ℕ} (D:Partition n) (P:Program n d)
def enough (t:ℕ):=P.count t≤4*(D.kept (P.batch t)).card
instance enoughDecider (t:ℕ):Decidable (D.enough P t):=by unfold enough; infer_instance
def shrinkCount (t:ℕ):=if D.enough P t then (D.kept (P.batch t)).card else 0
def shrink:Program D.total (4*d) where
  field:=D.field P.field
  count:=D.shrinkCount P
  batch t:=by
    unfold shrinkCount
    split <;> rename_i enough
    · exact D.transfer (P.batch t) (D.kept (P.batch t))
        (fun _ m=>(D.mem_kept (P.batch t)).mp m) (by
          have h:=Nat.mul_le_mul_left d enough
          simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h)
    · exact Batch.empty _ _ _
private theorem estimate_row (dp:0< d) (slots:D.slots=16*d) (t:ℕ) :
    P.count t ≤ (if 0< P.count t then 16 else 0)+4*(P.locals D.size t).card+4*(D.shrink P).count t:=by
  classical
  let B:=P.batch t
  have split:=D.cover B
  have early:=D.below_cap B
  have crowd:=D.crowd_cap B
  rw [slots] at crowd
  have limit:(D.crowded B).card*16≤ P.count t:=by
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dp
    convert crowd using 1 <;> ring
  have eq:D.interior B=P.locals D.size t:=rfl
  rw [←eq]
  by_cases zero:P.count t=0
  · omega
  simp only [Nat.pos_of_ne_zero zero,ite_true]
  by_cases good:D.enough P t
  · have keep:(D.shrink P).count t=(D.kept B).card:=by simp [shrink,shrinkCount,good,B]
    change P.count t≤4*(D.kept B).card at good
    rw [keep]; omega
  · have empty:(D.shrink P).count t=0:=by simp [shrink,shrinkCount,good]
    have thin:4*(D.kept B).card< P.count t:=Nat.lt_of_not_ge good
    rw [empty]; omega
theorem estimate (dp:0< d) (slots:D.slots=16*d) (r:ℕ) :
    P.cost r≤256*d*n+4*(n*D.size)+4*(D.shrink P).cost r:=by
  classical
  have a:=sum_le_sum (s:=range r) (fun t _=> D.estimate_row P dp slots t)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at a
  have paid:(∑x∈range r,(if 0< P.count x then 16 else 0))=(P.paid r).card*16:=by
    simp [Program.paid,Finset.sum_ite]
  rw [paid] at a
  have b:=P.paid_bill dp r
  have c:=P.local_bill D.sizePos r
  change P.cost r≤_+_+4*(D.shrink P).cost r at a
  have scale:16*(16*d*n)=256*d*n:=by ring
  omega
end Partition
namespace Program
variable {n d:ℕ} (P:Program n d)
theorem crude (m:ℕ):P.cost m≤ n*(n+1):=by
  classical
  have each (t:ℕ):P.locals (n+1) t=univ:=by
    ext i; simp [locals,Nat.div_eq_of_lt (by have:=((P.batch t).p i).isLt; omega:((P.batch t).p i).val< n+1),
      Nat.div_eq_of_lt (by have:=((P.batch t).z i).isLt; omega:((P.batch t).z i).val< n+1)]
  have h:=P.local_bill (show 0< n+1 by omega) m
  simpa [cost,each] using h
theorem linear (dp:0< d) (m:ℕ):P.cost m≤200000*d*n:=by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases tiny:n<32768*d
    · have:=P.crude m
      exact le_trans this (by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_right n (by omega))
    · let D:Partition n:=⟨32768*d,16*d,by omega,by omega,by omega⟩
      have nn:0< n:=D.npos
      have sizeEq:D.size=32768*d:=rfl
      have slotsEq:D.slots=16*d:=rfl
      have shrink:1024*D.total≤ n:=by
        have div:=Nat.div_mul_le_self (n-1) D.size
        have bound:D.blocks * D.size≤2*n:=by
          unfold Partition.blocks
          rw [Nat.add_mul,Nat.one_mul]
          omega
        have mult:2*(1024*D.total)=D.blocks*D.size:=by
          unfold Partition.total; rw [slotsEq,sizeEq]; ring
        omega
      have less:D.total< n:=by omega
      have recur:=ih D.total less (D.shrink P) (by omega:0<4*d)
      have first:=D.estimate P dp slotsEq m
      have small:=Nat.mul_le_mul_left (200000*d) shrink
      rw [sizeEq] at first
      nlinarith
end Program
end
end DequeSplay.ScalarMatching
end
/- BEGIN source module Splay.SnapshotField -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open Forest Finset ScalarMatching
noncomputable section
abbrev initialKeys (H:Trace) (u:Nat):=(H.atTime u).roots
def keyAt (H:Trace) (u:Nat) (i:Fin (H.initialKeys u).length):=(H.initialKeys u)[i.val]
def keyIndex (H:Trace) (u x:Nat) (m:x∈H.initialKeys u):Fin (H.initialKeys u).length:=
  ⟨(H.initialKeys u).idxOf x,List.idxOf_lt_length_iff.mpr m⟩
@[simp] theorem at_index {H:Trace} {u x:Nat} (m:x∈H.initialKeys u) :
    H.keyAt u (H.keyIndex u x m)=x:=by simp [keyAt,keyIndex]
theorem key_strict (H:Trace) (u:Nat) (v:u≤ H.n):StrictMono (H.keyAt u):=by
  intro i j lt
  exact (roots_ordered (H.ordered _ v)).rel_getElem_of_lt i.isLt j.isLt lt
def snapshotField (H:Trace) (u:Nat) (valid:u≤ H.n):Field (H.initialKeys u).length where
  coord:=H.keyAt u
  sorted:=(H.key_strict u valid).monotone
  seen t j a:=let x:=H.keyAt u j
    x≤ a ∨ t< u ∨ (t≤ H.n ∧ H.Follow u t x ∧ (H.atTime t).Reaches x a)
  upper:=by
    intro t j a b ab h
    rcases h with h|h|⟨v,fol,reach⟩
    · exact .inl (h.trans ab)
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨v,fol,reach.mono ab⟩)
  later:=by
    intro t j a h
    rcases h with h|h|⟨val,fol,reach⟩
    · exact .inl h
    · exact .inr (.inl (by omega))
    · by_cases early:t< u
      · exact .inr (.inl early)
      have ux:u≤ t:=by omega
      have age:=H.live_before_death val reach.key
      have alive:=H.survives_until ux (by omega) (root_mem fol.1) (by omega)
      have prev:H.Follow u t (H.keyAt u j):=⟨fol.1,fun s us st=> fol.2 s us (by omega)⟩
      have none:=fol.2 t ux (by omega)
      exact .inr (.inr ⟨by omega,prev,(H.step t (by omega)).extent_step (H.ordered _ (by omega)) alive none reach⟩)
theorem cutPair_geometry {H:Trace} {u t:Nat} (valid:t< H.n) (_uValid:u≤ H.n)
    {p z:Nat} (paid:(p,z)∈H.cutPairs u t) :
    u≤ t ∧ H.op t=.pop t ∧ t< p ∧ p< z ∧
    p∈(H.atTime t).roots ∧ z∈(H.atTime t).roots ∧ H.Follow u t p ∧ H.Follow u t z:=by
  obtain ⟨ut,pair,pf,zf⟩:=mem_cutPairs.mp paid
  obtain ⟨op,edge⟩:=H.capture_installs valid pair
  have next:=(H.atTime (t+1)).edge_labels edge
  have late:=H.live_before_death (by omega) next.1
  obtain ⟨pVis,zVis,pz,_⟩:=(H.capture_path pair).interior (H.ordered _ (by omega))
  exact ⟨ut,op,by omega,pz,pVis,zVis,pf,zf⟩
theorem cutPairs_shape {H:Trace} {u t} {C s:Forest} (time:u≤ t)
    (op:H.op t=.pop t) (shape:H.atTime t=cons t C s) :
    H.cutPairs u t=s.links.filter (fun p=> by classical exact decide (H.Follow u t p.1 ∧ H.Follow u t p.2)):=by
  classical simp [cutPairs,time,pairs,op,shape]
theorem paid_ordinal {H:Trace} {u t} (time:u≤ t) (valid:t< H.n) (op:H.op t=.pop t)
    {C s:Forest} (shape:H.atTime t=cons t C s) :
    (H.cutPairs u t).Pairwise (fun p q=> p.2< q.1):=by
  classical
  rw [cutPairs_shape time op shape]
  have ord:=H.ordered t (by omega)
  rw [shape] at ord
  exact (links_ordered (List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.1).sublist (List.filter_sublist ..)
theorem cone_member {H:Trace} {u t p z} (uv:u≤ H.n) (tv:t< H.n)
    (pair:(p,z)∈H.cutPairs u t) {i:Fin (H.initialKeys u).length}
    (hit:i∈(H.snapshotField u uv).cone t (H.keyIndex u p (mem_cutPairs.mp pair).2.2.1.1)) :
    H.Follow u t (H.keyAt u i) ∧ H.keyAt u i∈(H.atTime t).roots ∧ t< H.keyAt u i:=by
  obtain ⟨ut,_,tp,_,pVis,_,pf,_⟩:=cutPair_geometry tv uv pair
  obtain ⟨index,seen⟩:=Field.mem_cone.mp hit
  have ge:=(H.key_strict u uv).monotone index
  simp only [at_index] at ge
  change H.keyAt u i≤ H.keyAt u (H.keyIndex u p _) ∨ _ at seen
  simp only [at_index] at seen
  by_cases eq:p=H.keyAt u i
  · simpa [←eq] using (show H.Follow u t p ∧ p∈(H.atTime t).roots ∧ t< p from ⟨pf,pVis,tp⟩)
  have bigger:p< H.keyAt u i:=lt_of_le_of_ne ge eq
  rcases seen with self|early|⟨_,fol,reach⟩
  · omega
  · omega
  · change (H.atTime t).Reaches _ (H.keyAt u (H.keyIndex u p _)) at reach
    rw [at_index] at reach
    exact ⟨fol,outer_visible (H.ordered _ (by omega)) pVis bigger reach,by omega⟩
end
end DequeSplay.Trace
end
/- BEGIN source module Splay.SnapshotBatch -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open Forest Finset ScalarMatching
noncomputable section
theorem source_visible {H:Trace} {u t p z} (uv:u≤ H.n) (tv:t< H.n)
    (pair:(p,z)∈H.cutPairs u t):t∈(H.atTime t).roots:=by
  have op:=(cutPair_geometry tv uv pair).2.1
  have row:=H.step t tv
  rw [op] at row
  obtain ⟨_,C,s,eq,_⟩:=row.next_pop
  simp [eq,roots]
theorem shallow_depth {H:Trace} {u t p z} (uv:u≤ H.n) (tv:t< H.n)
    (pair:(p,z)∈H.cutPairs u t) :
    (H.snapshotField u uv).depth t (H.keyIndex u p (mem_cutPairs.mp pair).2.2.1.1)
      ≤2*(H.cutPairs u t).length+2:=by
  classical
  obtain ⟨ut,op,_⟩:=cutPair_geometry tv uv pair
  have row:=H.step t tv
  rw [op] at row
  obtain ⟨_,C,s,shape,_⟩:=row.next_pop
  let paying:=(H.snapshotField u uv).cone t (H.keyIndex u p (mem_cutPairs.mp pair).2.2.1.1)
  let track:=fun x=> decide (H.Follow u t x)
  let followed:=s.roots.filter track
  have inclusion:paying.image (H.keyAt u) ⊆ followed.toFinset:=by
    intro x m; obtain ⟨j,q,rfl⟩:=mem_image.mp m
    obtain ⟨fol,m,lt⟩:=cone_member uv tv pair q
    rw [shape] at m
    have old:H.keyAt u j∈s.roots:=(List.mem_cons.mp m).resolve_left (Nat.ne_of_gt lt)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨old,by simpa [track] using fol⟩)
  have bound:=card_le_card inclusion
  rw [card_image_of_injective _ (H.key_strict u uv).injective] at bound
  have order:=H.ordered t (by omega)
  rw [shape] at order
  have tail:=(List.pairwise_append.mp (List.pairwise_cons.mp order).2).2.1
  have subtree:s.roots⊆(H.atTime t).roots:=by rw [shape]; intro x m; simp [roots,m]
  have intv:Interval (fun x=> track x=true) s.roots:=by
    intro x xm y ym z zm xy yz a b
    have:=H.follow_between ut (by omega) xy yz (of_decide_eq_true a) (of_decide_eq_true b)
      (subtree xm) (subtree ym) (subtree zm)
    simpa [track] using this
  have residual:=interval_count tail track intv
  have same:=cutPairs_shape ut op shape
  have c:s.links.filter (fun a=> track a.1 && track a.2)=H.cutPairs u t:=by
    rw [same]; simp [track]
  rw [c] at residual
  exact le_trans bound (le_trans (List.toFinset_card_le followed) residual)
def batchAt (H:Trace) (u:Nat) (uv:u≤ H.n) (t:ℕ) (tv:t< H.n) :
    Batch (H.snapshotField u uv) 4 t (H.cutPairs u t).length:=by
  classical
  let links:=H.cutPairs u t
  let entry:=fun i:Fin links.length=> links[i.val]
  have occ (i:Fin links.length):entry i∈H.cutPairs u t:=List.getElem_mem ..
  let p:=fun i:Fin links.length => H.keyIndex u (entry i).1 (mem_cutPairs.mp (occ i)).2.2.1.1
  let z:=fun i:Fin links.length => H.keyIndex u (entry i).2 (mem_cutPairs.mp (occ i)).2.2.2.1
  have pval (i:Fin links.length):H.keyAt u (p i)=(entry i).1:=at_index _
  have zval (i:Fin links.length):H.keyAt u (z i)=(entry i).2:=at_index _
  refine ⟨t,p,z,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; apply (H.key_strict u uv).lt_iff_lt.mp
    rw [pval,zval]; exact (cutPair_geometry tv uv (occ i)).2.2.2.1
  · intro i j ij; apply (H.key_strict u uv).lt_iff_lt.mp
    rw [zval,pval]
    obtain ⟨ut,op,_⟩:=cutPair_geometry tv uv (occ i)
    have row:=H.step t tv; rw [op] at row
    obtain ⟨_,C,s,shape,_⟩:=row.next_pop
    exact (paid_ordinal ut tv op shape).rel_getElem_of_lt i.isLt j.isLt ij
  · intro i
    change t≤ H.keyAt u (p i)
    rw [pval]; exact (cutPair_geometry tv uv (occ i)).2.2.1.le
  · intro i
    change _ ∨ t< u ∨ _
    right; right; rw [pval]
    obtain ⟨ut,op,tp,pz,pr,zr,pf,zf⟩:=cutPair_geometry tv uv (occ i)
    exact ⟨tv.le,pf,.inl ⟨pr,t,source_visible uv tv (occ i),le_rfl⟩⟩
  · intro i
    change _ ∨ t< u ∨ _
    right; right; rw [zval]
    obtain ⟨ut,op,tp,pz,pr,zr,pf,zf⟩:=cutPair_geometry tv uv (occ i)
    exact ⟨tv.le,zf,.inl ⟨zr,t,source_visible uv tv (occ i),le_rfl⟩⟩
  · intro i
    change ¬(H.keyAt u (z i)≤ H.keyAt u (p i) ∨ t+1< u ∨ _)
    rw [pval,zval]
    obtain ⟨ut,_,_,pz,_⟩:=cutPair_geometry tv uv (occ i)
    change (entry i).1<(entry i).2 at pz
    rintro (eq|lt|⟨_,_,reach⟩)
    · exact (not_le_of_gt pz) eq
    · omega
    · have edge:=(H.capture_installs tv (mem_cutPairs.mp (occ i)).2.1).2
      change (H.atTime (t+1)).Reaches _ (H.keyAt u (p i)) at reach
      rw [pval] at reach
      exact edge_blocks (H.ordered (t+1) (by omega)) edge reach
  · intro i j ij atP
    have inside:j∈(H.snapshotField u uv).cone t (p i):=Field.mem_cone.mpr ⟨ij.le,atP⟩
    obtain ⟨fol,visible,_⟩:=cone_member uv tv (occ i) inside
    exact .inr (.inr ⟨tv.le,fol,.inl ⟨visible,t,source_visible uv tv (occ i),le_rfl⟩⟩)
  · intro i
    have depth:=shallow_depth uv tv (occ i)
    change (H.snapshotField u uv).depth t (p i)≤4*links.length
    change (H.snapshotField u uv).depth t (p i)≤2*links.length+2 at depth
    have pos:i.val< links.length:=i.isLt
    omega
end
end DequeSplay.Trace
end
/- BEGIN source module Splay.SnapshotLinear -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open ScalarMatching Finset
noncomputable section
def snapshotProgram (H:Trace) (u:Nat) (uv:u≤ H.n):Program (H.initialKeys u).length 4 where
  field:=H.snapshotField u uv
  count t:=if t< H.n then (H.cutPairs u t).length else 0
  batch t:=by
    split <;> rename_i v
    · exact H.batchAt u uv t v
    · exact Batch.empty _ _ _
private theorem range_sum (f:Nat→ Nat) (n:Nat) :
    ((List.range n).map f).sum=∑i∈Finset.range n,f i:=by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
theorem cut_cost_le (H:Trace) (u:Nat) (uv:u≤ H.n) :
    H.cutCost u≤800000*(H.atTime u).roots.length:=by
  have bound:=(H.snapshotProgram u uv).linear (by decide) H.n
  unfold Program.cost at bound
  unfold cutCost
  rw [range_sum]
  calc
    _ = ∑i∈Finset.range H.n,(H.snapshotProgram u uv).count i:=by
      apply Finset.sum_congr rfl
      intro i hi
      simp [snapshotProgram,Finset.mem_range.mp hi]
    _ ≤ _:=bound
end
end DequeSplay.Trace
end
/- BEGIN source module Splay.CohortBudgetNongrowth -/
section
variable {α β γ:Type _}
namespace DequeSplay
open CohortBudget ReceiptGrid
namespace Trace
noncomputable def shortMarks (H:Trace) (k:Nat):Finset H.Receipt:=by
  classical
  exact H.nonGrowReceipts.filter (fun e => e.trueLag< k)
namespace ReceiptSites
variable {H:Trace}
noncomputable def rawRows (E:Finset H.Receipt) (k:Nat)
    (short:∀e∈E,e.trueLag< k):H.ReceiptRows k H.n where
  entries:=sortedRow E
  owner _ _ m:=(sorted_mem.mp m).2
  order:=sorted_order E
  activity _ e _:=H.activity_le e.target
  lag s e m:=by
    classical
    let ls:=(sortedRow E s).filter (fun b => decide (e.date< b.acquire ∧ b.acquire< e.acquire))
    have nodup:ls.Nodup:=(sorted_unique E s).filter _
    have bounded:ls.length ≤ e.trueLag:=by
      rw [← List.toFinset_card_of_nodup nodup]
      apply Finset.card_le_card_of_injOn (s:=ls.toFinset) (t:=e.lagRows) Receipt.acquire
      · intro a h
        obtain ⟨mr,num⟩:=List.mem_filter.mp (List.mem_toFinset.mp h)
        have cmp:=of_decide_eq_true num
        have own:=(sorted_mem.mp mr).2.trans (sorted_mem.mp m).2.symm
        obtain ⟨c,d⟩:=cmp
        exact e.lagRows_iff.mpr ⟨lt_trans a.before a.valid,c,d,a.target,own ▸ a.pair⟩
      · intro a ma b mb eq
        have u:=(sorted_mem.mp (List.mem_filter.mp (List.mem_toFinset.mp ma)).1).2
        have v:=(sorted_mem.mp (List.mem_filter.mp (List.mem_toFinset.mp mb)).1).2
        exact a.equal_of_acquire b (u.trans v.symm) eq
    exact lt_of_le_of_lt bounded (short e (sorted_mem.mp m).1)
theorem rawRowNames (E:Finset H.Receipt) (s:Nat) :
    ((sortedRow E s).map Receipt.target).Nodup:=by
  apply List.pairwise_map.mpr
  apply (sorted_unique E s).imp_of_mem
  intro a b ma mb neq same
  exact neq (a.same_pair b ((sorted_mem.mp ma).2.trans (sorted_mem.mp mb).2.symm) same)
theorem sorted_length (E:Finset H.Receipt) (s:Nat) :
    (sortedRow E s).length=(E.filter (fun e=> e.donor=s)).card:=by
  classical
  rw [←List.toFinset_card_of_nodup (sorted_unique E s)]
  congr 1
  ext a
  simp [sorted_mem]
end ReceiptSites
theorem shortMarks_count (H:Trace) (k:Nat) :
    (H.shortMarks k).card ≤ (1+2*ReceiptRows.rectCoeff k)*(2*H.n):=by
  classical
  let E:=H.shortMarks k
  have short:∀ e∈E,e.trueLag< k:=fun e m => (Finset.mem_filter.mp m).2
  let L:=ReceiptSites.rawRows E k short
  have uq:∀p< H.n,((L.entries p).map Receipt.target).Nodup:=fun p _=> ReceiptSites.rawRowNames E p
  have each (p:Nat):(L.nonGrowingMarks p).length = (E.filter (fun e=> e.donor=p)).card:=by
    have no:L.nonGrowingMarks p = L.entries p:=by
      apply List.filter_eq_self.mpr
      intro e m
      obtain ⟨mem,owner⟩:=ReceiptSites.sorted_mem.mp m
      have low:=(Finset.mem_filter.mp ((Finset.mem_filter.mp mem).1:e∈H.nonGrowReceipts)).2
      simpa only [decide_eq_true_eq,←owner] using low
    rw [no]
    exact ReceiptSites.sorted_length E p
  have partition:bill (List.range H.n) (fun p=>(E.filter (fun t=> t.donor=p)).card)=E.card:=by
    let f:=fun (p:Nat) => (E.filter (fun t=> t.donor=p)).card
    have rangeEq:(List.range H.n).toFinset = Finset.range H.n:=by ext v; simp
    have sum:=List.sum_toFinset f (List.nodup_range (n:=H.n))
    rw [rangeEq] at sum
    change ((List.range H.n).map f).sum=E.card
    rw [←sum]
    exact (Finset.card_eq_sum_card_fiberwise (f:=Receipt.donor) (s:=E) (t:=Finset.range H.n)
      (fun e _ => Finset.mem_range.mpr e.valid)).symm
  have fee:=L.nonGrowing_total uq
  simp_rw [each] at fee
  rw [partition] at fee
  exact fee
theorem raw_nongrowth_small_of_cut (B:Nat)
    (tariff:∀(H:Trace) u,u< H.n → H.cutCost u ≤ B*(H.atTime u).roots.length) :
    Small (fun H:Trace => bill H.rawPairs (nongrowth (rank H.activity))) Trace.cost Trace.n:=by
  classical
  intro b
  let k:=(2*B+1)*(b+1)
  let C:=b*(1+2*(1+2*ReceiptRows.rectCoeff k))+1
  refine ⟨C,fun H=>?_⟩
  let big:=H.nonGrowReceipts.filter (fun e=>¬e.trueLag< k)
  let small:=H.shortMarks k
  have split:small.card+big.card=H.nonGrowReceipts.card:=
    Finset.card_filter_add_card_filter_not _
  have lag:big.card*k ≤ (2*B)*(H.cost+H.n):=by
    have bill:=Finset.card_nsmul_le_sum big Receipt.trueLag k (fun x m => by
      have n:=(Finset.mem_filter.mp m).2
      omega)
    exact bill.trans (H.actual_lag_via_cut big B (tariff H))
  have long:b*big.card ≤ H.cost+H.n:=by
    have bnd:(2*B+1)*b ≤ k:=by dsimp [k]; nlinarith
    have v:=(Nat.mul_le_mul_left big.card bnd).trans lag
    have w:(2*B+1)*(b*big.card)≤(2*B+1)*(H.cost+H.n):=by
      nlinarith only [v,Nat.zero_le H.cost,Nat.zero_le H.n]
    exact Nat.le_of_mul_le_mul_left w (by omega)
  have short:=H.shortMarks_count k
  change small.card ≤ (1+2*ReceiptRows.rectCoeff k)*(2*H.n) at short
  have pool:=H.raw_nongrowth_le
  have w:bill H.rawPairs (nongrowth (rank H.activity)) ≤ H.n+small.card+big.card:=by omega
  have y:=Nat.mul_le_mul_left b w
  have s:=Nat.mul_le_mul_left b short
  change b*bill H.rawPairs (nongrowth (rank H.activity)) ≤ H.cost+C*H.n
  dsimp only [C]
  nlinarith only [y,s,long]
theorem raw_nongrowth_small :
    Small (fun H:Trace => bill H.rawPairs (nongrowth (rank H.activity))) Trace.cost Trace.n:=
  raw_nongrowth_small_of_cut 800000 (fun H u hu=> H.cut_cost_le u (Nat.le_of_lt hu))
end Trace
end DequeSplay
end
/- BEGIN source module Splay.CohortBudgetColumns -/
section
variable {α β γ:Type _}
namespace DequeSplay
open CohortBudget
namespace Trace
def HasOwner (H:Trace) (y p:Nat):=∃e:H.Receipt,e.donor=p ∧ e.target=y
noncomputable def owners (H:Trace) (y:Nat):List Nat:=by
  classical
  exact (List.range H.n).filter (fun p=> decide (H.HasOwner y p))
noncomputable def ownerColumns (H:Trace):List (Nat×List Nat):=
  (List.range H.n).map (fun y=>(y,H.owners y))
theorem owner_mem (H:Trace) {p y}:p∈H.owners y ↔ H.HasOwner y p:=by
  classical
  simp only [owners,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine ⟨And.right,fun hp=>⟨?_,hp⟩⟩
  obtain ⟨e,rfl,_⟩:=hp
  exact e.valid
theorem owner_order (H:Trace) (y:Nat):(H.owners y).Pairwise (·<·):=
  List.pairwise_lt_range.filter _
theorem owner_target_bound {H:Trace} (e:H.Receipt):e.target < H.n:=by
  have live:=Forest.root_mem e.released
  have valid:=e.valid
  exact (H.exact_death (by omega:e.donor+1≤ H.n) live).1
theorem owners_length (H:Trace) (y:Nat) :
    (H.owners y).length=((Finset.univ:Finset H.Receipt).filter (fun e=> e.target=y)).card:=by
  classical
  let E:=(Finset.univ:Finset H.Receipt).filter (fun e=> e.target=y)
  have nd:(H.owners y).Nodup:=(H.owner_order y).imp Nat.ne_of_lt
  have same:(H.owners y).toFinset=E.image Receipt.donor:=by
    ext p
    simp only [List.mem_toFinset,H.owner_mem,HasOwner,E,Finset.mem_image,Finset.mem_filter,
      Finset.mem_univ,true_and]
    aesop
  rw [←List.toFinset_card_of_nodup nd,same]
  apply Finset.card_image_of_injOn
  intro a ma b mb donor
  exact a.same_pair b donor ((Finset.mem_filter.mp ma).2.trans (Finset.mem_filter.mp mb).2.symm)
theorem owner_mass (H:Trace):columnMass H.ownerColumns=Fintype.card H.Receipt:=by
  classical
  let f:=fun p => ((Finset.univ:Finset H.Receipt).filter (fun e=> e.target=p)).card
  have rangeEq:(List.range H.n).toFinset=Finset.range H.n:=by ext v; simp
  have ls:=List.sum_toFinset f (List.nodup_range (n:=H.n))
  rw [rangeEq] at ls
  have counts:=Finset.card_eq_sum_card_fiberwise (f:=Receipt.target)
    (s:=(Finset.univ:Finset H.Receipt)) (t:=Finset.range H.n)
    (fun e _ => Finset.mem_range.mpr (owner_target_bound e))
  simp only [Finset.card_univ] at counts
  rw [columnMass,ownerColumns,bill_map]
  simp_rw [H.owners_length]
  exact ls.symm.trans counts.symm
theorem owner_end_fee (H:Trace) :
    bill H.ownerColumns (fun c=>1+rank H.activity c.1) ≤ 2*H.n:=by
  rw [ownerColumns,bill_map]
  apply Nat.le_trans _ H.activity_budget
  apply bill_mono
  intro y _
  have lt:(1+H.activity y).log2<1+H.activity y:=(Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self
  change 1+(1+H.activity y).log2 ≤ 1+H.activity y
  omega
structure OwnerTransition (H:Trace) (s:OwnerStep):Prop where
  old:H.HasOwner s.target s.old
  next:H.HasOwner s.target s.next
  increasing:s.old< s.next
  no_middle:∀p,s.old< p → p< s.next → ¬H.HasOwner s.target p
private theorem adj_sorted {xs:List Nat} (ord:xs.Pairwise (·<·)) (p q:Nat) :
    (p,q)∈adj xs ↔ p∈xs ∧ q∈xs ∧ p< q ∧ ∀z∈xs,p< z → z< q → False:=by
  induction xs using adj.induct with
  | case1 => simp [adj]
  | case2 => simp [adj]; omega
  | case3 a b bs ih =>
    have head:=(List.pairwise_cons.mp ord).1
    have tail:=(List.pairwise_cons.mp ord).2
    have next:=(List.pairwise_cons.mp tail).1
    rw [adj,List.mem_cons,ih tail]
    simp only [Prod.mk.injEq,List.mem_cons] at *
    constructor
    · rintro (⟨rfl,rfl⟩|⟨pm,qm,lt,cut⟩)
      · refine ⟨Or.inl rfl,Or.inr (.inl rfl),head _ (.inl rfl),?_⟩
        intro z mem az zb
        rcases mem with rfl|(rfl|mem) <;> first | omega | exact (Nat.not_lt_of_ge (Nat.le_of_lt (next z mem))) zb
      · refine ⟨Or.inr pm,Or.inr qm,lt,?_⟩
        rintro z (rfl|mem) pz zq
        · have:=head _ pm; omega
        · exact cut _ mem pz zq
    · rintro ⟨pm,qm,lt,cut⟩
      rcases pm with rfl|pm
      · rcases qm with rfl|(rfl|qm)
        · omega
        · exact .inl ⟨rfl,rfl⟩
        · exact (cut b (.inr (.inl rfl)) (head _ (.inl rfl)) (next _ qm)).elim
      · rcases qm with rfl|qm
        · have:=head _ pm; omega
        · exact .inr ⟨pm,qm,lt,fun z mz=> cut z (.inr mz)⟩
theorem owner_step_iff (H:Trace) (s:OwnerStep) :
    s∈steps H.ownerColumns ↔ H.OwnerTransition s:=by
  constructor
  · intro m
    obtain ⟨c,mc,w⟩:=List.mem_flatMap.mp m
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp mc
    obtain ⟨⟨p,q⟩,pq,rfl⟩:=List.mem_map.mp w
    obtain ⟨a,b,lt,mid⟩:=(adj_sorted (H.owner_order y) p q).mp pq
    exact ⟨H.owner_mem.mp a,H.owner_mem.mp b,lt,fun z l r own=> mid z (H.owner_mem.mpr own) l r⟩
  · rintro ⟨old,next,lt,none⟩
    obtain ⟨e,ep,ey⟩:=old
    have valid:=owner_target_bound e
    apply List.mem_flatMap.mpr
    refine ⟨(s.target,H.owners s.target),List.mem_map.mpr ⟨s.target,List.mem_range.mpr (by omega),rfl⟩,?_⟩
    apply List.mem_map.mpr
    refine ⟨(s.old,s.next),?_,rfl⟩
    exact (adj_sorted (H.owner_order s.target) _ _).mpr
      ⟨H.owner_mem.mpr ⟨e,ep,ey⟩,H.owner_mem.mpr next,lt,fun z mz l r=> none z l r (H.owner_mem.mp mz)⟩
private theorem adj_snd (xs:List Nat):(adj xs).map Prod.snd = xs.tail:=by
  induction xs using adj.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b bs ih => simpa [adj] using congrArg (List.cons b) ih
theorem current_nodup (H:Trace) :
    ((steps H.ownerColumns).map OwnerStep.current).Nodup:=by
  let block:=fun y => ((H.owners y).tail.map (fun p=>(p,y)))
  have same (y:Nat) :
      ((adj (H.owners y)).map (fun e=>(e.2,y)))=block y:=by
    dsimp [block]
    rw [←adj_snd,List.map_map]
    rfl
  have eq:(steps H.ownerColumns).map OwnerStep.current = (List.range H.n).flatMap block:=by
    simp only [steps,ownerColumns,List.flatMap_map,List.map_flatMap,List.map_map,
      Function.comp_def,OwnerStep.current]
    rw [show (fun y => (adj (H.owners y)).map (fun e=>(e.2,y))) = block from funext same]
  rw [eq]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro y _
    apply List.pairwise_map.mpr
    apply ((H.owner_order y).sublist (List.tail_sublist _)).imp
    intro p q lt eq
    exact (Nat.ne_of_lt lt) (Prod.mk.inj eq).1
  · apply List.pairwise_lt_range.imp
    intro x y lt a ma b mb eq
    obtain ⟨p,_,rfl⟩:=List.mem_map.mp ma
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp mb
    exact (Nat.ne_of_lt lt) (Prod.mk.inj eq).2
theorem steps_nodup (H:Trace):(steps H.ownerColumns).Nodup:=
  H.current_nodup.of_map _
theorem current_subperm (H:Trace) :
    ((steps H.ownerColumns).map OwnerStep.current).Subperm H.rawPairs:=by
  apply H.current_nodup.subperm
  intro p m
  obtain ⟨s,ms,rfl⟩:=List.mem_map.mp m
  obtain ⟨e,d,t⟩:=((H.owner_step_iff s).mp ms).next
  have cap:=e.pair
  rw [d,t] at cap
  exact List.mem_flatMap.mpr ⟨e.acquire,List.mem_range.mpr (lt_trans e.before e.valid),cap⟩
structure ReleaseFamily (H:Trace) where
  atDonor:Nat→ Release
  donor:∀p,p< H.n → (atDonor p).donor=p
  children:∀p,p< H.n → (atDonor p).children.length ≤
    ((Finset.univ:Finset H.Receipt).filter (fun e=> e.donor=p)).card
  roundCount:∀p,p< H.n → (atDonor p).rounds.length≤1+(1+(atDonor p).children.length).log2
noncomputable def ReleaseFamily.account {H:Trace} (F:H.ReleaseFamily):Account where
  input:=2*H.n
  raw:=H.rawPairs
  columns:=H.ownerColumns
  releases:=(List.range H.n).map F.atDonor
  far:=H.activity
  height:=rank H.activity
  power _:=Nat.log2_self_le (by omega)
  population:=by
    rw [bill_map]
    apply Nat.le_trans _ H.activity_budget
    apply bill_mono
    intro p m
    simp [F.donor p (List.mem_range.mp m)]
  childMass:=by
    rw [bill_map]
    apply Nat.le_trans (bill_mono (fun p m => F.children p (List.mem_range.mp m))) _
    apply Nat.le_trans _ H.all_receipts_cost.1
    let f:=fun p=>((Finset.univ:Finset H.Receipt).filter (fun e=> e.donor=p)).card
    have rangeEq:(List.range H.n).toFinset=Finset.range H.n:=by ext v; simp
    have ls:=List.sum_toFinset f (List.nodup_range (n:=H.n))
    rw [rangeEq] at ls
    have cnt:=Finset.card_eq_sum_card_fiberwise (f:=Receipt.donor) (s:=(Finset.univ:Finset H.Receipt))
      (t:=Finset.range H.n) (fun e _=> Finset.mem_range.mpr e.valid)
    simp only [Finset.card_univ] at cnt
    exact Nat.le_of_eq (ls.symm.trans cnt.symm)
  roundCount r m:=by
    obtain ⟨p,mp,rfl⟩:=List.mem_map.mp m
    exact F.roundCount p (List.mem_range.mp mp)
  columnEnds:=by have a:=H.owner_end_fee; omega
  nonpersistent:=by have b:=H.all_receipts_cost.2; rw [H.owner_mass]; omega
theorem ReleaseFamily.raw_small (fs:(H:Trace)→ H.ReleaseFamily) :
    Small (fun H=>(fs H).account.nonGrowth) (fun H=>(fs H).account.work)
      (fun H=>(fs H).account.input):=by
  intro b
  obtain ⟨C,estimate⟩:=raw_nongrowth_small b
  refine ⟨C,fun H=>?_⟩
  change b*bill H.rawPairs (nongrowth (rank H.activity)) ≤ H.rawPairs.length+C*(2*H.n)
  rw [H.rawPairs_length]
  exact (estimate H).trans (Nat.add_le_add_left (Nat.mul_le_mul_left C (by omega)) _)
end Trace
end DequeSplay
end
/- BEGIN source module Splay.CohortMatching -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest
def advance (b:Bool):List α→ Bool
  | [] => b
  | _::xs => advance (!b) xs
def keep (b:Bool):List α→ List α
  | [] => []
  | x::xs => if b then x::keep (!b) xs else keep (!b) xs
def matchRow:Bool→ List α→ List (α×α)
  | _,[] => []
  | false,_::xs => matchRow true xs
  | true,[_] => []
  | true,x::y::xs => (x,y)::matchRow true xs
def trimHead (b:Bool) (xs:List α):=if b then [] else xs.take 1
theorem keep_append (b:Bool) (xs ys:List α) :
    keep b (xs++ys) = keep b xs++keep (advance b xs) ys:=by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => cases b <;> simp [keep,advance,ih]
theorem keep_sublist (b:Bool) (xs:List α):(keep b xs).Sublist xs:=by
  induction xs generalizing b with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    cases b
    · exact (ih _).cons x
    · exact (ih _).cons_cons x
theorem keep_length (b:Bool) (xs:List α) :
    (keep b xs).length=(xs.length+(if b then 1 else 0))/2:=by
  induction xs generalizing b with
  | nil => cases b <;> simp [keep]
  | cons x xs ih => cases b <;> simp [keep,ih] <;> omega
theorem keep_bounds (b:Bool) (xs:List α) :
    xs.length/2 ≤ (keep b xs).length ∧ (keep b xs).length≤(xs.length+1)/2:=by
  rw [keep_length]; cases b <;> simp <;> omega
def consecutive:List α→ List (α×α)
  | [] | [_] => []
  | a::b::xs => (a,b)::consecutive (b::xs)
theorem match_adj (b:Bool) (xs:List Nat) :
    (matchRow b xs).Sublist (consecutive xs):=by
  induction b,xs using matchRow.induct with
  | case1 b => simp [matchRow,consecutive]
  | case2 x xs ih =>
    cases xs with
    | nil => simp [matchRow,consecutive]
    | cons y ys => exact ih.cons _
  | case3 => simp [matchRow,consecutive]
  | case4 x y xs ih =>
    cases xs with
    | nil => simp [matchRow,consecutive]
    | cons z zs => exact (ih.cons _).cons_cons _
theorem match_front (b:Bool) (xs ys:List α) :
    (matchRow b xs).Sublist (matchRow b (xs++ys)):=by
  induction b,xs using matchRow.induct with
  | case1 => simp [matchRow]
  | case2 _ _ ih => exact ih
  | case3 => simp [matchRow]
  | case4 x y zs ih => exact ih.cons_cons (x,y)
theorem match_after (b:Bool) (xs ys:List α) :
    (matchRow (advance b xs) ys).Sublist (matchRow b (xs++ys)):=by
  induction xs generalizing b with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    cases b
    · exact ih true
    · have step:(matchRow false (xs++ys)).Sublist (matchRow true (x::(xs++ys))):=by
        cases xs++ys with
        | nil => simp [matchRow]
        | cons z zs => exact (List.Sublist.refl _).cons _
      exact (ih false).trans step
theorem match_infix (b:Bool) (xs ys zs:List α) :
    (matchRow (advance b xs) ys).Sublist (matchRow b (xs++ys++zs)):=by
  rw [List.append_assoc]
  exact (match_front _ ys zs).trans (match_after b xs (ys++zs))
theorem alive_or_first_or_loss (b:Bool) (xs:List α) {y:α} (h:y∈xs) :
    y∈keep b xs ∨ y∈trimHead b xs ∨ ∃x,(x,y)∈matchRow b xs:=by
  induction b,xs using matchRow.induct with
  | case1 => simp at h
  | case2 x xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact Or.inr (Or.inl (by simp [trimHead]))
    · rcases ih m with alive|head|lost
      · exact .inl alive
      · simp [trimHead] at head
      · exact .inr (.inr lost)
  | case3 x => exact .inl (by simpa [keep] using h)
  | case4 x z xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact .inl List.mem_cons_self
    · rcases List.mem_cons.mp m with rfl|tail
      · exact .inr (.inr ⟨x,List.mem_cons_self⟩)
      · rcases ih tail with alive|head|⟨a,loss⟩
        · exact .inl (List.mem_cons_of_mem _ alive)
        · simp [trimHead] at head
        · exact .inr (.inr ⟨a,List.mem_cons_of_mem _ loss⟩)
theorem match_real (s:Forest):matchRow true s.roots=s.links:=by
  induction s using pairOff.induct <;> simp_all [matchRow,roots,links]
theorem keep_real (s:Forest):keep true s.roots=s.pairOff.roots:=by
  induction s using pairOff.induct <;> simp_all [keep,roots,pairOff,one]
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortPlace -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest
inductive Place (s:Forest) (xs:List Nat):Prop
  | active (pre post:List Nat) (eq:s.roots=pre++xs++post)
  | parked (owner:Nat) (K:Forest) (pre post:List Nat)
      (actual:s.Has owner K) (eq:K.roots=pre++xs++post)
theorem Place.alive {a xs} (p:Place a xs) {y} (hy:y∈xs):y∈a.labels:=by
  cases p with
  | active pre post eq => exact root_mem (by rw [eq]; simp [hy])
  | parked x K pre post actual eq => exact has_descendant actual (root_mem (by rw [eq]; simp [hy]))
private theorem hidden_run {a:Forest} (o:a.Ordered)
    {x:Nat} {K:Forest} {pre xs post:List Nat} (k:a.Has x K)
    (eq:K.roots=pre++xs++post):∀y∈xs,y∉a.roots:=by
  intro y hy
  exact root_not_below o k (root_mem (by rw [eq]; simp [hy]))
inductive Motion (t:Nat) (op:Op) (a:Forest):List Nat→ List Nat→ Prop
  | quiet (xs:List Nat) (noFar:∀y∈xs,¬op.Far y)
      (sleep:op=.pop t → ∀y∈xs,y∉a.roots):Motion t op a xs xs
  | steal (ys:List Nat) (y:Nat) (cut:op=.shift y):Motion t op a (ys++[y]) ys
  | round (pre xs post:List Nat) (row:op=.pop t) (path:a.roots=pre++xs++post) :
      Motion t op a xs (keep (advance false pre) xs)
theorem Motion.subset {t op a xs ys} (m:Motion t op a xs ys):ys.Sublist xs:=by
  cases m with
  | quiet xs => exact List.Sublist.refl _
  | steal ys y cut => exact List.sublist_append_left ..
  | round pre xs post row path => exact keep_sublist _ _
private theorem cut_list {kids pre xs post:List Nat} {y:Nat}
    (eq:kids++[y]=pre++xs++post) (non:xs≠[]) :
    (∃tail,kids=pre++xs++tail) ∨ ∃ys,xs=ys++[y] ∧ kids=pre++ys:=by
  by_cases npost:post=[]
  · subst post
    have pieces:=List.dropLast_concat_getLast non
    have same:kids++[y]=(pre++xs.dropLast)++[xs.getLast non]:=by
      rw [List.append_assoc,pieces]
      simpa using eq
    obtain ⟨left,last⟩:=List.append_singleton_inj.mp same
    exact .inr ⟨xs.dropLast,last ▸ pieces.symm,left⟩
  · have drop:=congrArg List.dropLast eq
    exact .inl ⟨post.dropLast,by simpa only [List.dropLast_concat,List.dropLast_append_of_ne_nil npost] using drop⟩
theorem move {t:Nat} {a b:Forest} {op:Op} (step:Step t a op b) (ord:a.Ordered)
    {xs:List Nat} (placed:Place a xs) :
    ∃ys,Place b ys ∧ Motion t op a xs ys:=by
  by_cases empty:xs=[]
  · subst xs
    exact ⟨[],.active [] b.roots rfl,.quiet [] (by simp) (by simp)⟩
  cases step with
  | push x s future small =>
    refine ⟨xs,?_,.quiet xs (by simp [Op.Far]) (by simp)⟩
    cases placed with
    | active pre post eq => exact .parked x _ pre post (by simp) eq
    | parked p K pre post own eq => exact .parked p K pre post (by simp [own]) eq
  | pushMax x s future big =>
    have fresh:∀y∈xs,¬(Op.pushMax x).Far y:=by
      intro y hy hf
      have lt:=big y (placed.alive hy)
      simp [Op.Far,Nat.ne_of_gt lt] at hf
    refine ⟨xs,?_,.quiet xs fresh (by simp)⟩
    cases placed with
    | active pre post eq =>
      exact .active pre (post++[x]) (by simp [eq,one,roots,List.append_assoc])
    | parked p K pre post own eq => exact .parked p K pre post (by simp [own]) eq
  | pop kids rest =>
    cases placed with
    | active pre post eq =>
      refine ⟨keep (advance false pre) xs,?_,.round pre xs post rfl eq⟩
      have output:(kids++rest.pairOff).roots=kids.roots++keep false (Forest.cons t kids rest).roots:=by
        rw [roots_append,← keep_real]; rfl
      rw [eq,keep_append,keep_append] at output
      exact .active (kids.roots++keep false pre) _ (by simpa only [List.append_assoc] using output)
    | parked p K pre post own eq =>
      refine ⟨xs,?_,.quiet xs (by simp [Op.Far]) (fun _=> hidden_run ord own eq)⟩
      rcases has_cons.mp own with ⟨rfl,rfl⟩|inside|outside
      · exact .active pre (post++rest.pairOff.roots) (by simp [eq,List.append_assoc])
      · exact .parked p K pre post (by simp [inside]) eq
      · obtain ⟨U,h⟩:=rest.pairing_extends outside
        exact .parked p (K++U) pre (post++U.roots) (by simp [h])
          (by simp [eq,List.append_assoc])
  | shift prev kids Y p y =>
    let gone:=one y Y
    have own0:(prev++one p (kids++one y Y)).Has p (kids++one y Y):=by simp
    have yHidden:=root_not_below ord own0 (show y∈(kids++one y Y).labels by simp [one,labels])
    have afterOrd:=(Step.shift (t:=t) prev kids Y p y).ordered ord
    have yRoot:y∈(prev++one p kids++one y Y).roots:=by simp [one,roots]
    cases placed with
    | active pre post eq =>
      refine ⟨xs,.active pre (post++[y]) ?_,.quiet xs ?_ (by simp)⟩
      · simp only [roots_append,one,roots] at eq ⊢
        simp only [← List.append_assoc,← eq]
      · intro z mz hf
        have yz:y=z:=by simpa [Op.Far] using hf
        subst z
        exact yHidden (by rw [eq]; simp [mz])
    | parked g K pre post own eq =>
      have passive {pre' post':List Nat} {J:Forest}
          (now:(prev++one p kids++one y Y).Has g J) (current:J.roots=pre'++xs++post') :
          ∃ys,Place (prev++one p kids++one y Y) ys ∧
              Motion t (.shift y) (prev++one p (kids++one y Y)) xs ys:=by
        refine ⟨xs,.parked g J pre' post' now current,.quiet xs ?_ (by simp)⟩
        intro z mz hf
        have yz:y=z:=by simpa [Op.Far] using hf
        subst z
        exact hidden_run afterOrd now current y mz yRoot
      by_cases gp:g=p
      · subst g
        have orig:=has_unique ord own own0
        subst K
        simp only [roots_append,one,roots] at eq
        rcases cut_list eq empty with ⟨tail,still⟩|⟨ys,rfl,trimmed⟩
        · exact passive (J:=kids) (by simp) still
        · exact ⟨ys,.parked p kids pre [] (by simp) (by simpa using trimmed),.steal ys y rfl⟩
      · have now:(prev++one p kids++one y Y).Has g K:=by
          simp only [has_append,has_one] at own ⊢
          grind
        exact passive now eq
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortPersistent -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Forest
theorem actual_install {s:Forest} {x y:Nat} (link:(x,y)∈s.links) :
    ∃X Y,s.Has x X ∧ s.Has y Y ∧ s.pairOff.Has x (X++one y Y):=by
  induction s using pairOff.induct with
  | case1 => simp [links] at link
  | case2 => simp [links] at link
  | case3 a A b B tail ih =>
    simp only [links,List.mem_cons,Prod.mk.injEq] at link
    rcases link with ⟨rfl,rfl⟩|old
    · exact ⟨A,B,by simp,by simp,by simp [pairOff]⟩
    · obtain ⟨X,Y,hx,hy,installed⟩:=ih old
      exact ⟨X,Y,by simp [hx],by simp [hy],by simp [pairOff,installed]⟩
end Forest
namespace Trace
theorem guarded_persistent (H:Trace) {t p z β:Nat} (valid:t< H.n)
    (pair:H.Capture t p z) (high:z<β) (farther:β∈(H.atTime t).roots) :
    ∀i,t< i → i< p → ¬(H.op i).Far z:=by
  obtain ⟨isPop,edge⟩:=H.capture_installs valid pair
  have s:=H.step t valid
  rw [isPop] at s
  obtain ⟨_,kids,rest,start,finished⟩:=s.next_pop
  change (p,z)∈H.pairs t at pair
  simp only [pairs,isPop,start] at pair
  obtain ⟨K,Z,own,child,attach⟩:=actual_install pair
  have ownBefore:(H.atTime t).Has p K:=by rw [start]; simp [own]
  have childBefore:(H.atTime t).Has z Z:=by rw [start]; simp [child]
  have ord:=H.ordered t (by omega)
  have notK:β∉K.labels:=fun m => root_not_below ord ownBefore m farther
  have notZ:β∉Z.labels:=fun m => root_not_below ord childBefore m farther
  let full:=K++one z Z
  have outside:β∉full.labels:=by simp [full,one,labels,Nat.ne_of_gt high,notK,notZ]
  have old:(H.atTime (t+1)).Prefix p full:=by
    refine ⟨nil,?_⟩
    rw [finished,append_nil]
    exact has_append.mpr (.inr attach)
  have after:=(H.atTime (t+1)).edge_labels edge
  have late:=H.live_before_death (by omega) after.1
  obtain ⟨endP,_⟩:=H.exact_death (by omega) after.1
  have pz:p< z:=by
    obtain ⟨K',h,q⟩:=edge_owner edge
    exact owner_lt (H.ordered (t+1) (by omega)) h (root_mem q)
  have beta:=(H.step t valid).survives (root_mem farther) (by omega:t<β)
  intro i ti ip bad
  have ft:=H.protected_until (show t+1≤ i+1 by omega) (by omega) (by omega)
    (by omega:p<β) old beta outside
  have root:=(H.step i (by omega)).root_after (.inr bad)
  have active:z∈(H.atTime (i+1)).roots:=by
    obtain ⟨w,k,split⟩:=root
    rw [split]; simp [one,roots]
  exact ft.hidden (H.ordered _ (by omega)) (by simp [full,one,labels]) active
theorem guarded_receipt (H:Trace) {t p z β:Nat} (valid:t< H.n)
    (pair:H.Capture t p z) (high:z<β) (farther:β∈(H.atTime t).roots) :
    ∃e:H.Receipt,e.donor=p ∧ e.target=z ∧ e.acquire=t:=
  H.clean_receipt valid pair (H.guarded_persistent valid pair high farther)
end Trace
end DequeSplay
end
/- BEGIN source module Splay.CohortFollow -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest
theorem roots_sorted {s:Forest} (order:s.Ordered):s.roots.Pairwise (·<·):=by
  induction s with
  | nil => simp [roots]
  | cons x kids rest _ ih =>
    obtain ⟨low,sorted⟩:=List.pairwise_cons.mp order
    have tail:=(List.pairwise_append.mp sorted).2.1
    exact List.pairwise_cons.mpr ⟨fun y m=> low y (List.mem_append_right _ (root_mem m)),ih tail⟩
theorem child_sorted {s K:Forest} {x:Nat} (o:s.Ordered) (h:s.Has x K):K.Ordered:=by
  induction s with
  | nil => simp at h
  | cons a A rest ih jh =>
    obtain ⟨oq,orr,_⟩:=List.pairwise_append.mp (List.pairwise_cons.mp o).2
    rcases has_cons.mp h with ⟨_,rfl⟩|m|m
    · exact oq
    · exact ih oq m
    · exact jh orr m
theorem Place.sorted {s xs} (loc:Place s xs) (o:s.Ordered):xs.Pairwise (·<·):=by
  cases loc with
  | active pre post eq =>
    have h:=roots_sorted o; rw [eq] at h
    exact (List.pairwise_append.mp (List.pairwise_append.mp h).1).2.1
  | parked p K pre post has eq =>
    have h:=roots_sorted (child_sorted o has); rw [eq] at h
    exact (List.pairwise_append.mp (List.pairwise_append.mp h).1).2.1
theorem Motion.kept_clean {H:Trace} {t xs ys} (valid:t< H.n)
    (loc:Place (H.atTime t) xs) (step:Motion t (H.op t) (H.atTime t) xs ys)
    {z:Nat} (kept:z∈ys):¬(H.op t).Far z ∧ ∀p,¬H.Capture t p z:=by
  have sort:=loc.sorted (H.ordered t (by omega))
  cases step with
  | quiet xs far sleep =>
    refine ⟨far z kept,?_⟩
    intro p link
    obtain ⟨op,_⟩:=H.capture_installs valid link
    exact sleep op z kept ((H.capture_path link).interior (H.ordered t (by omega))).2.1
  | steal ys y shift =>
    have lt:=(List.pairwise_append.mp sort).2.2 z kept y (by simp)
    constructor
    · rw [shift]; simp [Op.Far,Nat.ne_of_gt lt]
    · intro p link
      have op:=(H.capture_installs valid link).1
      rw [shift] at op; contradiction
  | round pre xs post pop path =>
    refine ⟨by rw [pop]; simp [Op.Far],?_⟩
    intro p link
    obtain ⟨_,edge⟩:=H.capture_installs valid link
    obtain ⟨K,own,below⟩:=edge_owner edge
    have real:=H.step t valid
    rw [pop] at real
    obtain ⟨_,kids,rest,start,finish⟩:=real.next_pop
    have suffix:z∈keep false (H.atTime t).roots:=by
      rw [path,keep_append,keep_append]; simp [kept]
    rw [start] at suffix
    have active:z∈(H.atTime (t+1)).roots:=by
      change z∈keep true rest.roots at suffix
      rw [keep_real] at suffix
      rw [finish,roots_append]; exact List.mem_append_right _ suffix
    exact root_not_below (H.ordered _ (by omega)) own (root_mem below) active
structure Follow (H:Trace) (start:Nat) (seed:List Nat) where
  members:Nat→ List Nat
  initial:members start=seed
  placed:∀t,start≤ t → t≤ H.n → Place (H.atTime t) (members t)
  next:∀t,start≤ t → t< H.n → Motion t (H.op t) (H.atTime t) (members t) (members (t+1))
private noncomputable def followState (H:Trace) (s:Nat) (xs:List Nat)
    (initial:Place (H.atTime s) xs) :
    (i:Nat) → {ys:List Nat // Place (H.atTime (s+i)) ys}
  | 0 => ⟨xs,initial⟩
  | i+1 => if valid:s+i< H.n then
      let old:=followState H s xs initial i
      let witness:=move (H.step (s+i) valid) (H.ordered (s+i) (by omega)) old.2
      ⟨Classical.choose witness,(Classical.choose_spec witness).1⟩
    else ⟨[],.active [] _ rfl⟩
noncomputable def follow (H:Trace) (s:Nat) (xs:List Nat) (initial:Place (H.atTime s) xs) :
    Follow H s xs where
  members t:=(followState H s xs initial (t-s)).1
  initial:=by change (followState H s xs initial (s-s)).1=xs; rw [Nat.sub_self]; rfl
  placed t lo _:=by simpa only [Nat.add_sub_of_le lo] using (followState H s xs initial (t-s)).2
  next t lo valid:=by
    obtain ⟨d,eq⟩:=Nat.exists_eq_add_of_le lo
    subst t
    change Motion (s+d) (H.op (s+d)) (H.atTime (s+d))
      (followState H s xs initial ((s+d)-s)).1
      (followState H s xs initial ((s+d+1)-s)).1
    rw [show s+d-s=d by omega,show s+d+1-s=d+1 by omega]
    let old:=followState H s xs initial d
    let w:=move (H.step (s+d) valid) (H.ordered _ (by omega)) old.2
    have result:=(Classical.choose_spec w).2
    simpa only [followState,valid,↓reduceDIte,old,w] using result
namespace Follow
theorem shrinks {H s xs} (F:Follow H s xs) {u v:Nat} (start:s≤ u) (order:u≤ v) (endT:v≤ H.n) :
    (F.members v).Sublist (F.members u):=
  interval_induction (P:=fun i=>(F.members i).Sublist (F.members u)) order (List.Sublist.refl _)
    (fun i ui iv old => (F.next i (by omega) (by omega)).subset.trans old)
theorem resident {H s xs} (F:Follow H s xs) {u v z:Nat} (start:s≤ u) (_order:u≤ v)
    (endT:v≤ H.n) (now:z∈F.members v) :
    ∀t,u≤ t → t< v → ¬(H.op t).Far z ∧ ∀p,¬H.Capture t p z:=by
  intro t past early
  have keep:=(F.shrinks (show s≤ t+1 by omega) (show t+1≤ v by omega) endT).subset now
  exact (F.next t (by omega) (by omega)).kept_clean (by omega) (F.placed t (by omega) (by omega)) keep
end Follow
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortTheft -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest
theorem pair_same {a:Forest} {z:Nat} {Z:Forest} (own:a.Has z Z)
    (no:∀y,(z,y)∉a.links):a.pairOff.Has z Z:=by
  induction a using pairOff.induct with
  | case1 => simp at own
  | case2 p P => simpa [pairOff,one] using own
  | case3 x X y Y rest ih =>
    simp only [has_cons] at own
    rcases own with ⟨rfl,_⟩|m|⟨rfl,rfl⟩|m|m
    · exact (no y (by simp [links])).elim
    · simp [pairOff,m]
    · simp [pairOff]
    · simp [pairOff,m]
    · have keep:=ih m (fun a ha=> no a (List.mem_cons_of_mem _ ha))
      simp [pairOff,keep]
theorem no_gain {H:Trace} {t x:Nat} {X:Forest} (valid:t< H.n)
    (alive:t< x) (own:(H.atTime t).Has x X) (no:∀y,¬H.Capture t x y) :
    ∃Y,(H.atTime (t+1)).Has x Y ∧ ∀y∈Y.labels,y∈X.labels:=by
  have st:=H.step t valid
  generalize before:H.atTime t = a at st own no
  generalize after:H.atTime (t+1) = b at st ⊢
  generalize opEq:H.op t = op at st no
  cases st with
  | push w a _ _ | pushMax w a _ _ => exact ⟨X,by simp [own],fun _ m=> m⟩
  | pop K rest =>
    rcases has_cons.mp own with ⟨eq,_⟩|m|m
    · omega
    · exact ⟨X,by simp [m],fun _ h=> h⟩
    · have stay:=pair_same m (fun y link=> no y (by simpa [Trace.Capture,Trace.pairs,before,opEq] using link))
      exact ⟨X,by simp [stay],fun _ h=> h⟩
  | shift pre kids Y p y =>
    by_cases eq:x=p
    · subst x
      have old:=has_unique (by simpa [before] using H.ordered t (by omega)) own
        (show (pre++one p (kids++one y Y)).Has p (kids++one y Y) by simp)
      subst X
      exact ⟨kids,by simp,fun w m=> by simp [m]⟩
    · refine ⟨X,?_,fun _ h=> h⟩
      simp only [has_append,has_one] at own ⊢
      grind
theorem no_gain_between {H:Trace} {i j x:Nat} {X:Forest}
    (ij:i≤ j) (valid:j≤ H.n) (survives:j≤ x) (own:(H.atTime i).Has x X)
    (no:∀t,i≤ t→ t< j→∀y,¬H.Capture t x y) :
    ∃Y,(H.atTime j).Has x Y ∧ ∀y∈Y.labels,y∈X.labels:=
  interval_induction (P:=fun t=>∃Y,(H.atTime t).Has x Y ∧ ∀y∈Y.labels,y∈X.labels) ij
    ⟨X,own,fun _ h=> h⟩ (by
      intro t lo hi h
      obtain ⟨A,prior,sub⟩:=h
      obtain ⟨B,next,less⟩:=no_gain (by omega) (by omega) prior (no t lo hi)
      exact ⟨B,next,fun y m=> sub y (less y m)⟩)
private theorem larger_inside_global {a:Forest} {x y:Nat} (g:a.Global x) (ord:a.Ordered)
    (xy:x< y) (live:y∈a.labels):∃X,a.Has x X ∧ y∈X.labels:=by
  obtain ⟨pre,K,rfl⟩:=g
  have low:=(List.pairwise_append.mp (show (pre.labels++(one x K).labels).Pairwise (·<·) by simpa [Ordered] using ord)).2.2
  simp only [labels_append,one,labels,List.append_nil,List.mem_append,List.mem_cons] at live
  refine ⟨K,by simp,?_⟩
  rcases live with m|eq|m
  · have bad:=low y m x (by simp [one,labels]); omega
  · omega
  · exact m
def Active (H:Trace) (t:Nat) (xs:List Nat):=
  H.op t=.pop t ∧ ∃x∈xs,x∈(H.atTime t).roots
theorem Motion.shifted_member {t op a xs ys} (m:Motion t op a xs ys)
    {y} (cut:op=.shift y) (here:y∈xs):xs=ys++[y]:=by
  cases m with
  | quiet xs nf _ => exact (nf y here (.inl cut)).elim
  | steal ys w op => rw [op] at cut; rw [Op.shift.inj cut]
  | round _ _ _ row _ => rw [row] at cut; contradiction
theorem two_promotions_need_round {H s seed} (F:Follow H s seed) {i j y z:Nat}
    (start:s≤ i) (order:i< j) (endT:j< H.n)
    (one:H.op i=.shift y) (two:H.op j=.shift z)
    (yi:y∈F.members i) (zj:z∈F.members j) :
    ∃u,i< u ∧ u< j ∧ Active H u (F.members u):=by
  classical
  apply Classical.byContradiction
  intro never
  have atI:=F.next i start (by omega)
  have surviving:=(F.shrinks (show s≤ i+1 by omega) (show i+1≤ j by omega) (by omega)).subset zj
  have split:=atI.shifted_member one yi
  have sorted:=(F.placed i start (by omega)).sorted (H.ordered i (by omega))
  rw [split] at sorted
  have zy:=(List.pairwise_append.mp sorted).2.2 z surviving y (by simp)
  have gy:=(H.step i (by omega)).root_after (.inr (.inl one))
  have gz:=(H.step j endT).root_after (.inr (.inl two))
  have validZi:=(F.placed (i+1) (by omega) (by omega)).alive surviving
  obtain ⟨K,old⟩:=has_of_key validZi
  have outer:y∉K.labels:=by
    intro m
    have not:=root_not_below (H.ordered (i+1) (by omega)) old m
    obtain ⟨A,B,eq⟩:=gy
    exact not (by rw [eq]; simp [Forest.one,roots])
  have late:=H.live_before_death (by omega:j+1≤ H.n) (global_live gz)
  have yLive:=H.survives_until (by omega:i+1≤ j+1) (by omega) (global_live gy) (by omega)
  obtain ⟨K',next,inside⟩:=larger_inside_global gz (H.ordered _ (by omega)) zy yLive
  have no:∀t,i+1≤ t→ t< j+1→∀w,¬H.Capture t z w:=by
    intro u iu uj w capture
    have fired:=(H.capture_installs (by omega) capture).1
    have neq:u≠j:=by rintro rfl; rw [two] at fired; contradiction
    have held:=(F.shrinks (show s≤ u by omega) (show u≤ j by omega) (by omega)).subset zj
    have root:=((H.capture_path capture).interior (H.ordered u (by omega))).1
    exact never ⟨u,by omega,by omega,fired,z,held,root⟩
  obtain ⟨X,now,sub⟩:=no_gain_between (by omega:i+1≤ j+1) (by omega) late old no
  have same:=has_unique (H.ordered _ (by omega)) now next
  exact outer (sub y (same ▸ inside))
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortAcquisitions -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest
def grants (p v:Nat):List (Nat×Nat) → List (Nat×Nat)
  | [] => []
  | (x,y)::tail => if x=p then (v,y)::grants p v tail else grants p v tail
def clears (a:Op) (z:Nat):Bool:=
  match a with
  | .shift x | .pushMax x => x==z
  | _ => false
theorem clears_iff (a:Op) (z:Nat):clears a z = true ↔ a.Far z:=by
  cases a <;> simp [clears,Op.Far]
theorem grants_mem {i y p v:Nat} {L:List (Nat×Nat)} :
    (i,y)∈grants p v L ↔ i=v ∧ (p,y)∈L:=by
  induction L with
  | nil => simp [grants]
  | cons head tail ih =>
    rcases head with ⟨x,z⟩
    by_cases eq:x=p
    · subst x; simp [grants,ih]; grind
    · simp [grants,eq,ih]; grind
def acquisitions (H:Trace) (p:Nat):Nat→ List (Nat×Nat)
  | 0 => []
  | t+1 => ((acquisitions H p t).filter (fun v=>!(clears (H.op t) v.2))) ++ grants p t (H.pairs t)
theorem acquisition_mem (H:Trace) {i p y t:Nat} :
    (i,y)∈acquisitions H p t ↔ i< t ∧ H.Capture i p y ∧
      ∀v,i< v → v< t → ¬(H.op v).Far y:=by
  induction t with
  | zero => simp [acquisitions]
  | succ t ih =>
    simp only [acquisitions,List.mem_append,List.mem_filter,Bool.not_eq_true',grants_mem,ih]
    constructor
    · rintro (⟨⟨lo,cap,prev⟩,nop⟩|⟨rfl,cap⟩)
      · refine ⟨by omega,cap,?_⟩
        intro v iv vt
        by_cases eq:v=t
        · subst v
          intro far
          rw [(clears_iff _ _).mpr far] at nop
          contradiction
        · exact prev v iv (by omega)
      · exact ⟨by omega,cap,by omega⟩
    · rintro ⟨it,pair,none⟩
      by_cases eq:i=t
      · subst i; exact .inr ⟨rfl,pair⟩
      · refine .inl ⟨⟨by omega,pair,fun v iv vt=> none v iv (by omega)⟩,?_⟩
        cases yes:clears (H.op t) y
        · rfl
        · exact (none t (by omega) (by omega) ((clears_iff _ _).mp yes)).elim
theorem ledger_absent {H:Trace} {p t:Nat} (valid:t≤ H.n) (early:t≤ p)
    (no:p∉(H.atTime t).labels):acquisitions H p t=[]:=by
  cases eq:acquisitions H p t with
  | nil => rfl
  | cons head rest =>
    obtain ⟨v,y⟩:=head
    have m:(v,y)∈acquisitions H p t:=by rw [eq]; exact List.mem_cons_self
    have h:=(acquisition_mem H).mp m
    have donor:=((H.capture_path h.2.1).interior (H.ordered v (by omega))).1
    exact (no (H.survives_until (Nat.le_of_lt h.1) valid (root_mem donor) early)).elim
theorem grants_empty {p t:Nat} {L:List (Nat×Nat)} (no:∀y,(p,y)∉L):grants p t L=[]:=by
  cases eq:grants p t L with
  | nil => rfl
  | cons head rest =>
    obtain ⟨v,y⟩:=head
    have mem:(v,y)∈grants p t L:=by rw [eq]; simp
    exact (no y (grants_mem.mp mem).2).elim
theorem bounded_grants (s:Forest) (ord:s.Ordered) (p v:Nat) :
    (grants p v s.links).length≤1:=by
  induction s using pairOff.induct with
  | case1 => simp [links,grants]
  | case2 => simp [links,grants]
  | case3 a A b B rs ih =>
    obtain ⟨lower,sorted⟩:=List.pairwise_cons.mp ord
    obtain ⟨_,others,_⟩:=List.pairwise_append.mp sorted
    obtain ⟨_,sorted'⟩:=List.pairwise_cons.mp others
    have oRs:=(List.pairwise_append.mp sorted').2.1
    by_cases eq:a=p
    · subst a
      have nilTail:grants p v rs.links=[]:=grants_empty (by
        intro y link
        have pr:=(rs.links_inputs p y link).1
        have ll:=lower p (by simp [labels,root_mem pr])
        omega)
      simp [links,grants,nilTail]
    · simpa [links,grants,eq] using ih oRs
theorem grants_at (H:Trace) (p t:Nat) (valid:t< H.n):(grants p t (H.pairs t)).length≤1:=by
  cases op:H.op t <;> simp [Trace.pairs,op,grants]
  case pop x =>
    have st:=H.step t valid
    rw [op] at st
    obtain ⟨_,K,rs,eq,_⟩:=st.next_pop
    have ord:=H.ordered t (by omega)
    rw [eq] at ord ⊢
    exact bounded_grants rs ((List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.1) p t
theorem chrono (H:Trace) (p t:Nat) (valid:t≤ H.n) :
    (acquisitions H p t).Pairwise (fun a b=> a.1< b.1):=by
  induction t with
  | zero => simp [acquisitions]
  | succ t ih =>
    apply List.pairwise_append.mpr
    refine ⟨(ih (by omega)).filter _,?_,?_⟩
    · cases eq:grants p t (H.pairs t) with
      | nil => simp
      | cons head tail =>
        have short:=grants_at H p t (by omega)
        rw [eq] at short
        have emp:tail=[]:=List.length_eq_zero_iff.mp (by simpa using short)
        simp [emp]
    · rintro ⟨i,x⟩ earlier ⟨j,y⟩ later
      have a:=(acquisition_mem H).mp (List.mem_filter.mp earlier).1
      have b:=(grants_mem.mp later).1
      omega
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortRelease -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest
def names (H:Trace) (p t:Nat):=(acquisitions H p t).map Prod.snd
theorem names_step (H:Trace) (p t:Nat) :
    names H p (t+1) = (names H p t).filter (fun x=>!(clears (H.op t) x))++
      (grants p t (H.pairs t)).map Prod.snd:=by
  simp only [names,acquisitions,List.map_append,List.filter_map,Function.comp_def]
private theorem after_pairing (t p:Nat) {s K kids:Forest} (o:(cons t kids s).Ordered)
    (pt:t< p) (old:(cons t kids s).Has p K) :
    ∃X,(kids++s.pairOff).Has p X ∧ X.roots=K.roots++(grants p t s.links).map Prod.snd:=by
  have restOrd:=(List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
  cases eq:grants p t s.links with
  | nil =>
    have no:∀y,(p,y)∉s.links:=by
      intro y link
      have m:=(grants_mem (i:=t) (v:=t)).mpr ⟨rfl,link⟩
      rw [eq] at m; contradiction
    refine ⟨K,?_,by simp⟩
    rcases has_cons.mp old with ⟨hp,_⟩|m|m
    · omega
    · exact has_append.mpr (.inl m)
    · exact has_append.mpr (.inr (pair_same m no))
  | cons head tail =>
    have len:=bounded_grants s restOrd p t
    rw [eq] at len
    have emp:tail=[]:=List.length_eq_zero_iff.mp (by simpa using len)
    subst tail
    obtain ⟨v,y⟩:=head
    have gm:(v,y)∈grants p t s.links:=by rw [eq]; simp
    obtain ⟨P,Y,hold,_,now⟩:=actual_install (grants_mem.mp gm).2
    have id:=has_unique o old (has_cons.mpr (Or.inr (Or.inr hold)))
    subst K
    exact ⟨P++one y Y,has_append.mpr (.inr now),by simp [one,roots]⟩
private theorem keep_neq (xs:List Nat) (y:Nat) (absent:y∉xs) :
    xs.filter (fun x=>!(y==x)) = xs:=by
  apply List.filter_eq_self.mpr
  intro x m
  have ne:y≠x:=by rintro rfl; exact absent m
  simp [ne]
private theorem keep_cut (kids front ns:List Nat) (y:Nat)
    (eq:kids++[y]=front++ns) (sorted:(kids++[y]).Pairwise (·<·)) :
    ∃pre,kids=pre++ns.filter (fun x=>!(y==x)):=by
  by_cases empty:ns=[]
  · exact ⟨kids,by simp [empty]⟩
  have last:=List.dropLast_concat_getLast empty
  have eq':kids++[y]=(front++ns.dropLast)++[ns.getLast empty]:=by
    rw [List.append_assoc,last,eq]
  obtain ⟨left,tail⟩:=List.append_singleton_inj.mp eq'
  rw [← tail] at last
  have no:y∉ns.dropLast:=by
    intro m
    have inside:y∈kids:=by rw [left]; exact List.mem_append_right _ m
    exact Nat.lt_irrefl _ ((List.pairwise_append.mp sorted).2.2 y inside y (by simp))
  refine ⟨front,?_⟩
  conv => rhs; rw [← last,List.filter_append,keep_neq _ _ no]
  simpa using left
theorem suffix {H:Trace} {p t:Nat} (valid:t≤ H.n) (early:t≤ p) {K:Forest}
    (own:(H.atTime t).Has p K):∃front,K.roots=front++names H p t:=by
  induction t generalizing K with
  | zero => exact ⟨K.roots,by simp [names,acquisitions]⟩
  | succ t ih =>
    let ns:=names H p t
    have row:=H.step t (by omega)
    generalize oldEq:H.atTime t=a at row
    generalize newEq:H.atTime (t+1)=b at row own
    generalize event:H.op t=op at row
    have ord:a.Ordered:=by simpa [oldEq] using H.ordered t (by omega)
    have ord':=row.ordered ord
    have base {D:Forest} (hold:a.Has p D):∃front,D.roots=front++ns:=
      ih (by omega) (by omega) (oldEq ▸ hold)
    have absent (miss:p∉a.labels):ns=[]:=by
      have empty:=ledger_absent (H:=H) (t:=t) (p:=p) (by omega) (by omega) (oldEq ▸ miss)
      simp [ns,names,empty]
    have all_keep (zs:List Nat):zs.filter (fun _=> true) = zs:=List.filter_eq_self.mpr (fun _ _=> rfl)
    rw [names_step,event]
    cases row with
    | push x old future small =>
      simp only [Trace.pairs,event,grants,List.map_nil,List.append_nil,clears,Bool.not_false,all_keep]
      rcases has_one.mp own with ⟨rfl,rfl⟩|keep
      · have none:=absent (by intro mem; exact Nat.lt_irrefl _ (small _ mem))
        exact ⟨_,by change _=_++ns; rw [none,List.append_nil]⟩
      · exact base keep
    | pushMax x old future big =>
      simp only [Trace.pairs,event,grants,List.map_nil,List.append_nil,clears]
      have fresh:x∉ns:=by
        intro m
        rcases List.mem_map.mp m with ⟨⟨v,y⟩,seen,rfl⟩
        have info:=(acquisition_mem H).mp seen
        obtain ⟨_,zr,_,_⟩:=(H.capture_path info.2.1).interior (H.ordered v (by omega))
        have targetAfter:=(H.capture_path info.2.1).interior (H.ordered v (by omega)) |>.2.2.1
        have live:=H.survives_until (Nat.le_of_lt info.1) (by omega) (root_mem zr) (by omega:t≤ y)
        exact Nat.lt_irrefl _ (big _ (oldEq ▸ live))
      rw [keep_neq ns x fresh]
      rcases has_append.mp own with h|h
      · exact base h
      · rcases has_one.mp h with ⟨rfl,rfl⟩|none
        · have none:=absent (by intro mem; exact Nat.lt_irrefl _ (big _ mem))
          exact ⟨[],by change []=[]++ns; simp [none]⟩
        · simp at none
    | pop kids rest =>
      simp only [Trace.pairs,event,oldEq,clears,Bool.not_false,all_keep]
      have mp:=has_key own
      have back:p∈(cons t kids rest).labels:=by
        simp only [labels_append,labels_pairOff] at mp; simp [labels,mp]
      obtain ⟨D,old⟩:=has_of_key back
      obtain ⟨front,arr⟩:=base old
      obtain ⟨D',seen,add⟩:=after_pairing t p ord (by omega) old
      have eq:=has_unique ord' own seen
      subst K
      exact ⟨front,by rw [add,arr,List.append_assoc]⟩
    | shift pre kids Y x y =>
      simp only [Trace.pairs,event,grants,List.map_nil,List.append_nil,clears]
      by_cases px:p=x
      · subst x
        have old:(pre++one p (kids++one y Y)).Has p (kids++one y Y):=by simp
        have same:=has_unique ord' own (show (pre++one p kids++one y Y).Has p kids by simp)
        subst K
        obtain ⟨front,arr⟩:=base old
        simp only [roots_append,one,roots] at arr
        have sorted:=roots_sorted (child_sorted ord old)
        simp only [roots_append,one,roots] at sorted
        exact keep_cut _ _ _ _ arr sorted
      · have older:(pre++one x (kids++one y Y)).Has p K:=by
          simp only [has_append,has_one] at own ⊢
          grind
        obtain ⟨front,arr⟩:=base older
        have none:y∉ns:=by
          intro mem
          have zIn:y∈K.roots:=by rw [arr]; simp [mem]
          apply root_not_below ord' own (root_mem zIn)
          simp [one,roots]
        rw [keep_neq ns y none]
        exact ⟨front,arr⟩
theorem released {H:Trace} {p:Nat} (valid:p< H.n) (pop:H.op p=.pop p) :
    Place (H.atTime (p+1)) (names H p p):=by
  have row:=H.step p valid
  rw [pop] at row
  obtain ⟨_,K,rs,orig,after⟩:=row.next_pop
  have own:(H.atTime p).Has p K:=by rw [orig]; simp
  obtain ⟨pre,eq⟩:=suffix (by omega) (by omega) own
  exact .active pre rs.pairOff.roots (by simp [after,eq,List.append_assoc])
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortRealRounds -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest
noncomputable section
open Classical
abbrev track (H:Trace) (p:Nat) (valid:p< H.n) (pop:H.op p=.pop p):=
  follow H (p+1) (names H p p) (released valid pop)
theorem receipt_mem {H:Trace} (e:H.Receipt) :
    (e.acquire,e.target)∈acquisitions H e.donor e.donor:=
  (acquisition_mem H).mpr ⟨e.before,e.pair,fun u lo hi far =>
    e.tagOnRelease.2.2 u (Nat.lt_trans e.tagOnCapture.1 lo) (by omega) (.inr far)⟩
theorem of_mem_receipt {H:Trace} {p u y:Nat} (valid:p< H.n)
    (mem:(u,y)∈acquisitions H p p) :
    ∃e:H.Receipt,e.donor=p ∧ e.target=y ∧ e.acquire=u:=by
  obtain ⟨past,pair,hold⟩:=(acquisition_mem H).mp mem
  exact H.clean_receipt (by omega) pair hold
theorem Motion.of_active {t:Nat} {op:Op} {a:Forest} {xs ys:List Nat}
    (m:Motion t op a xs ys) (pop:op=.pop t) (awake:∃y∈xs,y∈a.roots) :
    ∃pre post,a.roots=pre++xs++post ∧ ys=keep (advance false pre) xs:=by
  cases m with
  | quiet xs _ asleep =>
    obtain ⟨y,h,live⟩:=awake
    exact (asleep pop y h live).elim
  | steal ys y cut => rw [cut] at pop; contradiction
  | round pre xs post _ eq => exact ⟨pre,post,eq,rfl⟩
namespace Follow
variable {H:Trace} {s:Nat} {seed:List Nat} (F:Follow H s seed)
def dates:List Nat:=(List.range H.n).filter
  (fun t=> decide (s≤ t ∧ 2≤(F.members t).length ∧ Active H t (F.members t)))
theorem mem_dates {t:Nat}:t∈F.dates ↔
    t< H.n ∧ s≤ t ∧ 2≤(F.members t).length ∧ Active H t (F.members t):=by
  simp [dates]
def activeRound (t:Nat):CohortBudget.ActiveRound where
  members:=F.members t
  ordinary:=(CohortBudget.adj (F.members t)).filter (fun xy=> decide
    (∃e:H.Receipt,e.donor=xy.1 ∧ e.target=xy.2 ∧ e.acquire=t))
  ordered:=List.filter_sublist ..
@[simp] theorem round_members (t:Nat):(F.activeRound t).members = F.members t:=rfl
theorem ordinary_mem {t x y:Nat}:(x,y)∈(F.activeRound t).ordinary ↔
    (x,y)∈CohortBudget.adj (F.members t) ∧ ∃e:H.Receipt,e.donor=x ∧ e.target=y ∧ e.acquire=t:=by
  simp [activeRound]
theorem date_path {t} (mem:t∈F.dates) :
    ∃pre post,(H.atTime t).roots=pre++F.members t++post ∧
      F.members (t+1)=keep (advance false pre) (F.members t):=by
  obtain ⟨valid,start,_,pop,awake⟩:=F.mem_dates.mp mem
  exact (F.next t start valid).of_active pop awake
end Follow
def releaseOf (H:Trace) (p:Nat) (valid:p< H.n) (pop:H.op p=.pop p):CohortBudget.Release:=
  let F:=track H p valid pop
  ⟨p,names H p p,F.dates.map F.activeRound⟩
def release (H:Trace) (p:Nat):CohortBudget.Release:=
  if h:p< H.n ∧ H.op p=.pop p then releaseOf H p h.1 h.2 else ⟨p,[],[]⟩
end
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortBudgetActual -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest CohortBudget
theorem release_donor (H:Trace) (p:Nat):(release H p).donor=p:=by
  classical
  unfold release
  split <;> rfl
theorem receipt_donor_pop {H:Trace} (e:H.Receipt):H.op e.donor=.pop e.donor:=by
  have valid:=lt_trans e.before e.valid
  have edge:=H.capture_installs valid e.pair
  have donor:=((H.atTime (e.acquire+1)).edge_labels edge.2).1
  exact (H.exact_death (by omega:e.acquire+1≤ H.n) donor).2
theorem names_length (H:Trace) {p:Nat} (valid:p< H.n) :
    (names H p p).length = ((Finset.univ:Finset H.Receipt).filter (fun e=> e.donor=p)).card:=by
  classical
  let E:=(Finset.univ:Finset H.Receipt).filter (fun e=> e.donor=p)
  let f:=fun e:H.Receipt => (e.acquire,e.target)
  have nd:(acquisitions H p p).Nodup:=(chrono H p p (Nat.le_of_lt valid)).imp
    (fun {a b} lt eq=> Nat.ne_of_lt lt (congrArg Prod.fst eq))
  have same:(acquisitions H p p).toFinset = E.image f:=by
    ext pair
    obtain ⟨v,y⟩:=pair
    constructor
    · intro m
      obtain ⟨e,d,t,a⟩:=of_mem_receipt valid (List.mem_toFinset.mp m)
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩,by simp [f,t,a]⟩
    · intro m
      obtain ⟨e,inside,equal⟩:=Finset.mem_image.mp m
      have a:e.acquire=v:=congrArg Prod.fst equal
      have t:e.target=y:=congrArg Prod.snd equal
      have d:=(Finset.mem_filter.mp inside).2
      exact List.mem_toFinset.mpr (by simpa only [d,a,t] using receipt_mem e)
  rw [names,List.length_map,←List.toFinset_card_of_nodup nd,same]
  apply Finset.card_image_of_injOn
  intro a ma b mb eq
  exact a.same_pair b ((Finset.mem_filter.mp ma).2.trans (Finset.mem_filter.mp mb).2.symm)
    (congrArg Prod.snd eq)
theorem release_children (H:Trace) {p:Nat} (valid:p< H.n) :
    (release H p).children.length =
      ((Finset.univ:Finset H.Receipt).filter (fun e=> e.donor=p)).card:=by
  classical
  by_cases pop:H.op p=.pop p
  · simp only [release,dif_pos (And.intro valid pop),releaseOf]
    exact names_length H valid
  · have none:((Finset.univ:Finset H.Receipt).filter (fun e=> e.donor=p)) = ∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e m
      have same:=(Finset.mem_filter.mp m).2
      exact pop (same ▸ receipt_donor_pop e)
    simp [release,valid,pop,none]
noncomputable def familyOfRounds (H:Trace)
    (rounds:∀ p,p< H.n → (release H p).rounds.length ≤ 1+(1+(release H p).children.length).log2) :
    H.ReleaseFamily where
  atDonor:=release H
  donor:=fun p _=> release_donor H p
  children:=fun _ v=>(release_children H v).le
  roundCount:=rounds
end DequeSplay.Cohort
end
/- BEGIN source module Splay.SlotCounting -/
section
variable {α β γ:Type _}
namespace SplaySlotCount
theorem positive_halving {rows:Finset ℕ} {m:ℕ → ℕ}
    (positive:∀ a ∈ rows,1 ≤ m a)
    (half:∀ a ∈ rows,∀ b ∈ rows,a < b → 2 * m b ≤ m a)
    (present:rows.Nonempty):2^(rows.card-1) ≤ m (rows.min' present):=by
  induction rows using Finset.induction_on_min with
  | empty => simp at present
  | insert a rest lower ih =>
    have new:a ∉ rest:=by intro h; exact (lt_irrefl a) (lower a h)
    have first:(insert a rest).min' present = a:=by
      apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self a rest))
      have hm:=(insert a rest).min'_mem present
      rcases Finset.mem_insert.mp hm with eq|mem
      · omega
      · exact le_of_lt (lower _ mem)
    rw [first,Finset.card_insert_of_notMem new]
    rcases rest.eq_empty_or_nonempty with eq|non
    · subst rest; simpa using positive a (Finset.mem_insert_self _ _)
    · have atFirst:=ih (fun b hb => positive b (Finset.mem_insert_of_mem hb))
          (fun b hb c hc => half b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)) non
      have minMem:=rest.min'_mem non
      have small:=half a (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem minMem)
        (lower _ minMem)
      have size:=Finset.card_pos.mpr non
      have exp:rest.card + 1 - 1 = (rest.card - 1) + 1:=by omega
      rw [exp,Nat.pow_succ]
      omega
end SplaySlotCount
end
/- BEGIN source module Splay.CohortAges -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
namespace Follow
variable {H:Trace} {s:Nat} {seed:List Nat} (F:Follow H s seed)
theorem half_between {u v:Nat} (one:u∈F.dates) (uv:u< v) (valid:v≤ H.n) :
    2*((F.members v).length-1) ≤ (F.members u).length-1:=by
  have ds:=F.mem_dates.mp one
  obtain ⟨pre,post,_,next⟩:=F.date_path one
  have shrink:=(F.shrinks (show s≤ u+1 by omega) (show u+1≤ v by omega) valid).length_le
  rw [next] at shrink
  have short:=(keep_bounds (advance false pre) (F.members u)).2
  omega
theorem after_rounds (R:Finset Nat) (sub:∀t∈R,t∈F.dates) (v:Nat)
    (earlier:∀t∈R,t< v) (sv:s≤ v) (valid:v≤ H.n) :
    2^R.card*((F.members v).length-1) ≤ seed.length-1:=by
  classical
  induction R using Finset.induction_on_max generalizing v with
  | empty =>
    have le:=(F.shrinks (u:=s) (by omega) sv valid).length_le
    rw [F.initial] at le; simp; omega
  | insert x rest past ih =>
    have new:x∉rest:=fun mem=> Nat.lt_irrefl _ (past x mem)
    have atX:=sub x (Finset.mem_insert_self _ _)
    have good:=F.mem_dates.mp atX
    have more:=ih (fun t mem=> sub t (Finset.mem_insert_of_mem mem))
      x past good.2.1 (by omega)
    have half:=F.half_between atX (earlier x (Finset.mem_insert_self _ _)) valid
    rw [Finset.card_insert_of_notMem new,Nat.pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ half).trans more
theorem count_dates (R:Finset Nat) (sub:∀t∈R,t∈F.dates) :
    R.card ≤ 1+Nat.log2 (1+seed.length):=by
  classical
  rcases R.eq_empty_or_nonempty with rfl|present
  · simp
  let m (t:Nat):=(F.members t).length-1
  have pos (t) (mt:t∈R):1 ≤ m t:=by
    have enough:=(F.mem_dates.mp (sub t mt)).2.2.1
    dsimp [m]; omega
  have small:=SplaySlotCount.positive_halving (m:=m) pos (fun u hu v hv uv=>
    F.half_between (sub u hu) uv (Nat.le_of_lt (F.mem_dates.mp (sub v hv)).1)) present
  have first:=F.mem_dates.mp (sub _ (R.min'_mem present))
  have shrink:=(F.shrinks (u:=s) (v:=R.min' present) (by omega) first.2.1 (by omega)).length_le
  rw [F.initial] at shrink
  have power:2^(R.card-1) ≤ 1+seed.length:=by dsimp [m] at small; omega
  have exponent:=Nat.le_log2 (k:=R.card-1) (n:=1+seed.length) (by omega) |>.mpr power
  omega
theorem count_rounds:F.dates.length≤1+Nat.log2 (1+seed.length):=by
  classical
  have nodup:F.dates.Nodup:=List.Nodup.filter _ List.nodup_range
  have h:=F.count_dates F.dates.toFinset (fun t mt=> List.mem_toFinset.mp mt)
  simpa only [List.toFinset_card_of_nodup nodup] using h
end Follow
theorem release_round_count (H:Trace) (p:Nat) :
    (release H p).rounds.length≤1+Nat.log2 (1+(release H p).children.length):=by
  classical
  unfold release
  split
  · rename_i h
    simpa only [releaseOf,List.length_map] using (track H p h.1 h.2).count_rounds
  · simp
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortBudgetCanonical -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open CohortBudget
noncomputable def cohortFamily (H:Trace):H.ReleaseFamily:=
  Cohort.familyOfRounds H (fun p _=> Cohort.release_round_count H p)
noncomputable def cohortAccount (H:Trace):=H.cohortFamily.account
@[simp] theorem account_input (H:Trace):H.cohortAccount.input=2*H.n:=rfl
@[simp] theorem account_work (H:Trace):H.cohortAccount.work=H.cost:=H.rawPairs_length
@[simp] theorem account_columns (H:Trace):H.cohortAccount.columns=H.ownerColumns:=rfl
@[simp] theorem account_releases (H:Trace) :
    H.cohortAccount.releases=(List.range H.n).map (Cohort.release H):=rfl
@[simp] theorem account_height (H:Trace):H.cohortAccount.height=rank H.activity:=rfl
@[simp] theorem account_raw (H:Trace):H.cohortAccount.raw=H.rawPairs:=rfl
theorem cohort_raw_small:Small (fun H:Trace=> H.cohortAccount.nonGrowth)
    (fun H=> H.cohortAccount.work) (fun H=> H.cohortAccount.input):=
  ReleaseFamily.raw_small cohortFamily
theorem actual_linear_of_covers (B:Nat)
    (covers:∀ H:Trace,H.cohortAccount.TraceCovers B)
    (descents:Small (fun H:Trace=> H.cohortAccount.activeDescents)
      (fun H=> H.cohortAccount.work) (fun H=> H.cohortAccount.input)) :
    ∃ c,∀H:Trace,H.cost≤ c*H.n:=by
  obtain ⟨c,h⟩:=linear_of_trace_covers cohortAccount B covers cohort_raw_small descents
  refine ⟨2*c,fun H=>?_⟩
  have row:=h H
  rw [account_work,account_input] at row
  exact row.trans_eq (by ring)
end DequeSplay.Trace
end
/- BEGIN source module Splay.CohortObserve -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest CohortBudget
theorem list_adj_parts {L:List Nat} {c z:Nat} (hit:(c,z)∈adj L) :
    ∃pre tail,L=pre++c::z::tail:=by
  induction L using adj.induct with
  | case1 | case2 => simp [adj] at hit
  | case3 a b rest ih =>
    rcases List.mem_cons.mp hit with eq|more
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
      exact ⟨[],rest,rfl⟩
    · obtain ⟨prem,tail,done⟩:=ih more
      exact ⟨a::prem,tail,congrArg (List.cons a) done⟩
theorem consecutive_of_spine {s:Forest} {pre:List Nat} {c z:Nat} {post:List Nat}
    (path:s.roots=pre++c::z::post):s.Consecutive c z:=by
  induction pre generalizing s with
  | nil =>
    cases s with
    | nil => simp [roots] at path
    | cons a A tail =>
      cases tail with
      | nil => simp [roots] at path
      | cons b B more =>
        obtain ⟨rfl,t⟩:=List.cons.inj path
        obtain ⟨rfl,_⟩:=List.cons.inj t
        exact ⟨.nil,A,B,more,rfl⟩
  | cons h hs ih =>
    cases s with
    | nil => simp [roots] at path
    | cons a A tail =>
      obtain ⟨pre,C,Z,endL,state⟩:=ih (s:=tail) (List.cons.inj path).2
      exact ⟨cons a A pre,C,Z,endL,congrArg (cons a A) state⟩
theorem released_receipt {H:Trace} {p z:Nat} (valid:p< H.n) (mem:z∈names H p p) :
    ∃e:H.Receipt,e.donor=p ∧ e.target=z:=by
  obtain ⟨⟨u,y⟩,inside,eq⟩:=List.mem_map.mp mem
  dsimp at eq; subst y
  obtain ⟨time,cap,clean⟩:=(acquisition_mem H).mp inside
  obtain ⟨e,owner,target,_⟩:=H.clean_receipt (time.trans valid) cap clean
  exact ⟨e,owner,target⟩
theorem Follow.resident_receipt {H:Trace} {p t z:Nat}
    (F:Follow H (p+1) (names H p p)) (start:p< t) (valid:t≤ H.n)
    (mem:z∈F.members t) :
    ∃e:H.Receipt,e.donor=p ∧ e.target=z ∧ e.residentAt t:=by
  have seed:=(F.shrinks (Nat.le_refl (p+1)) (show p+1≤ t by omega) valid).subset mem
  rw [F.initial] at seed
  obtain ⟨e,ed,ez⟩:=released_receipt (by omega) seed
  refine ⟨e,ed,ez,?_⟩
  unfold Trace.Receipt.residentAt
  rw [ed]
  refine ⟨start,valid,?_⟩
  intro v lower upper
  rw [ez]
  exact F.resident (u:=p+1) (Nat.le_refl _) (by omega) valid mem v (by omega) upper
structure ActiveRow (H:Trace) where
  donor:Nat
  date:Nat
  members:List Nat
  valid:date< H.n
  pop:H.op date=.pop date
  path:∃pre post,(H.atTime date).roots=pre++members++post
  received:∀z∈members,∃e:H.Receipt,e.donor=donor ∧ e.target=z ∧ e.residentAt date
namespace ActiveRow
variable {H:Trace}
def ofFollow {p t} (F:Follow H (p+1) (names H p p)) (start:p< t) (valid:t< H.n)
    (pop:H.op t=.pop t) (pre post:List Nat) (path:(H.atTime t).roots=pre++F.members t++post) :
    ActiveRow H:=⟨p,t,F.members t,valid,pop,⟨pre,post,path⟩,fun _ m=> F.resident_receipt start valid.le m⟩
theorem observation (a:ActiveRow H) {c z:Nat} (hit:(c,z)∈adj a.members) :
    ∃o:H.ResidentObservation,o.left.donor=a.donor ∧ o.left.target=c ∧ o.right.target=z ∧ o.row=a.date:=by
  obtain ⟨pre,tail,part⟩:=list_adj_parts hit
  obtain ⟨l,ld,lc,lp⟩:=a.received c (by simp [part])
  obtain ⟨r,rd,rz,rp⟩:=a.received z (by simp [part])
  obtain ⟨u,v,path⟩:=a.path
  have adj:(H.atTime a.date).Consecutive c z:=by
    apply consecutive_of_spine (pre:=u++pre) (post:=tail++v)
    simp [path,part,List.append_assoc]
  exact ⟨⟨l,r,ld.trans rd.symm,a.date,lp,rp,a.pop,by simpa only [lc,rz] using adj⟩,ld,lc,rz,rfl⟩
end ActiveRow
end DequeSplay.Cohort
end
/- BEGIN source module Splay.AllAgeGroup -/
section
variable {α β γ:Type _}
namespace SplayAllAge
structure FiberReceipt {X:Type*} (entries:Finset X) (Site:Type*) [DecidableEq Site]
    (nSites maxFiber:ℕ) where
  sites:Finset Site
  code:X → Site
  occurs:∀ x∈entries,code x∈sites
  occupied:sites.card ≤ nSites
  fiber:∀ i∈sites,(entries.filter (fun x => code x=i)).card ≤ maxFiber
theorem FiberReceipt.card_bound {X S:Type*} [DecidableEq S] {E:Finset X}
    {n m:ℕ} (f:FiberReceipt E S n m):E.card ≤ n*m:=by
  have partition:=Finset.sum_card_fiberwise_eq_card_filter E f.sites f.code
  have covered:=Finset.filter_eq_self.mpr f.occurs
  rw [covered] at partition
  have bound:=Finset.sum_le_sum f.fiber
  rw [partition] at bound
  simpa using bound.trans (show (∑ _i∈f.sites,m) ≤ n*m by
    simp [Nat.mul_le_mul_right _ f.occupied])
theorem two_stage_fiber {X S:Type*} [DecidableEq S] (E:Finset X) (code:X → S)
    (names:Finset S) (k₁ k₂:ℕ) (occurs:∀ x∈E,code x∈names)
    (visible:names.card≤ k₁) (multiplicity:∀ z∈names,(E.filter (fun x=> code x=z)).card≤ k₂) :
    E.card≤ k₁*k₂:=(FiberReceipt.mk names code occurs visible multiplicity).card_bound
structure AllAgeGroup {X:Type*} [DecidableEq X] (good:Finset X)
    (Site Name:Type*) [DecidableEq Site] [DecidableEq Name] (C k K H:ℕ) where
  lateOld:Finset X
  paired:Finset X
  changedTag:Finset X
  lastNeighbor:Finset X
  transferred:Finset X
  cover:good ⊆ lateOld ∪ paired ∪ changedTag ∪ lastNeighbor ∪ transferred
  lateBill:FiberReceipt lateOld Site (C*(k+1)*K*H) ((k+1)^2)
  pairedBill:FiberReceipt paired Site (C*(k+1)*K*H) (k+1)
  changedBill:FiberReceipt changedTag Site (C*K*H) 2
  lastBill:FiberReceipt lastNeighbor Name H 2
  transferBill:FiberReceipt transferred Site (C*(k+1)*K*H) 4
theorem AllAgeGroup.good_bound {X S N:Type*} [DecidableEq X] [DecidableEq S] [DecidableEq N]
    {G:Finset X} {C k K H:ℕ} (a:AllAgeGroup G S N C k K H) (positive:1≤ C) (KP:1≤ K) :
    G.card ≤ (10*C)*(k+1)^3*K*H:=by
  have l:=a.lateBill.card_bound
  have m:=a.pairedBill.card_bound
  have c:=a.changedBill.card_bound
  have t:=a.lastBill.card_bound
  have r:=a.transferBill.card_bound
  have union:=Finset.card_le_card a.cover
  have u1:=Finset.card_union_le a.lateOld a.paired
  have u2:=Finset.card_union_le (a.lateOld ∪ a.paired) a.changedTag
  have u3:=Finset.card_union_le (a.lateOld ∪ a.paired ∪ a.changedTag) a.lastNeighbor
  have u4:=Finset.card_union_le (a.lateOld ∪ a.paired ∪ a.changedTag ∪ a.lastNeighbor) a.transferred
  have p:H ≤ C*K*H:=by
    have ck:=Nat.mul_le_mul positive KP
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right H ck
  have tm:=Nat.mul_le_mul_right 2 p
  nlinarith only [l,m,c,t,r,union,u1,u2,u3,u4,tm,
    Nat.zero_le (C*k*K*H),Nat.zero_le (C*k*k*K*H),Nat.zero_le (C*k*k*k*K*H)]
end SplayAllAge
end
/- BEGIN source module Splay.NeighborDurable -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Forest
theorem ordered_child {f X:Forest} {c:Nat} (o:f.Ordered) (h:f.Has c X) :
    X.Ordered ∧ ∀x∈X.labels,c< x:=by
  induction f with
  | nil => simp at h
  | cons p A R ih jh =>
    change (p::(A.labels++R.labels)).Pairwise _ at o
    obtain ⟨minimum,ord⟩:=List.pairwise_cons.mp o
    obtain ⟨left,right,_⟩:=List.pairwise_append.mp ord
    rcases has_cons.mp h with ⟨rfl,rfl⟩|a|b
    · exact ⟨left,fun x m=> minimum x (List.mem_append_left _ m)⟩
    · exact ih left a
    · exact jh right b
theorem child_edge {f K:Forest} {c z:Nat} (h:f.Has c K) (r:z∈K.roots):(c,z)∈f.edges:=by
  induction f with
  | nil => simp at h
  | cons p A R ih jh =>
    rcases has_cons.mp h with ⟨rfl,rfl⟩|a|b
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f:=fun x=>(c,x)) r))
    · exact List.mem_append_left _ (List.mem_append_right _ (ih a))
    · exact List.mem_append_right _ (jh b)
theorem edge_hidden {f:Forest} {c z:Nat} (o:f.Ordered) (m:(c,z)∈f.edges):z∉f.roots:=by
  obtain ⟨K,has,root⟩:=edge_owner m
  exact root_not_below o has (root_mem root)
end Forest
def linkRow (o:Op) (a:Forest):List (Nat×Nat):=
  match o,a with | .pop _,.cons _ _ rest=> rest.links | _,_=>[]
namespace Step
theorem edge_intro {t a b o c z} (e:Step t a o b) (live:c∈a.labels)
    (old:(c,z)∉a.edges) (new:(c,z)∈b.edges) :
    (c,z)∈linkRow o a:=by
  cases e with
  | push x s late small =>
    have ne:x≠c:=Nat.ne_of_lt (small c live)
    simp only [one,edges,List.append_nil,List.mem_append,List.mem_map,Prod.mk.injEq] at new
    grind
  | pushMax =>
    simp [one,edges,roots,old] at new
  | shift pre kids Y p y =>
    simp only [edges_append,one,edges,roots_append,roots,List.map_append,List.map_cons,List.map_nil,
      List.append_nil,List.mem_append,List.mem_cons,Prod.mk.injEq] at new old
    grind
  | pop kids rest =>
    simp only [edges_append,List.mem_append,pairOff_edges] at new
    simp only [edges,List.mem_append,not_or] at old
    change (c,z)∈rest.links
    grind
end Step
namespace Trace
theorem neighbor_child (H:Trace) {v t c z y}
    (first:(H.atTime v).Consecutive c z) (last:(H.atTime t).Consecutive c y)
    (vt:v≤ t) (endTime:t≤ H.n) (zy:z< y):(c,z)∈(H.atTime t).edges:=by
  have ord:=H.ordered t endTime
  obtain ⟨vc,vz,cz,K,own,outside,inner⟩:=first.interior (H.ordered v (by omega))
  obtain ⟨tc,_,_,X,endOwn,_,cover⟩:=last.interior ord
  have early:=H.live_before_death endTime (root_mem tc)
  have liveZ:=H.survives_until vt endTime (root_mem vz) (by omega)
  have inside:=cover z liveZ cz zy
  have startPrefix:(H.atTime v).Prefix c K:=⟨.nil,by simpa using own⟩
  obtain ⟨rem,kept⟩:=H.protected_until vt endTime early cz startPrefix (root_mem vz) outside
  have eq:=has_unique ord endOwn kept
  subst X
  have tail:z∈rem.labels:=by simpa [outside] using inside
  cases rem with
  | nil => simp [labels] at tail
  | cons b B rest =>
    have hb:b∈(cons b B rest).labels:=by simp [labels]
    obtain ⟨children,after⟩:=ordered_child ord kept
    have low:=after b (by simp [hb])
    simp only [Forest.Ordered,labels_append] at children
    obtain ⟨_,restOrd,separate⟩:=List.pairwise_append.mp children
    have le:b≤ z:=by
      rcases List.mem_cons.mp tail with rfl|other
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp restOrd).1 z other)
    have equal:b=z:=by
      apply Nat.le_antisymm le
      apply Nat.le_of_not_gt
      intro lt
      have now:b∈(H.atTime t).labels:=has_descendant kept (by simp [hb])
      have before:=H.between_cut vt endTime early low lt (root_mem vc) (root_mem vz) now
      have earlier:=inner b before low lt
      exact Nat.lt_irrefl _ (separate b earlier b hb)
    subst b
    exact child_edge kept (by simp [roots])
private theorem last_start (P:Nat→ Prop) {v t:Nat} (vt:v≤ t) (early:¬P v) (late:P t) :
    ∃u,v≤ u ∧ u< t ∧ ¬P u ∧ ∀s,u< s→ s≤ t→ P s:=by
  induction t with
  | zero =>
    have e:v=0:=by omega
    exact (early (by simpa [e] using late)).elim
  | succ t ih =>
    have atMost:v≤ t:=by
      apply Nat.le_of_not_gt;intro gt
      have eq:v=t+1:=by omega
      exact early (eq ▸ late)
    by_cases prior:P t
    · obtain ⟨u,vu,ut,absent,positive⟩:=ih atMost prior
      refine ⟨u,vu,by omega,absent,?_⟩
      intro s us st
      by_cases st':s≤ t
      · exact positive s us st'
      · have eq:s=t+1:=by omega
        simpa [eq] using late
    · refine ⟨t,atMost,Nat.lt_succ_self _,prior,?_⟩
      intro s st hi
      have eq:s=t+1:=by omega
      simpa [eq] using late
theorem neighbor_durable (H:Trace) {v t c z y}
    (first:(H.atTime v).Consecutive c z) (last:(H.atTime t).Consecutive c y)
    (vt:v≤ t) (endTime:t≤ H.n) (zy:z< y) :
    ∃e:H.Receipt,e.donor=c ∧ e.target=z ∧ v≤ e.acquire ∧ e.acquire< t:=by
  have ord:=H.ordered t endTime
  obtain ⟨vc,vz,cz,_⟩:=first.interior (H.ordered v (by omega))
  obtain ⟨tc,_,_,_⟩:=last.interior ord
  have early:=H.live_before_death endTime (root_mem tc)
  obtain ⟨cEnd,_⟩:=H.exact_death endTime (root_mem tc)
  have initial:(c,z)∉(H.atTime v).edges:=fun edge=> edge_hidden (H.ordered v (by omega)) edge vz
  obtain ⟨u,vu,ut,missing,seen⟩:=last_start (fun q=>(c,z)∈(H.atTime q).edges) vt initial
    (H.neighbor_child first last vt endTime zy)
  have step:=H.step u (by omega)
  have present:=H.survives_until vu (by omega) (root_mem vc) (by omega)
  have new:=step.edge_intro present missing (seen (u+1) (by omega) (by omega))
  change H.Capture u c z at new
  have clean:∀s,u< s→ s< c→¬(H.op s).Far z:=by
    intro s us sc far
    have root:=((H.step s (by omega)).root_after (.inr far)).visible
    by_cases before:s< t
    · exact edge_hidden (H.ordered (s+1) (by omega)) (seen (s+1) (by omega) (by omega)) root
    · exact H.consecutive_seals last (by omega:t≤ s+1) (by omega) (by omega) cz zy root
  obtain ⟨e,don,targ,acq⟩:=H.clean_receipt (by omega) new clean
  exact ⟨e,don,targ,by omega,by omega⟩
theorem next_neighbor_receipt (H:Trace) {v t c z y f g}
    (first:(H.atTime v).Consecutive c z) (last:(H.atTime t).Consecutive c y)
    (vt:v≤ t) (endTime:t≤ H.n) (zy:z< y) (fv:H.Tag v z f) (gt:H.Tag t y g) :
    ∃e:H.Receipt,e.donor=c ∧ e.target=z ∧ v≤ e.acquire ∧ e.acquire< t ∧
      f≤ e.date ∧ e.date< g ∧
      ∀r:H.Receipt,r.donor=c → v≤ r.acquire → r.acquire< e.acquire → False:=by
  obtain ⟨e,ed,ez,ve,et⟩:=H.neighbor_durable first last vt endTime zy
  have oa:=H.ordered t endTime
  obtain ⟨cr,yr,cy,_⟩:=last.interior oa
  obtain ⟨_,_,cz,_⟩:=first.interior (H.ordered v (by omega))
  have early:=H.live_before_death endTime (root_mem cr)
  have tag:H.Tag e.acquire z e.date:=ez ▸ e.tagOnCapture
  have source:H.Capture e.acquire c z:=by simpa only [ed,ez] using e.pair
  have bounded:=e.valid
  have before:=e.before
  have dv:=fv.1
  have df:=tag.1
  have inc:f≤ e.date:=Nat.le_of_not_gt (fun lt=> tag.2.2 f lt (by omega) fv.2.1)
  have atRoot:(H.atTime (e.date+1)).Global z:=ez ▸ e.global_on_date
  obtain ⟨h,lo,hi,far⟩:=H.global_witness (by omega:e.date+1≤ t) endTime atRoot (by omega) zy yr
  have hg:h≤ g:=Nat.le_of_not_gt (fun lt=> gt.2.2 h lt hi (.inr far))
  refine ⟨e,ed,ez,ve,et,inc,by omega,?_⟩
  intro r rd vr re
  have old:H.Capture r.acquire c r.target:=by simpa only [rd] using r.pair
  obtain ⟨_,rr,cw,_⟩:=(H.capture_path old).interior (H.ordered _ (by omega))
  obtain ⟨_,zr,_,_⟩:=(H.capture_path source).interior (H.ordered _ (by omega))
  rcases Nat.lt_trichotomy r.target z with smaller|same|larger
  · exact H.consecutive_seals first vr (by omega) (by omega) cw smaller rr
  · rw [same] at old
    obtain ⟨u,ru,ue,hit⟩:=H.far_before_recapture (by omega) (by omega) old source re (by omega)
    have date:=r.tagOnCapture.1
    exact r.tagOnRelease.2.2 u (by omega) (by omega) (.inr (same ▸ hit))
  · exact H.capture_seals old (by omega:r.acquire≤ e.acquire) (by omega) (by omega) cz larger zr
end Trace
end DequeSplay
end
/- BEGIN source module Splay.AllAgeEndpoints -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Forest
theorem Consecutive.append_left {s:Forest} {c z:Nat} (h:s.Consecutive c z) (u:Forest) :
    (u++s).Consecutive c z:=by
  obtain ⟨pre,C,Z,post,rfl⟩:=h
  exact ⟨u++pre,C,Z,post,by simp⟩
theorem paired_suffix {s:Forest} {c z:Nat} (pair:(c,z)∈s.links) :
    (s.roots.getLast?=some z) ∨
    ∃y,s.Consecutive z y ∧ s.pairOff.Consecutive c y:=by
  induction s using pairOff.induct with
  | case1 | case2 => simp [links] at pair
  | case3 a A b B tail ih =>
    rcases List.mem_cons.mp pair with eq|deeper
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
      cases tail with
      | nil => exact .inl (by simp [roots])
      | cons y Y rest =>
        right; refine ⟨y,⟨one c A,B,Y,rest,rfl⟩,?_⟩
        cases rest with
        | nil => exact ⟨.nil,_,_,_,rfl⟩
        | cons d D rem => exact ⟨.nil,_,_,_,rfl⟩
    · rcases ih deeper with last|⟨y,old,newPath⟩
      · left
        have n:tail.roots≠[]:=by
          intro empty
          simp [empty] at last
        cases eq:tail.roots with
        | nil => contradiction
        | cons a' xs => simpa [roots,eq] using last
      · right; refine ⟨y,?_,?_⟩
        · exact old.append_left (cons a A (one b B))
        · exact newPath.append_left (one a (A++one b B))
end Forest
namespace Trace
theorem capture_receipt_or_margin (H:Trace) {t c z} (valid:t< H.n) (pair:H.Capture t c z) :
    (∃e:H.Receipt,e.donor=c ∧ e.target=z ∧ e.acquire=t) ∨
    (H.atTime t).roots.getLast?=some z:=by
  have pop:=(H.capture_installs valid pair).1
  have step:=H.step t valid
  rw [pop] at step
  obtain ⟨_,kids,rest,head,after⟩:=step.next_pop
  have inTail:(c,z)∈rest.links:=by simpa [Capture,pairs,pop,head] using pair
  rcases paired_suffix inTail with last|⟨y,old,newPath⟩
  · right
    have n:rest.roots≠[]:=by intro empty; simp [empty] at last
    cases eq:rest.roots with
    | nil => contradiction
    | cons a xs => simpa [head,roots,eq] using last
  · left
    have pth:(H.atTime t).Consecutive z y:=head ▸ old.append_left (one t kids)
    have next:(H.atTime (t+1)).Consecutive c y:=after ▸ newPath.append_left kids
    obtain ⟨e,ec,ez,lower,upper⟩:=H.neighbor_durable (H.capture_path pair) next
      (by omega) (by omega) ((pth.interior (H.ordered t (by omega))).2.2.1)
    exact ⟨e,ec,ez,by omega⟩
end Trace
end DequeSplay
end
/- BEGIN source module Splay.NeighborTransfer -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Trace
theorem Receipt.same_acquire {H:Trace} (a b:H.Receipt) (sameD:a.donor=b.donor)
    (sameY:a.target=b.target):a.acquire=b.acquire:=by
  have never {x y:H.Receipt} (p:x.donor=y.donor) (z:x.target=y.target):¬x.acquire< y.acquire:=by
    intro lt
    have xv:=x.valid
    have yv:=y.valid
    have xb:=x.before
    have yb:=y.before
    have yp:H.Capture y.acquire x.donor x.target:=by simpa only [p,z] using y.pair
    obtain ⟨u,lo,hi,far⟩:=H.far_before_recapture (by omega) (by omega) x.pair yp lt (by omega)
    have old:=x.tagOnCapture.1
    exact x.tagOnRelease.2.2 u (by omega) (by omega) (.inr far)
  have:=never sameD sameY
  have:=never sameD.symm sameY.symm
  omega
theorem Receipt.same_date {H:Trace} (a b:H.Receipt) (sameD:a.donor=b.donor)
    (sameY:a.target=b.target):a.date=b.date:=by
  have q:=a.same_acquire b sameD sameY
  exact H.tag_unique a.tagOnCapture (by simpa only [q,sameY] using b.tagOnCapture)
structure NeighborOrigin (H:Trace) where
  donor:Nat
  target:Nat
  seen:Nat
  date:Nat
  valid:seen≤ H.n
  path:(H.atTime seen).Consecutive donor target
  earliest:∀u,u< seen→¬(H.atTime u).Consecutive donor target
  tag:H.Tag seen target date
theorem neighbor_origin (H:Trace) {c z v:Nat} (hi:v≤ H.n)
    (path:(H.atTime v).Consecutive c z) :
    ∃a:H.NeighborOrigin,a.donor=c ∧ a.target=z ∧ a.seen≤ v:=by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases old:∃u,u< v ∧ (H.atTime u).Consecutive c z
    · obtain ⟨u,uv,event⟩:=old
      obtain ⟨a,d,y,s⟩:=ih u uv (by omega) event
      exact ⟨a,d,y,by omega⟩
    · have present:=(path.interior (H.ordered _ hi)).2.1
      obtain ⟨f,tag⟩:=H.tag_exists hi (root_mem present)
      exact ⟨⟨c,z,v,f,hi,path,fun u uv e=> old ⟨u,uv,e⟩,tag⟩,rfl,rfl,Nat.le_refl _⟩
namespace NeighborOrigin
variable {H:Trace}
theorem firstTag (a b:H.NeighborOrigin) (d:a.donor=b.donor) (y:a.target=b.target) :
    a.date=b.date:=by
  have vp:(H.atTime b.seen).Consecutive a.donor a.target:=by simpa only [d,y] using b.path
  have both:a.seen=b.seen:=by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun lt=> a.earliest _ lt vp)
    · exact Nat.le_of_not_gt (fun lt=> b.earliest _ lt (by simpa only [←d,←y] using a.path))
  exact H.tag_unique a.tag (by simpa only [both,y] using b.tag)
theorem chronological (a b:H.NeighborOrigin) (d:a.donor=b.donor) (y:a.target< b.target):a.seen< b.seen:=by
  apply Nat.lt_of_not_ge
  intro reverse
  have m:=H.consecutive_successor_mono (by simpa only [←d] using b.path :
    (H.atTime b.seen).Consecutive a.donor b.target) a.path reverse a.valid
  omega
theorem next_durable (a b:H.NeighborOrigin) (d:a.donor=b.donor) (y:a.target< b.target) :
    ∃e:H.Receipt,e.donor=a.donor ∧ e.target=a.target ∧
      a.seen≤ e.acquire ∧ e.acquire< b.seen ∧ a.date≤ e.date ∧ e.date< b.date ∧
      ∀r:H.Receipt,r.donor=a.donor→ a.seen≤ r.acquire→ r.acquire< e.acquire→ False:=by
  have before:=a.chronological b d y
  exact H.next_neighbor_receipt a.path (by simpa only [d] using b.path) (Nat.le_of_lt before) b.valid y a.tag b.tag
end NeighborOrigin
structure NeighborTransfer (H:Trace) where
  first:H.NeighborOrigin
  final:H.Receipt
  donor:final.donor=first.donor
  target:final.target=first.target
  acquired:first.seen≤ final.acquire
namespace NeighborTransfer
variable {H:Trace}
theorem lower (a:H.NeighborTransfer):a.first.date≤ a.final.date:=by
  have old:=a.first.tag
  have later:H.Tag a.final.acquire a.first.target a.final.date:=a.target ▸ a.final.tagOnCapture
  exact Nat.le_of_not_gt (fun lt=> later.2.2 _ lt (Nat.lt_of_lt_of_le old.1 a.acquired) old.2.1)
theorem ordered_intervals (a b:H.NeighborTransfer) (d:a.first.donor=b.first.donor)
    (y:a.first.target< b.first.target):a.final.date< b.first.date:=by
  obtain ⟨e,ed,ey,_,_,_,upper,_⟩:=a.first.next_durable b.first d y
  have same:=a.final.same_date e (a.donor.trans ed.symm) (a.target.trans ey.symm)
  omega
theorem previous_slab_unique (J:TimeSlabs) (a b:H.NeighborTransfer)
    (d:a.first.donor=b.first.donor) (ends:J.index a.final.date=J.index b.final.date)
    (earlyA:J.index a.first.date< J.index a.final.date)
    (earlyB:J.index b.first.date< J.index b.final.date):J.index a.first.date=J.index b.first.date:=by
  rcases Nat.lt_trichotomy a.first.target b.first.target with left|eq|right
  · have sort:=a.ordered_intervals b d left
    have inversion:=J.time_lt (show J.index b.first.date< J.index a.final.date by omega)
    omega
  · rw [a.first.firstTag b.first d eq]
  · have sort:=b.ordered_intervals a d.symm right
    have inversion:=J.time_lt (show J.index a.first.date< J.index b.final.date by omega)
    omega
theorem last_column_bound (J:TimeSlabs) (c b:Nat) (cols:List Nat) (distinct:cols.Nodup)
    (orig:∀i∈cols,∃a:H.NeighborTransfer,a.first.donor=c ∧ J.index a.final.date=b ∧ J.index a.first.date=i) :
    cols.length≤2:=by
  have below (i:Nat) (m:i∈cols):i≤ b:=by
    obtain ⟨a,_,ends,start⟩:=orig i m
    exact Nat.le_of_not_gt (fun gt=> Nat.not_lt_of_ge a.lower (J.time_lt (by omega)))
  have same (i j:Nat) (mi:i∈cols) (mj:j∈cols) (ib:i< b) (jb:j< b):i=j:=by
    obtain ⟨a,ad,ae,af⟩:=orig i mi
    obtain ⟨z,zd,ze,zf⟩:=orig j mj
    have result:=previous_slab_unique J a z (ad.trans zd.symm) (ae.trans ze.symm) (by omega) (by omega)
    omega
  cases cols with
  | nil => decide
  | cons i rest =>
    cases rest with
    | nil => simp
    | cons j rest =>
      cases rest with
      | nil => simp
      | cons k tail =>
        have mi:i∈i::j::k::tail:=by simp
        have mj:j∈i::j::k::tail:=by simp
        have mk:k∈i::j::k::tail:=by simp
        have di:=below i mi; have dj:=below j mj;have dk:=below k mk
        have ij:i≠j:=fun eq=>(List.nodup_cons.mp distinct).1 (by simp [eq])
        have jk:j≠k:=fun eq=>(List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1 (by simp [eq])
        have ik:i≠k:=fun eq=>(List.nodup_cons.mp distinct).1 (by simp [eq])
        by_cases ib:i=b
        · exact (jk (same j k mj mk (by omega) (by omega))).elim
        · by_cases jb:j=b
          · exact (ik (same i k mi mk (by omega) (by omega))).elim
          · exact (ij (same i j mi mj (by omega) (by omega))).elim
end NeighborTransfer
namespace NeighborOrigin
variable {H:Trace}
def Last (a:H.NeighborOrigin):=∀b:H.NeighborOrigin,b.donor=a.donor→ b.target≤ a.target
theorem last_unique_tag (a b:H.NeighborOrigin) (al:a.Last) (bl:b.Last) (same:a.donor=b.donor) :
    a.target=b.target ∧ a.date=b.date:=by
  have eq:=Nat.le_antisymm (bl a same) (al b same.symm)
  exact ⟨eq,a.firstTag b same eq⟩
theorem last_or_transfer (a:H.NeighborOrigin) :
    a.Last ∨ ∃e:H.NeighborTransfer,e.first=a ∧
      ∀r:H.Receipt,r.donor=a.donor→ a.seen≤ r.acquire→ r.acquire< e.final.acquire→ False:=by
  by_cases larger:∃b:H.NeighborOrigin,b.donor=a.donor ∧ a.target< b.target
  · obtain ⟨b,d,y⟩:=larger
    obtain ⟨e,ed,ey,lower,_,_,_,alone⟩:=a.next_durable b d.symm y
    exact .inr ⟨⟨a,e,ed,ey,lower⟩,rfl,alone⟩
  · exact .inl (fun b d=> Nat.le_of_not_gt (fun y=> larger ⟨b,d,y⟩))
theorem classify (a:H.NeighborOrigin) {t g:Nat}
    (seen:(H.atTime t).Consecutive a.donor a.target) (valid:t≤ H.n) (tag:H.Tag t a.target g) :
    g=a.date ∨ ∃e:H.NeighborMark,e.donor=a.donor ∧ e.target=a.target ∧ e.date=g:=by
  have early:a.seen≤ t:=Nat.le_of_not_gt (fun bad=> a.earliest _ bad seen)
  have f0:=a.tag.1
  have atG:=tag.1
  by_cases identical:g=a.date
  · exact .inl identical
  have increasing:a.date< g:=by
    apply Nat.lt_of_le_of_ne _ (Ne.symm identical)
    exact Nat.le_of_not_gt (fun reverse=> tag.2.2 _ reverse (by omega) a.tag.2.1)
  have post:a.seen≤ g:=Nat.le_of_not_gt (fun before=> a.tag.2.2 _ increasing before tag.2.1)
  obtain ⟨c,z,cz,_⟩:=seen.interior (H.ordered _ valid)
  have live:=H.live_before_death valid (root_mem c)
  obtain ⟨f,other⟩:=H.tag_exists valid (root_mem c)
  have far:=(H.increasing_tags valid cz c z other tag).2
  exact .inr ⟨⟨a.donor,a.target,g,a.seen,post,by omega,by omega,a.path,far⟩,rfl,rfl,rfl⟩
end NeighborOrigin
end Trace
end DequeSplay
end
/- BEGIN source module Splay.AllAgeDispatch -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Trace
namespace ResidentObservation
variable {H:Trace}
def slotEnd (o:H.ResidentObservation) (J:TimeSlabs):=J.upper (J.index o.right.date)
def pairedReceipt (o:H.ResidentObservation) (e:H.Receipt):Prop:=
  e.donor=o.left.target ∧ e.target=o.right.target ∧ e.acquire=o.row ∧ e.date=o.right.date
def changedMark (o:H.ResidentObservation) (m:H.NeighborMark):Prop:=
  m.donor=o.left.target ∧ m.target=o.right.target ∧ m.date=o.right.date
def origin (o:H.ResidentObservation) (a:H.NeighborOrigin):Prop:=
  a.donor=o.left.target ∧ a.target=o.right.target ∧ a.date=o.right.date ∧ a.seen≤ o.row
def transfer (o:H.ResidentObservation) (w:H.NeighborTransfer):Prop:=
  o.origin w.first ∧ ∀r:H.Receipt,r.donor=o.left.target → w.first.seen≤ r.acquire →
    r.acquire< w.final.acquire → False
def slabFree (J:TimeSlabs) (e:H.Receipt):Prop:=
  ∀r:H.Receipt,r.donor=e.donor → J.upper (J.index e.date)< r.acquire →
    r.acquire< e.acquire → False
def unpaired (o:H.ResidentObservation):Prop:=
  ¬H.Capture o.row o.left.target o.right.target
inductive Good (o:H.ResidentObservation) (J:TimeSlabs)
    (short:H.Receipt→ Prop):Prop where
  | late (late:o.slotEnd J< o.left.acquire) (small:short o.right)
  | paired (held:o.left.acquire≤ o.slotEnd J)
      (e:H.Receipt) (receipt:o.pairedReceipt e) (small:short e)
  | changed (held:o.left.acquire≤ o.slotEnd J) (exit:o.unpaired)
      (m:H.NeighborMark) (mark:o.changedMark m)
  | last (held:o.left.acquire≤ o.slotEnd J) (exit:o.unpaired)
      (a:H.NeighborOrigin) (matchOrigin:o.origin a) (lastName:a.Last)
  | transferred (held:o.left.acquire≤ o.slotEnd J) (exit:o.unpaired)
      (w:H.NeighborTransfer) (source:o.transfer w) (ok:slabFree J w.final ∨ short w.final)
inductive Bad (o:H.ResidentObservation) (J:TimeSlabs)
    (short:H.Receipt→ Prop):Prop where
  | late (afterCut:o.slotEnd J< o.left.acquire) (large:¬short o.right)
  | paired (held:o.left.acquire≤ o.slotEnd J)
      (e:H.Receipt) (receipt:o.pairedReceipt e) (large:¬short e)
  | transferred (held:o.left.acquire≤ o.slotEnd J) (exit:o.unpaired)
      (w:H.NeighborTransfer) (source:o.transfer w)
      (early:o.slotEnd J< w.first.seen) (large:¬short w.final)
theorem transfer_free (o:H.ResidentObservation) (J:TimeSlabs) (w:H.NeighborTransfer)
    (e:o.transfer w) (late:w.first.seen≤ o.slotEnd J):slabFree J w.final:=by
  obtain ⟨⟨owner,_,date,_⟩,none⟩:=e
  have monotone:=w.lower
  have within:J.index w.first.date ≤ J.index w.final.date:=
    Nat.le_of_not_gt (fun lt=> Nat.not_lt_of_ge monotone (J.time_lt lt))
  have bound:o.slotEnd J ≤ J.upper (J.index w.final.date):=by
    unfold slotEnd
    rw [←date]
    rcases Nat.lt_or_eq_of_le within with lt|same
    · exact Nat.le_trans (J.separates lt) (J.contains _)
    · exact Nat.le_of_eq (congrArg J.upper same)
  intro r d low high
  exact none r (d.trans (w.donor.trans owner)) (by omega) high
theorem paired_or_edge (o:H.ResidentObservation) (a:¬o.unpaired) :
    (∃e:H.Receipt,o.pairedReceipt e) ∨
      (H.atTime o.row).roots.getLast?=some o.right.target:=by
  have pair:H.Capture o.row o.left.target o.right.target:=Classical.byContradiction a
  rcases H.capture_receipt_or_margin o.row_lt_bound pair with ⟨e,c,z,t⟩|last
  · left
    have proper:H.Tag o.row o.right.target e.date:=by rw [←t,←z]; exact e.tagOnCapture
    exact ⟨e,c,z,t,H.tag_unique proper o.observed_tag⟩
  · exact .inr last
theorem cases_at (o:H.ResidentObservation) (J:TimeSlabs) (short:H.Receipt→ Prop) :
    o.Good J short ∨ o.Bad J short ∨
      (¬o.unpaired ∧ (H.atTime o.row).roots.getLast?=some o.right.target):=by
  classical
  by_cases late:o.slotEnd J< o.left.acquire
  · by_cases ok:short o.right
    · exact .inl (.late late ok)
    · exact .inr (.inl (.late late ok))
  have held:=Nat.le_of_not_gt late
  by_cases apart:o.unpaired
  · obtain ⟨u,d,z,seen⟩:=H.neighbor_origin o.leftLive.2.1 o.adjacent
    have aligned:(H.atTime o.row).Consecutive u.donor u.target:=by rw [d,z]; exact o.adjacent
    have tag:H.Tag o.row u.target o.right.date:=by rw [z]; exact o.observed_tag
    rcases u.classify aligned o.leftLive.2.1 tag with same|⟨m,md,mz,mt⟩
    · have source:o.origin u:=⟨d,z,same.symm,seen⟩
      rcases u.last_or_transfer with last|⟨w,sw,none⟩
      · exact .inl (.last held apart u source last)
      · have witness:o.transfer w:=by
          constructor
          · rw [sw]; exact source
          · intro r rd vr re
            exact none r (rd.trans d.symm) (sw ▸ vr) re
        by_cases after:w.first.seen≤ o.slotEnd J
        · exact .inl (.transferred held apart w witness (.inl (o.transfer_free J w witness after)))
        by_cases small:short w.final
        · exact .inl (.transferred held apart w witness (.inr small))
        · exact .inr (.inl (.transferred held apart w witness (Nat.lt_of_not_ge after) small))
    · exact .inl (.changed held apart m ⟨md.trans d,mz.trans z,mt⟩)
  · rcases o.paired_or_edge apart with ⟨e,receipt⟩|last
    · by_cases ok:short e
      · exact .inl (.paired held e receipt ok)
      · exact .inr (.inl (.paired held e receipt ok))
    · exact .inr (.inr ⟨apart,last⟩)
theorem transferred_bad_unique (a b:H.ResidentObservation)
    (J J':TimeSlabs) (w v:H.NeighborTransfer)
    (sw:a.transfer w) (sv:b.transfer v)
    (holdA:a.left.acquire≤ a.slotEnd J) (holdB:b.left.acquire≤ b.slotEnd J')
    (aboveA:a.slotEnd J< w.first.seen) (aboveB:b.slotEnd J'< v.first.seen)
    (edge:w.final=v.final):a=b:=by
  obtain ⟨⟨wc,wz,_,wa⟩,_⟩:=sw
  obtain ⟨⟨vc,vz,_,vb⟩,_⟩:=sv
  have sameC:w.first.donor=v.first.donor:=
    w.donor.symm.trans ((congrArg Receipt.donor edge).trans v.donor)
  have sameZ:w.first.target=v.first.target:=
    w.target.symm.trans ((congrArg Receipt.target edge).trans v.target)
  have ws:(H.atTime w.first.seen).Consecutive v.first.donor v.first.target:=by
    simpa only [←sameC,←sameZ] using w.first.path
  have vs:(H.atTime v.first.seen).Consecutive w.first.donor w.first.target:=by
    simpa only [sameC,sameZ] using v.first.path
  have sameRow:w.first.seen=v.first.seen:=Nat.le_antisymm
    (Nat.le_of_not_gt (fun low=> w.first.earliest _ low vs))
    (Nat.le_of_not_gt (fun low=> v.first.earliest _ low ws))
  have nameC:=wc.symm.trans (sameC.trans vc)
  have nameZ:=wz.symm.trans (sameZ.trans vz)
  have root:=(w.first.path.interior (H.ordered _ w.first.valid)).1
  have fixed:=a.left.first_cut_donor_unique b.left nameC a.leftLive b.leftLive
    wa (sameRow ▸ vb) (by omega) (by omega) (wc ▸ root)
  exact a.keys_determine b fixed nameC nameZ
theorem late_center_in_lag (o:H.ResidentObservation) (J:TimeSlabs)
    (late:o.slotEnd J< o.left.acquire) :
    o.right.date< o.left.acquire ∧ o.left.acquire< o.right.acquire:=by
  have clock:=J.contains o.right.date
  exact ⟨Nat.lt_of_le_of_lt clock late,o.captures_ordered⟩
end ResidentObservation
end Trace
end DequeSplay
end
/- BEGIN source module Splay.AllAgePhysicalBills -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open SplayAllAge
open scoped Classical
variable {H:Trace}
def macroPredecessors (U:Finset H.Receipt) (J:TimeSlabs) (e:H.Receipt):Finset H.Receipt:=
  U.filter (fun v => v.donor=e.donor ∧ J.upper (J.index e.date)< v.acquire ∧ v.acquire< e.acquire)
def receiptSlot (J:TimeSlabs) (e:H.Receipt):=(e.donor,J.index e.date)
theorem post_cut_receipts (U E:Finset H.Receipt) (J:TimeSlabs) (site:Nat × Nat) (k:Nat)
    (included:E⊆U) (one:∀e∈E,receiptSlot J e=site)
    (late:∀e∈E,J.upper (J.index e.date)< e.acquire)
    (short:∀e∈E,(macroPredecessors U J e).card< k):E.card≤ k:=by
  classical
  rcases E.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨e,he,greatest⟩:=E.exists_max_image Receipt.target ne
  have sub:E.erase e ⊆ macroPredecessors U J e:=by
    intro a ma
    obtain ⟨different,ha⟩:=Finset.mem_erase.mp ma
    have eq:=(one a ha).trans (one e he).symm
    obtain ⟨donor,column⟩:=Prod.ext_iff.mp eq
    change a.donor=e.donor at donor
    change J.index a.date=J.index e.date at column
    have earlier:a.target< e.target:=lt_of_le_of_ne (greatest a ha)
      (fun h => different (a.same_pair e donor h))
    exact Finset.mem_filter.mpr ⟨included ha,donor,column ▸ late a ha,
      a.capture_order_same_donor e donor earlier⟩
  have small:=(Finset.card_le_card sub).trans_lt (short e he)
  have remove:=Finset.card_erase_add_one he
  omega
namespace ResidentObservation
theorem late_prior_count (U:Finset H.Receipt) (J:TimeSlabs) (E:Finset H.ResidentObservation)
    (e:H.Receipt) (leftMem:∀o∈E,o.left∈U) (right:∀o∈E,o.right=e)
    (late:∀o∈E,J.upper (J.index o.right.date)< o.left.acquire) :
    E.card≤(macroPredecessors U J e).card:=by
  classical
  apply Finset.card_le_card_of_injOn (f:=ResidentObservation.left)
  · intro o mem
    have same:=right o mem
    obtain rfl:=same
    exact Finset.mem_filter.mpr ⟨leftMem _ mem,o.sameDonor,late _ mem,o.captures_ordered⟩
  · intro a ha b hb same
    exact extent same ((right a ha).trans (right b hb).symm)
      (a.unique_row b same ((right a ha).trans (right b hb).symm))
theorem late_slot_count (U:Finset H.Receipt) (J:TimeSlabs) (E:Finset H.ResidentObservation)
    (site:Nat × Nat) (k:Nat) (leftMem:∀o∈E,o.left∈U) (rightMem:∀o∈E,o.right∈U)
    (one:∀o∈E,receiptSlot J o.right=site)
    (late:∀o∈E,J.upper (J.index o.right.date)< o.left.acquire)
    (short:∀o∈E,(macroPredecessors U J o.right).card< k):E.card≤ k*k:=by
  classical
  let names:=E.image ResidentObservation.right
  have per {P:H.Receipt → Prop} (test:∀o∈E,P o.right):∀e∈names,P e:=by
    intro e he
    obtain ⟨o,ho,rfl⟩:=Finset.mem_image.mp he
    exact test _ ho
  apply two_stage_fiber E ResidentObservation.right names k k
  · intro o ho; exact Finset.mem_image_of_mem _ ho
  · apply post_cut_receipts U names J site k (fun _ h=> per rightMem _ h) (per one)
      (per (fun o h => (late _ h).trans o.captures_ordered)) (per short)
  · intro e he
    exact (late_prior_count U J _ e (fun o h => leftMem _ (Finset.mem_filter.mp h).1)
      (fun o h => (Finset.mem_filter.mp h).2) (fun o h => late _ (Finset.mem_filter.mp h).1)).trans
      (Nat.le_of_lt (per (P:=fun v => (macroPredecessors U J v).card< k) short e he))
theorem paired_slot_count (U:Finset H.Receipt) (J:TimeSlabs) (E:Finset H.ResidentObservation)
    (site:Nat × Nat) (k:Nat) (pay:H.ResidentObservation → H.Receipt)
    (pool:∀o∈E,pay o∈U) (one:∀o∈E,receiptSlot J (pay o)=site)
    (valid:∀o∈E,(pay o).donor=o.left.target ∧ (pay o).target=o.right.target ∧ (pay o).acquire=o.row)
    (late:∀o∈E,J.upper (J.index (pay o).date)<(pay o).acquire)
    (short:∀o∈E,(macroPredecessors U J (pay o)).card< k):E.card≤ k:=by
  classical
  let R:=E.image pay
  have per {P:H.Receipt → Prop} (test:∀o∈E,P (pay o)):∀e∈R,P e:=by
    intro e he
    obtain ⟨o,ho,rfl⟩:=Finset.mem_image.mp he
    exact test _ ho
  apply le_trans (b:=R.card)
  · apply Finset.card_le_card_of_injOn (f:=pay) (fun o h=> Finset.mem_image_of_mem _ h)
    intro a ha b hb same
    obtain ⟨ac,az,atA⟩:=valid a ha
    obtain ⟨bc,bz,atB⟩:=valid b hb
    exact a.paired_recapture_unique b (pay a) (pay b) ac az atA bc bz atB
      (ac.symm.trans ((congrArg Receipt.donor same).trans bc))
      (az.symm.trans ((congrArg Receipt.target same).trans bz))
  · exact post_cut_receipts U R J site k (fun _ h=> per pool _ h) (per one) (per late) (per short)
def middleSlot (J:TimeSlabs) (o:H.ResidentObservation):=(o.left.target,J.index o.right.date)
theorem early_injective (J:TimeSlabs) (a b:H.ResidentObservation)
    (same:middleSlot J a=middleSlot J b)
    (aHeld:a.left.acquire≤ a.slotEnd J) (aLive:a.slotEnd J≤ a.left.donor)
    (bHeld:b.left.acquire≤ b.slotEnd J) (bLive:b.slotEnd J≤ b.left.donor)
    (ua:a.unpaired) (ub:b.unpaired):a=b:=by
  obtain ⟨name,col⟩:=Prod.ext_iff.mp same
  change J.index a.right.date=J.index b.right.date at col
  have endEq:a.slotEnd J=b.slotEnd J:=congrArg J.upper col
  exact a.unpaired_cut_injective b name aHeld aLive (endEq ▸ bHeld) (endEq ▸ bLive) ua ub
theorem last_injective (J:TimeSlabs) (a b:H.ResidentObservation)
    (same:a.left.target=b.left.target)
    (aHeld:a.left.acquire≤ a.slotEnd J) (aLive:a.slotEnd J≤ a.left.donor)
    (bHeld:b.left.acquire≤ b.slotEnd J) (bLive:b.slotEnd J≤ b.left.donor)
    (ua:a.unpaired) (ub:b.unpaired)
    (aa bb:H.NeighborOrigin) (ha:a.origin aa) (hb:b.origin bb)
    (la:aa.Last) (lb:bb.Last):a=b:=by
  have d:=(aa.last_unique_tag bb la lb (ha.1.trans (same.trans hb.1.symm))).2
  have sameDate:=ha.2.2.1.symm.trans (d.trans hb.2.2.1)
  exact early_injective J a b (Prod.ext same (congrArg J.index sameDate))
    aHeld aLive bHeld bLive ua ub
theorem transferred_slot_count (J:TimeSlabs) (E:Finset H.ResidentObservation) (site:Nat × Nat)
    (held:∀o∈E,o.left.acquire≤ o.slotEnd J) (alive:∀o∈E,o.slotEnd J≤ o.left.donor)
    (unpaired:∀o∈E,o.unpaired)
    (pay:∀o∈E,∃w:H.NeighborTransfer,o.transfer w ∧ receiptSlot J w.final=site):E.card≤2:=by
  classical
  let col (o:H.ResidentObservation):=J.index o.right.date
  let cols:=E.image col
  have owner (o:H.ResidentObservation) (m:o∈E):o.left.target=site.1:=by
    obtain ⟨w,proper,eq⟩:=pay o m
    exact proper.1.1.symm.trans (w.donor.symm.trans (congrArg Prod.fst eq))
  have inj:Set.InjOn col (↑E:Set H.ResidentObservation):=by
    intro a ha b hb eq
    exact early_injective J a b (Prod.ext ((owner a ha).trans (owner b hb).symm) eq)
      (held a ha) (alive a ha) (held b hb) (alive b hb) (unpaired a ha) (unpaired b hb)
  have visible:=NeighborTransfer.last_column_bound (H:=H) J site.1 site.2 cols.toList cols.nodup_toList (by
    intro i hi
    obtain ⟨o,ho,rfl⟩:=Finset.mem_image.mp (Finset.mem_toList.mp hi)
    obtain ⟨w,proper,ends⟩:=pay o ho
    exact ⟨w,proper.1.1.trans (owner o ho),congrArg Prod.snd ends,congrArg J.index proper.1.2.2.1⟩)
  simpa [cols,Finset.card_image_of_injOn inj] using visible
end ResidentObservation
end DequeSplay.Trace
end
/- BEGIN source module Splay.AllAgeInventory -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
variable {H:Trace}
noncomputable instance observationFinite (H:Trace):Fintype H.ResidentObservation:=
  Fintype.ofInjective (fun a:H.ResidentObservation => (a.left,a.right)) (by
    intro a b same
    obtain ⟨l,r⟩:=Prod.ext_iff.mp same
    exact ResidentObservation.extent l r (a.unique_row b l r))
noncomputable abbrev receiptPool (H:Trace):Finset H.Receipt:=Finset.univ
noncomputable abbrev observationPool (H:Trace):Finset H.ResidentObservation:=Finset.univ
@[simp] theorem mem_receiptPool (H:Trace) (e:H.Receipt):e∈H.receiptPool:=Finset.mem_univ _
@[simp] theorem mem_observationPool (H:Trace) (o:H.ResidentObservation):o∈H.observationPool:=
  Finset.mem_univ _
theorem macro_le_trueLag (J:TimeSlabs) (e:H.Receipt) :
    (macroPredecessors H.receiptPool J e).card≤ e.trueLag:=by
  classical
  apply Finset.card_le_card_of_injOn (f:=Receipt.acquire)
  · intro v hv
    obtain ⟨_,d,f,ac⟩:=Finset.mem_filter.mp hv
    exact e.lagRows_iff.mpr ⟨v.before.trans v.valid,(J.contains _).trans_lt f,ac,v.target,d ▸ v.pair⟩
  · intro a ha b hb time
    have same:=(Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm
    apply a.same_pair b same
    rcases Nat.lt_trichotomy a.target b.target with lt|ident|gt
    · have:=a.capture_order_same_donor b same lt; omega
    · exact ident
    · have:=b.capture_order_same_donor a same.symm gt; omega
end DequeSplay.Trace
end
/- BEGIN source module Splay.CohortObservedBill -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest CohortBudget
noncomputable section
open Classical
namespace ActiveRow
variable {H:Trace}
theorem ordered_members (a:ActiveRow H):a.members.Pairwise (·<·):=by
  obtain ⟨pre,post,eq⟩:=a.path
  have h:=roots_sorted (H.ordered a.date a.valid.le)
  rw [eq] at h
  exact (List.pairwise_append.mp (List.pairwise_append.mp h).1).2.1
def receipts (a:ActiveRow H):List H.ResidentObservation:=
  (adj a.members).attach.map (fun p=> Classical.choose (a.observation (c:=p.val.1) (z:=p.val.2) p.property))
theorem receipt_fields (a:ActiveRow H) {o:H.ResidentObservation} (m:o∈a.receipts) :
    o.left.donor=a.donor ∧ o.row=a.date:=by
  obtain ⟨p,_,rfl⟩:=List.mem_map.mp m
  have h:=Classical.choose_spec (a.observation (c:=p.val.1) (z:=p.val.2) p.property)
  exact ⟨h.1,h.2.2.2⟩
theorem receipt_keys (a:ActiveRow H) :
    a.receipts.map (fun o=>(o.left.target,o.right.target))=adj a.members:=by
  unfold receipts
  rw [List.map_map]
  calc
    _ = (adj a.members).attach.map Subtype.val:=by
      apply List.map_congr_left
      intro p _
      have h:=Classical.choose_spec (a.observation (c:=p.val.1) (z:=p.val.2) p.property)
      exact Prod.ext h.2.1 h.2.2.1
    _ = _:=List.attach_map_subtype_val _
theorem adj_seconds (xs:List Nat):(adj xs).map Prod.snd = xs.tail:=by
  induction xs using adj.induct with
  | case1 | case2 => simp [adj]
  | case3 x y xs ih => simp [adj,List.tail,ih]
theorem receipts_targets_nodup (a:ActiveRow H):(a.receipts.map (fun o=> o.right.target)).Nodup:=by
  have target:=congrArg (List.map (Prod.snd (α:=Nat) (β:=Nat))) a.receipt_keys
  rw [List.map_map,adj_seconds] at target
  have sorted:=a.ordered_members
  rw [show (a.receipts.map fun o=> o.right.target)=a.members.tail from target]
  exact sorted.imp (fun h=> Nat.ne_of_lt h) |>.sublist (List.tail_sublist _)
def price (h:Nat→ Nat) (o:H.ResidentObservation):=
  min (h o.left.donor) (h o.left.target) - min (h o.left.donor) (h o.right.target)
def nonlast (o:H.ResidentObservation):=(H.atTime o.row).roots.getLast? ≠ some o.right.target
def eligible (H:Trace):=H.observationPool.filter (fun o=> nonlast o)
theorem bill_real (a:ActiveRow H) (h:Nat→ Nat) :
    bill (adj a.members) (drop (capped h a.donor))=bill a.receipts (price h):=by
  rw [←a.receipt_keys]
  unfold bill
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro o m
  simp only [Function.comp_apply,drop,capped,price,(a.receipt_fields m).1]
theorem row_payment (a:ActiveRow H) (h:Nat→ Nat) :
    bill (adj a.members) (drop (capped h a.donor)) ≤
    (∑ o∈(eligible H).filter (fun o=> o.left.donor=a.donor ∧ o.row=a.date),price h o)+h a.donor:=by
  let S:=a.receipts.toFinset
  let L:=S.filter nonlast
  let R:=S.filter (fun o=>¬nonlast o)
  have unique:=a.receipts_targets_nodup
  have nd:=List.Nodup.of_map _ unique
  have old:bill a.receipts (price h)=∑o∈S,price h o:=by
    simpa only [S,bill] using (List.sum_toFinset (price h) nd).symm
  have right:R.card≤1:=by
    apply Finset.card_le_one.mpr
    intro x xh y yh
    obtain ⟨xr,xc⟩:=Finset.mem_filter.mp xh
    obtain ⟨yr,yc⟩:=Finset.mem_filter.mp yh
    have xm:=List.mem_toFinset.mp xr
    have ym:=List.mem_toFinset.mp yr
    have same:x.right.target=y.right.target:=by
      have xt:(H.atTime x.row).roots.getLast?=some x.right.target:=Classical.byContradiction xc
      have yt:(H.atTime y.row).roots.getLast?=some y.right.target:=Classical.byContradiction yc
      rw [(a.receipt_fields xm).2] at xt
      rw [(a.receipt_fields ym).2] at yt
      exact Option.some.inj (xt.symm.trans yt)
    exact (List.nodup_map_iff_inj_on nd).mp unique x xm y ym same
  have small:∀o∈R,price h o≤ h a.donor:=by
    intro o m
    have xm:=List.mem_toFinset.mp (Finset.mem_filter.mp m).1
    rw [price,(a.receipt_fields xm).1]; omega
  have paidR:(∑o∈R,price h o)≤ h a.donor:=by
    have sums:=Finset.sum_le_sum small
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at sums
    exact sums.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (h a.donor) right)
  have sub:L ⊆ (eligible H).filter (fun o=> o.left.donor=a.donor ∧ o.row=a.date):=by
    intro o m
    obtain ⟨om,yes⟩:=Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨H.mem_observationPool _,yes⟩,a.receipt_fields (List.mem_toFinset.mp om)⟩
  rw [a.bill_real,old,←Finset.sum_filter_add_sum_filter_not S nonlast]
  exact Nat.add_le_add (Finset.sum_le_sum_of_subset sub) paidR
end ActiveRow
end
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortObservedSum -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open CohortBudget ActiveRow
noncomputable section
open Classical
variable {H:Trace}
def donorPool (H:Trace) (p:Nat):=(eligible H).filter (fun o=> o.left.donor=p)
private theorem partition_bound {X:Type*} [DecidableEq X] (E:Finset X) (D:Finset Nat)
    (classify:X→ Nat) (fee:X→ Nat) :
    (∑ t∈D,∑x∈E.filter (fun x=> classify x=t),fee x) ≤ ∑x∈E,fee x:=by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun x _=> by by_cases m:classify x∈D <;> simp [Finset.sum_ite_eq,m])
theorem one_donor_descents (H:Trace) (h:Nat→ Nat) (p:Nat) :
    (release H p).descents h ≤ (∑o∈donorPool H p,price h o)+(release H p).roundFee h:=by
  by_cases active:p< H.n ∧ H.op p=.pop p
  · let F:=track H p active.1 active.2
    let priceAt (t:Nat):=∑o∈(donorPool H p).filter (fun o=> o.row=t),price h o
    let raw (t:Nat):= bill (adj (F.members t)) (drop (capped h p))
    have per (t) (m:t∈F.dates):raw t≤ priceAt t+h p:=by
      obtain ⟨valid,start,_,step,_⟩:=F.mem_dates.mp m
      obtain ⟨pre,post,path,_⟩:=F.date_path m
      let row:=ActiveRow.ofFollow F (by omega:p< t) valid step pre post path
      have fine:=row.row_payment h
      change raw t≤(∑o∈(eligible H).filter (fun o=> o.left.donor=p ∧ o.row=t),price h o)+h p at fine
      simpa only [priceAt,donorPool,Finset.filter_filter] using fine
    have parts:bill F.dates priceAt≤∑o∈donorPool H p,price h o:=by
      have nodup:F.dates.Nodup:=(List.nodup_range (n:=H.n)).filter _
      rw [bill,←List.sum_toFinset priceAt nodup]
      exact partition_bound _ _ _ _
    have sums:=bill_mono (xs:=F.dates) per
    rw [bill_add] at sums
    have eq:bill F.dates (fun _=> h p)=F.dates.length*h p:=by simp [bill]
    rw [eq] at sums
    have cons:(release H p).descents h=bill F.dates raw:=by
      simp only [release,dif_pos active,releaseOf,Release.descents,bill,List.map_map]
      rfl
    have extra:F.dates.length*h p≤(release H p).roundFee h:=by
      simp only [release,dif_pos active,releaseOf,Release.roundFee,List.length_map]
      change F.dates.length*h p≤(1+F.dates.length)*h p
      exact Nat.mul_le_mul_right _ (by omega)
    rw [cons]
    exact sums.trans (Nat.add_le_add parts extra)
  · simp [release,active,Release.descents,bill,Release.roundFee]
theorem genuine_descents (H:Trace) (h:Nat→ Nat) :
    bill ((List.range H.n).map (release H)) (Release.descents h) ≤
      (∑o∈eligible H,price h o) + bill ((List.range H.n).map (release H)) (Release.roundFee h):=by
  simp only [bill_map]
  have part:=bill_mono (xs:=List.range H.n) (fun p _=> one_donor_descents H h p)
  rw [bill_add] at part
  apply part.trans
  apply Nat.add_le_add_right
  rw [bill,←List.sum_toFinset _ (List.nodup_range (n:=H.n))]
  exact partition_bound _ _ _ _
end
end DequeSplay.Cohort
end
/- BEGIN source module Splay.AllAgeLag -/
section
variable {α β γ:Type _}
namespace SplayAllAge
def lagCut (b g:ℕ):=(b*(g+1))^2
theorem distinct_lag_levels {I:Type*} (Z:Finset I) (gap:I → ℕ) (b ell:ℕ)
    (bp:1≤ b) (inject:Set.InjOn gap (↑Z:Set I))
    (fail:∀ z ∈ Z,lagCut b (gap z) ≤ ell):b*Z.card ≤ Nat.sqrt ell:=by
  classical
  let bound:=Nat.sqrt ell / b
  have fit:∀ z ∈ Z,gap z ∈ Finset.range bound:=by
    intro z hz
    have a:=Nat.le_sqrt'.mpr (fail z hz)
    change b*(gap z+1)≤ Nat.sqrt ell at a
    have lim:gap z+1 ≤ bound:=(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using a)
    exact Finset.mem_range.mpr (by omega)
  have card:=Finset.card_le_card_of_injOn gap fit inject
  rw [Finset.card_range] at card
  exact (Nat.mul_le_mul_left b card).trans (Nat.mul_div_le _ _)
theorem dyadic_height_budget (f:ℕ):2^(Nat.log2 (1+f)) ≤ 1+f:=by
  rw [Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self 2 (by omega)
theorem log_sqrt_fee (ell:ℕ) :
    (1+Nat.log2 (1+ell))*Nat.sqrt ell ≤ 4*ell:=by
  by_cases zero:ell = 0
  · simp [zero]
  let t:=Nat.log2 (1+ell)
  have exp:2^t ≤ 1+ell:=dyadic_height_budget ell
  have twice:1+t≤2*(t/2+1):=by omega
  have front:1+t≤2*2^(t/2):=twice.trans (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self)
  have half:(2^(t/2))*(2^(t/2)) ≤ 2^t:=by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sqrtRange:=Nat.lt_succ_sqrt ell
  change ell<(Nat.sqrt ell+1)*(Nat.sqrt ell+1) at sqrtRange
  have lim:(2^(t/2))*(2^(t/2)) ≤ (Nat.sqrt ell+1)*(Nat.sqrt ell+1):=
    half.trans (exp.trans (by omega))
  have root:=Nat.mul_self_le_mul_self_iff.mp lim
  have positive:1 ≤ Nat.sqrt ell:=Nat.le_sqrt.mpr (by omega)
  have slope:1+t ≤ 4*Nat.sqrt ell:=by omega
  have charge:=Nat.mul_le_mul_right (Nat.sqrt ell) slope
  have square:=Nat.sqrt_le ell
  change (1+t)*Nat.sqrt ell≤4*ell
  nlinarith only [charge,square]
theorem old_lag_bundle {I E:Type*} (preds:Finset I) (levels:I → Finset E)
    (gap:I → E → ℕ) (b ell C:ℕ) (bp:1≤ b)
    (rounds:preds.card ≤ C*(1+Nat.log2 (1+ell)))
    (inject:∀ c ∈ preds,Set.InjOn (gap c) (↑(levels c):Set E))
    (failed:∀ c ∈ preds,∀ j ∈ levels c,lagCut b (gap c j) ≤ ell) :
    b*(∑ c ∈ preds,(levels c).card) ≤ (4*C)*ell:=by
  have invoice:∀ c∈preds,b*(levels c).card ≤ Nat.sqrt ell:=
    fun c hc => distinct_lag_levels (levels c) (gap c) b ell bp (inject c hc) (failed c hc)
  have mass:=Finset.sum_le_sum invoice
  rw [← Finset.mul_sum] at mass
  simp only [Finset.sum_const,nsmul_eq_mul] at mass
  obtain bounds:=Nat.mul_le_mul_right (Nat.sqrt ell) rounds
  have fee:=Nat.mul_le_mul_left C (log_sqrt_fee ell)
  nlinarith only [mass,bounds,fee]
theorem single_lag_bundle {I:Type*} (levels:Finset I) (gap:I → ℕ) (b ell:ℕ)
    (bp:1≤ b) (inject:Set.InjOn gap (↑levels:Set I))
    (failed:∀ j ∈ levels,lagCut b (gap j) ≤ ell) :
    b*levels.card ≤ ell:=
  (distinct_lag_levels levels gap b ell bp inject failed).trans (Nat.sqrt_le_self ell)
end SplayAllAge
end
/- BEGIN source module Splay.AllAgeBadCoverage -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open SplayAllAge
noncomputable section
open Classical
@[ext] structure DropSite (H:DequeSplay.Trace) where
  obs:H.ResidentObservation
  level:ℕ
  slack:ℕ
namespace DropSite
variable {H:DequeSplay.Trace}
abbrev Site:=DropSite H
def top (s:Site (H:=H)) (h:ℕ→ℕ):=min (h s.obs.left.donor) (h s.obs.left.target)
def fits (s:Site (H:=H)) (h:ℕ→ℕ):=s.level ≤ s.top h ∧ s.slack=s.top h-s.level
def calendar (s:Site (H:=H)) (J:ℕ→ℕ→ TimeSlabs):=J s.level s.slack
theorem eq_of_gap {s t:Site (H:=H)} {h} (sf:s.fits h) (tf:t.fits h)
    (same:s.obs=t.obs) (gap:s.slack=t.slack):s=t:=by
  have equal:s.top h=t.top h:=by simp only [top,same]
  obtain ⟨sj,sg⟩:=sf
  obtain ⟨tj,tg⟩:=tf
  exact DropSite.ext same (by omega) gap
def Old (J:ℕ→ℕ→ TimeSlabs) (s:Site (H:=H)) (e:H.Receipt):Prop:=
  s.obs.right=e ∧ s.obs.slotEnd (s.calendar J)< s.obs.left.acquire
def Paired (s:Site (H:=H)) (e:H.Receipt):Prop:=s.obs.pairedReceipt e
def Final (J:ℕ→ℕ→ TimeSlabs) (s:Site (H:=H)) (e:H.Receipt):Prop:=
  ∃ w:H.NeighborTransfer,w.final=e ∧ s.obs.transfer w ∧
    s.obs.left.acquire ≤ s.obs.slotEnd (s.calendar J) ∧
    s.obs.slotEnd (s.calendar J)< w.first.seen
theorem same_old {s t:Site (H:=H)} {J e} (os:Old J s e) (ot:Old J t e)
    (c:s.obs.left.target=t.obs.left.target):s.obs=t.obs:=by
  have y:=congrArg Receipt.target (os.1.trans ot.1.symm)
  have p:=congrArg Receipt.donor (os.1.trans ot.1.symm)
  exact s.obs.keys_determine t.obs (s.obs.sameDonor.trans (p.trans t.obs.sameDonor.symm)) c y
theorem same_paired {s t:Site (H:=H)} {e} (os:Paired s e) (ot:Paired t e):s.obs=t.obs:=
  s.obs.paired_recapture_unique t.obs e e os.1 os.2.1 os.2.2.1 ot.1 ot.2.1 ot.2.2.1
    (os.1.symm.trans ot.1) (os.2.1.symm.trans ot.2.1)
theorem same_final {s t:Site (H:=H)} {J e} (os:Final J s e) (ot:Final J t e):s.obs=t.obs:=by
  obtain ⟨w,ws,sw,hs,es⟩:=os
  obtain ⟨v,wt,st,ht,et⟩:=ot
  exact s.obs.transferred_bad_unique t.obs (s.calendar J) (t.calendar J) w v sw st hs ht es et
    (ws.trans wt.symm)
def oldNames (Z:Finset (Site (H:=H))) (e:H.Receipt):Finset ℕ:=
  (Z.filter (fun s=> s.obs.right=e ∧ e.date< s.obs.left.acquire)).image
    (fun s=> s.obs.left.target)
theorem mem_oldNames {Z:Finset (Site (H:=H))} {s e J}
    (sz:s∈Z) (old:Old J s e):s.obs.left.target∈oldNames Z e:=by
  apply Finset.mem_image_of_mem
  apply Finset.mem_filter.mpr
  have relation:=(s.obs.late_center_in_lag _ old.2).1
  exact ⟨sz,old.1,old.1 ▸ relation⟩
theorem bad_mass (Z:Finset (Site (H:=H))) (J:ℕ→ℕ→ TimeSlabs) (h:ℕ→ℕ)
    (edges:Finset H.Receipt) (lag:H.Receipt→ℕ) (b C:ℕ) (bp:1≤ b)
    (complete:∀e:H.Receipt,e∈edges) (fit:∀s∈Z,s.fits h)
    (bad:∀s∈Z,s.obs.Bad (s.calendar J) (fun e=> lag e< lagCut b s.slack))
    (subrun:∀ e∈edges,(oldNames Z e).card≤ C*(1+Nat.log2 (1+lag e))) :
    b*Z.card ≤ (4*C+2)*(∑e∈edges,lag e):=by
  classical
  let fails (s:Site (H:=H)) (e:H.Receipt):=lagCut b s.slack ≤ lag e
  let A (e:H.Receipt) (c:ℕ):=Z.filter (fun s => s.obs.left.target=c ∧ Old J s e ∧ fails s e)
  let B (e:H.Receipt):=Z.filter (fun s=> Paired s e ∧ fails s e)
  let D (e:H.Receipt):=Z.filter (fun s=> Final J s e ∧ fails s e)
  let U (e:H.Receipt):=(oldNames Z e).biUnion (A e) ∪ B e ∪ D e
  have covered:Z⊆edges.biUnion U:=by
    intro s sz
    cases bad s sz with
    | late after big =>
      have old:Old J s s.obs.right:=⟨rfl,after⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨s.obs.right,complete _,Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
      apply Finset.mem_biUnion.mpr
      exact ⟨_,mem_oldNames sz old,Finset.mem_filter.mpr ⟨sz,rfl,old,Nat.le_of_not_gt big⟩⟩
    | paired _ e real big =>
      exact Finset.mem_biUnion.mpr ⟨e,complete _,Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨sz,real,Nat.le_of_not_gt big⟩))⟩
    | transferred early _ w real atFirst big =>
      exact Finset.mem_biUnion.mpr ⟨w.final,complete _,Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨sz,⟨w,rfl,real,early,atFirst⟩,Nat.le_of_not_gt big⟩)⟩
  have localFee (e:H.Receipt) (ee:e∈edges):b*(U e).card ≤ (4*C+2)*lag e:=by
    have old:=old_lag_bundle (oldNames Z e) (A e) (fun _ s=> s.slack) b (lag e) C bp (subrun e ee)
      (by
        intro c _ s hs t ht gap
        obtain ⟨sz,sc,so,_⟩:=Finset.mem_filter.mp hs
        obtain ⟨tz,tc,to',_⟩:=Finset.mem_filter.mp ht
        exact eq_of_gap (fit s sz) (fit t tz) (same_old so to' (sc.trans tc.symm)) gap)
      (by intro c _ s hs; exact (Finset.mem_filter.mp hs).2.2.2)
    have paired:=single_lag_bundle (B e) (fun s=> s.slack) b (lag e) bp
      (by
        intro s hs t ht gap
        obtain ⟨sz,sp,_⟩:=Finset.mem_filter.mp hs
        obtain ⟨tz,tp,_⟩:=Finset.mem_filter.mp ht
        exact eq_of_gap (fit s sz) (fit t tz) (same_paired sp tp) gap)
      (by intro s hs;exact (Finset.mem_filter.mp hs).2.2)
    have fin:=single_lag_bundle (D e) (fun s=> s.slack) b (lag e) bp
      (by
        intro s hs t ht gap
        obtain ⟨sz,sf,_⟩:=Finset.mem_filter.mp hs
        obtain ⟨tz,tf,_⟩:=Finset.mem_filter.mp ht
        exact eq_of_gap (fit s sz) (fit t tz) (same_final sf tf) gap)
      (by intro s hs;exact (Finset.mem_filter.mp hs).2.2)
    have counts:(U e).card≤(∑c∈oldNames Z e,(A e c).card)+(B e).card+(D e).card:=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_biUnion_le ..) _)) _)
    have mult:=Nat.mul_le_mul_left b counts
    simp only [Nat.mul_add] at mult
    nlinarith only [mult,old,paired,fin]
  have before:=(Finset.card_le_card covered).trans (Finset.card_biUnion_le ..)
  have sum:=Finset.sum_le_sum (s:=edges) localFee
  rw [←Finset.mul_sum,←Finset.mul_sum] at sum
  exact (Nat.mul_le_mul_left b before).trans sum
end DropSite
end
end DequeSplay.Trace
end
/- BEGIN source module Splay.AllAgePacking -/
section
variable {α β γ:Type _}
namespace SplayAllAge
def polyConst (d:ℕ):=(2*(d+1))^d
theorem polynomial_half_power (d g:ℕ):(g+1)^d ≤ polyConst d * 2^(g/2):=by
  let m:=2*(d+1)
  let q:=g/m
  have mp:0 < m:=by dsimp [m]; omega
  have small:=Nat.mod_lt g mp
  have eq:=Nat.mod_add_div g m
  have bound:g+1 ≤ m*(q+1):=by
    dsimp only [q]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have exp:q+1≤2^q:=Nat.lt_two_pow_self
  have qmul:q*d≤ g/2:=by
    have mul:m*q ≤ g:=Nat.mul_div_le g m
    dsimp only [m] at mul
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    nlinarith [show q*d*2 ≤ 2*(d+1)*q by nlinarith]
  calc
    (g+1)^d ≤ (m*2^q)^d:=Nat.pow_le_pow_left (bound.trans (Nat.mul_le_mul_left m exp)) _
    _ = m^d*2^(q*d):=by rw [Nat.mul_pow,Nat.pow_mul]
    _ ≤ _:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) qmul)
def triangle (t:ℕ):=
  ∑ g ∈ Finset.range (t+1),2^(g/2) * (∑ j ∈ Finset.range (t-g+1),2^j)
private theorem geom (t:ℕ):(∑ j ∈ Finset.range t,(2:ℕ)^j) ≤ 2^t:=by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ,Nat.pow_succ]; omega
theorem dyadic_triangle:∀ t,triangle t ≤ 6*2^t
  | 0 => by decide
  | 1 => by decide
  | t+2 => by
    have split:triangle (t+2) =
        2*triangle t + (∑ j ∈ Finset.range (t+2),2^j) + (∑ j ∈ Finset.range (t+3),2^j):=by
      unfold triangle
      rw [Finset.sum_range_succ',Finset.sum_range_succ']
      simp only [Nat.zero_add,show 1/2=0 by decide,Nat.sub_zero,pow_zero,one_mul,
        show t+2-1+1=t+2 by omega]
      congr 2
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        have a:(g+1+1)/2 = g/2+1:=by omega
        have b:t+2-(g+1+1) = t-g:=by omega
        rw [a,b,Nat.pow_succ]
        ring
    have small:=dyadic_triangle t
    have a:=geom (t+2)
    have b:=geom (t+3)
    rw [split]
    rw [show 2^(t+3) = (2:ℕ)^t*8 by rw [Nat.pow_add]] at b
    rw [show 2^(t+2) = (2:ℕ)^t*4 by rw [Nat.pow_add]] at a ⊢
    omega
private theorem clipSum (S D:Finset ℕ) (f:ℕ → ℕ) :
    (∑ a ∈ S,if a∈D then f a else 0) ≤ ∑ a ∈ D,f a:=by
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset (fun _ h => (Finset.mem_filter.mp h).2)
theorem single_height (d t:ℕ) (J G:Finset ℕ) :
    (∑ g ∈ G,∑ j ∈ J,if j+g ≤ t then (g+1)^d*2^j else 0) ≤
      (6*polyConst d)*2^t:=by
  classical
  have bound (g:ℕ) :
      (∑ j ∈ J,if j+g≤ t then (g+1)^d*2^j else 0) ≤
        if g ∈ Finset.range (t+1) then
          polyConst d* (2^(g/2) * ∑ j ∈ Finset.range (t-g+1),2^j) else 0:=by
    by_cases inside:g≤ t
    · have trueG:g ∈ Finset.range (t+1):=Finset.mem_range.mpr (by omega)
      simp only [trueG,↓reduceIte]
      calc
        _ = ∑ j ∈ J,if j ∈ Finset.range (t-g+1) then (g+1)^d*2^j else 0:=by
          apply Finset.sum_congr rfl; intro j _
          have equiv:j+g≤ t ↔ j∈Finset.range (t-g+1):=by simp only [Finset.mem_range]; omega
          simp [equiv]
        _ ≤ _:=clipSum _ _ _
        _ = (g+1)^d * ∑ j ∈ Finset.range (t-g+1),2^j:=(Finset.mul_sum ..).symm
        _ ≤ _:=by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (polynomial_half_power d g)
    · have none:∀ j,¬ j+g≤ t:=by omega
      have noG:g ∉ Finset.range (t+1):=by simp; omega
      simp [none,noG]
  calc
    _ ≤ _:=Finset.sum_le_sum (fun g _ => bound g)
    _ ≤ _:=clipSum _ _ _
    _ = polyConst d * triangle t:=(Finset.mul_sum ..).symm
    _ ≤ _:=by
      have lift:=Nat.mul_le_mul_left (polyConst d) (dyadic_triangle t)
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using lift
theorem height_packing {V:Type*} (A:Finset V) (h:V → ℕ)
    (d:ℕ) (J G:Finset ℕ) :
    (∑ j ∈ J,∑ g ∈ G,((g+1)^d*2^j)*(A.filter (fun v => j+g≤ h v)).card) ≤
      (6*polyConst d)*(∑ v ∈ A,2^(h v)):=by
  classical
  calc
    _ = ∑ j ∈ J,∑ g ∈ G,∑ v ∈ A,if j+g≤ h v then (g+1)^d*2^j else 0:=by
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro g _
      rw [← Finset.sum_filter]; simp [Nat.mul_comm]
    _ = ∑ v ∈ A,∑ g ∈ G,∑ j ∈ J,if j+g≤ h v then (g+1)^d*2^j else 0:=by
      rw [Finset.sum_comm]
      apply Eq.trans (Finset.sum_congr rfl (fun g _ => Finset.sum_comm))
      exact Finset.sum_comm
    _ ≤ ∑ v ∈ A,(6*polyConst d)*2^(h v):=
      Finset.sum_le_sum (fun v _ => single_height d (h v) J G)
    _ = _:=(Finset.mul_sum ..).symm
end SplayAllAge
end
/- BEGIN source module Splay.AllAgeBills -/
section
variable {α β γ:Type _}
namespace SplayAllAge
def gainHeight {V:Type _} (F:V → ℕ) (v:V):=Nat.log2 (1+F v)
theorem polynomial_cut (b g degree:ℕ) :
    (lagCut b g+1)^degree ≤ (b^2+1)^degree*(g+1)^(2*degree):=by
  have growth:lagCut b g+1 ≤ (b^2+1)*(g+1)^2:=by
    unfold lagCut
    rw [Nat.mul_pow]
    nlinarith [Nat.zero_le (g*g)]
  calc
    _ ≤ ((b^2+1)*(g+1)^2)^degree:=Nat.pow_le_pow_left growth _
    _ = _:=by rw [Nat.mul_pow,Nat.pow_mul]
theorem good_sum {V:Type*} (A:Finset V) (F:V → ℕ) (J G:Finset ℕ)
    (b C degree:ℕ) (good:ℕ → ℕ → ℕ)
    (per:∀ j∈J,∀ g∈G,good j g ≤ C*(lagCut b g+1)^degree*2^j*
      (A.filter (fun v => j+g ≤ gainHeight F v)).card) :
    (∑ j∈J,∑ g∈G,good j g) ≤
      ((C*(b^2+1)^degree)*(6*polyConst (2*degree)))*(A.card+∑ v∈A,F v):=by
  classical
  let D:=C*(b^2+1)^degree
  let rows j g:=(A.filter (fun v => j+g ≤ gainHeight F v)).card
  have comparison:∀ j∈J,∀ g∈G,good j g ≤
      D*((g+1)^(2*degree)*2^j*rows j g):=by
    intro j hj g hg
    have fac:=Nat.mul_le_mul_left C (polynomial_cut b g degree)
    have fee:=Nat.mul_le_mul_right (rows j g) (Nat.mul_le_mul_right (2^j) fac)
    exact (per j hj g hg).trans (by simpa [D,Nat.mul_assoc] using fee)
  have packed:=height_packing A (gainHeight F) (2*degree) J G
  have keyBill:(∑ v∈A,2^gainHeight F v) ≤ A.card+∑ v∈A,F v:=by
    have one:=Finset.sum_le_sum (s:=A) (fun v _ => dyadic_height_budget (F v))
    simpa [gainHeight,Finset.sum_add_distrib] using one
  calc
    _ ≤ ∑ j∈J,∑ g∈G,D*((g+1)^(2*degree)*2^j*rows j g):=
      Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (comparison j hj))
    _ = D*(∑ j∈J,∑ g∈G,(g+1)^(2*degree)*2^j*rows j g):=by simp only [Finset.mul_sum]
    _ ≤ D*((6*polyConst (2*degree))*(∑ v∈A,2^gainHeight F v)):=Nat.mul_le_mul_left D packed
    _ ≤ D*((6*polyConst (2*degree))*(A.card+∑ v∈A,F v)):=Nat.mul_le_mul_left D (Nat.mul_le_mul_left _ keyBill)
    _ = _:=by simp only [D,Nat.mul_assoc]
end SplayAllAge
end
/- BEGIN source module Splay.AllAgeIncidences -/
section
variable {α β γ:Type _}
namespace SplayAllAge
def sitesAt {X:Type*} (E:Finset X) (upper lower:X → ℕ) (j g:ℕ):=
  E.filter (fun e => lower e< j ∧ j≤ upper e ∧ upper e-j=g)
theorem level_sum {X:Type*} (E:Finset X) (upper lower:X → ℕ) (t:ℕ)
    (high:∀e∈E,upper e ≤ t) :
    (∑ e∈E,(upper e - lower e)) =
      ∑ j∈Finset.range (t+1),∑ g∈Finset.range (t+1),(sitesAt E upper lower j g).card:=by
  classical
  let R:=Finset.range (t+1)
  let mask (e:X) (j g:ℕ):ℕ:=if lower e< j ∧ j≤ upper e ∧ upper e-j=g then 1 else 0
  have perKey (e:X) (he:e∈E):upper e - lower e = ∑ j∈R,∑g∈R,mask e j g:=by
    have count (j:ℕ):(∑ g∈R,mask e j g) = if lower e< j ∧ j≤ upper e then 1 else 0:=by
      by_cases hit:lower e< j ∧ j≤ upper e
      · have gap:upper e-j ∈ R:=Finset.mem_range.mpr (by have:=high e he; omega)
        simp only [hit,↓reduceIte]
        have eq (g:ℕ):mask e j g = if upper e-j=g then 1 else 0:=by simp [mask,hit.1,hit.2]
        simp only [eq]
        simp [Finset.sum_ite_eq,gap]
      · have none (g:ℕ):mask e j g=0:=by
          simp only [mask]
          rw [if_neg (fun h => hit ⟨h.1,h.2.1⟩)]
        simp [hit,none]
    simp_rw [count]
    rw [← Finset.sum_filter]
    have eq:R.filter (fun j=> lower e< j ∧ j≤ upper e) = Finset.Ioc (lower e) (upper e):=by
      ext j
      simp only [R,Finset.mem_filter,Finset.mem_range,Finset.mem_Ioc]
      have:=high e he
      omega
    simp [eq]
  have rhs (j g:ℕ):(sitesAt E upper lower j g).card = ∑ e∈E,mask e j g:=by
    simp [mask,← Finset.sum_filter,sitesAt]
  change _ = ∑ j∈R,∑g∈R,(sitesAt E upper lower j g).card
  simp_rw [rhs]
  calc
    _ = ∑ e∈E,∑ j∈R,∑g∈R,mask e j g:=Finset.sum_congr rfl perKey
    _ = ∑ j∈R,∑e∈E,∑g∈R,mask e j g:=Finset.sum_comm
    _ = _:=Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
theorem coordinate_cover {X:Type*} [DecidableEq X] (E:Finset X)
    (upper lower:X → ℕ) (t:ℕ) (high:∀ e∈E,upper e≤ t)
    (good bad:ℕ → ℕ → Finset X)
    (classify:∀ j∈Finset.range (t+1),∀ g∈Finset.range (t+1),
      sitesAt E upper lower j g ⊆ good j g ∪ bad j g) :
    (∑e∈E,(upper e - lower e)) ≤
      (∑j∈Finset.range (t+1),∑g∈Finset.range (t+1),(good j g).card) +
      (∑j∈Finset.range (t+1),∑g∈Finset.range (t+1),(bad j g).card):=by
  rw [level_sum E upper lower t high]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j hj=> Finset.sum_le_sum (fun g hg =>
    (Finset.card_le_card (classify j hj g hg)).trans (Finset.card_union_le _ _)))
end SplayAllAge
end
/- BEGIN source module Splay.AllAgeSuccesses -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open SplayAllAge
open scoped Classical
variable {H:Trace}
structure GoodWindows (H:Trace) (J:TimeSlabs) (A:Finset Nat) (k K B C:Nat):Prop where
  receipt:∀E:Finset H.Receipt,
    (∀e∈E,e.donor∈A) → (∀e∈E,(H.farTimes e.target).length≤ K) →
    (∀e∈E,(macroPredecessors E J e).card< k) →
    (E.image (receiptSlot J)).card≤ C*(k+1)*B*A.card
  changed:∀S:Finset (Nat × Nat),(∀i∈S,∃m:H.NeighborMark,
    (m.donor,J.index m.date)=i ∧ m.donor∈A ∧ (H.farTimes m.target).length≤ K) →
    S.card≤ C*B*A.card
private noncomputable def imageBill {X Y:Type*} [DecidableEq Y] {S:Finset X}
    (code:X→ Y) {b m:Nat} (occ:(S.image code).card≤ b)
    (fiber:∀i,(S.filter (fun x=> code x=i)).card ≤ m):FiberReceipt S Y b m:=
  ⟨S.image code,code,(fun _ h=> Finset.mem_image_of_mem _ h),occ,(fun i _=> fiber i)⟩
private theorem single_site {X S:Type*} [DecidableEq S] (U:Finset X) (code:X→ S)
    (separate:Set.InjOn code (↑U:Set X)) (i:S):(U.filter (fun x=> code x=i)).card≤1:=by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ma,ca⟩:=Finset.mem_filter.mp ha
  obtain ⟨mb,cb⟩:=Finset.mem_filter.mp hb
  exact separate ma mb (ca.trans cb.symm)
private theorem occupied_receipts {X:Type*} {J:TimeSlabs} {A:Finset Nat} {k K B C:Nat}
    (W:GoodWindows H J A k K B C) (S:Finset X) (pay:X→ H.Receipt)
    (high:∀o∈S,(pay o).donor∈A) (cap:∀o∈S,(H.farTimes (pay o).target).length≤ K)
    (short:∀o∈S,(macroPredecessors H.receiptPool J (pay o)).card< k) :
    (S.image (fun o=> receiptSlot J (pay o))).card≤ C*(k+1)*B*A.card:=by
  classical
  let E:=S.image pay
  have liftP {P:H.Receipt → Prop} (h:∀o∈S,P (pay o)):∀e∈E,P e:=by
    intro e he; obtain ⟨o,m,rfl⟩:=Finset.mem_image.mp he; exact h _ m
  have root:=W.receipt E (liftP high) (liftP cap) (by
    intro e he
    have capE:=liftP (P:=fun v => (macroPredecessors H.receiptPool J v).card< k) short e he
    apply Nat.lt_of_le_of_lt _ capE
    apply Finset.card_le_card
    intro f hf; exact Finset.mem_filter.mpr ⟨H.mem_receiptPool f,(Finset.mem_filter.mp hf).2⟩)
  simpa [E,Finset.image_image,Function.comp_def] using root
namespace ResidentObservation
def lateBranch (J:TimeSlabs) (short:H.Receipt→ Prop) (o:H.ResidentObservation):=
  o.slotEnd J< o.left.acquire ∧ short o.right
def pairedBranch (J:TimeSlabs) (short:H.Receipt→ Prop) (o:H.ResidentObservation):=
  o.left.acquire≤ o.slotEnd J ∧ ∃e,o.pairedReceipt e ∧ short e
def changedBranch (J:TimeSlabs) (o:H.ResidentObservation):=
  o.left.acquire≤ o.slotEnd J ∧ o.unpaired ∧ ∃m,o.changedMark m
def lastBranch (J:TimeSlabs) (o:H.ResidentObservation):=
  o.left.acquire≤ o.slotEnd J ∧ o.unpaired ∧ ∃a,o.origin a ∧ a.Last
def transferredBranch (J:TimeSlabs) (short:H.Receipt→ Prop) (o:H.ResidentObservation):=
  o.left.acquire≤ o.slotEnd J ∧ o.unpaired ∧ ∃w,o.transfer w ∧ (slabFree J w.final ∨ short w.final)
private theorem zero_or_short {J:TimeSlabs} {k:Nat} (pos:0< k) (short:H.Receipt→ Prop)
    (valid:∀e,short e → (macroPredecessors H.receiptPool J e).card< k) (e:H.Receipt)
    (h:slabFree J e ∨ short e):(macroPredecessors H.receiptPool J e).card< k:=by
  rcases h with free|ok
  · have empty:macroPredecessors H.receiptPool J e=∅:=Finset.eq_empty_iff_forall_notMem.mpr (by
      intro v hv
      obtain ⟨_,same,lo,hi⟩:=Finset.mem_filter.mp hv
      exact free v same lo hi)
    simpa [empty] using pos
  · exact valid _ ok
noncomputable def actual_group (G:Finset H.ResidentObservation) (J:TimeSlabs) (A:Finset Nat)
    (k K B C:Nat) (pos:0< k) (short:H.Receipt→ Prop)
    (sound:∀e,short e→(macroPredecessors H.receiptPool J e).card< k)
    (W:GoodWindows H J A k K B C) (goods:∀o∈G,o.Good J short)
    (oldHigh:∀o∈G,o.right.donor∈A) (centerHigh:∀o∈G,o.left.target∈A)
    (low:∀o∈G,(H.farTimes o.right.target).length≤ K)
    (live:∀o∈G,o.slotEnd J≤ o.left.donor):AllAgeGroup G (Nat×Nat) Nat C k B A.card:=by
  classical
  let L:=G.filter (lateBranch J short)
  let P:=G.filter (pairedBranch J short)
  let M:=G.filter (changedBranch J)
  let Z:=G.filter (lastBranch J)
  let F:=G.filter (transferredBranch J short)
  have specL (o) (h:o∈L):o∈G ∧ lateBranch J short o:=Finset.mem_filter.mp h
  have specP (o) (h:o∈P):o∈G ∧ pairedBranch J short o:=Finset.mem_filter.mp h
  have specM (o) (h:o∈M):o∈G ∧ changedBranch J o:=Finset.mem_filter.mp h
  have specZ (o) (h:o∈Z):o∈G ∧ lastBranch J o:=Finset.mem_filter.mp h
  have specF (o) (h:o∈F):o∈G ∧ transferredBranch J short o:=Finset.mem_filter.mp h
  refine ⟨L,P,M,Z,F,?_,?_,?_,?_,?_,?_⟩
  · intro o ho
    simp only [L,P,M,Z,F,Finset.mem_union,Finset.mem_filter]
    cases goods o ho with
    | late a b => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ho,a,b⟩)))
    | paired a e b c => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ho,a,e,b,c⟩)))
    | changed a b m c => exact Or.inl (Or.inl (Or.inr ⟨ho,a,b,m,c⟩))
    | last a b e c d => exact Or.inl (Or.inr ⟨ho,a,b,e,c,d⟩)
    | transferred a b w c d => exact Or.inr ⟨ho,a,b,w,c,d⟩
  · apply imageBill (fun o=> receiptSlot J o.right)
    · exact occupied_receipts W L ResidentObservation.right (fun o h=> oldHigh _ (specL o h).1)
        (fun o h=> low _ (specL o h).1) (fun o h=> sound _ (specL o h).2.2)
    · intro i
      apply le_trans (late_slot_count H.receiptPool J _ i k (fun _ _=> H.mem_receiptPool _)
        (fun _ _=> H.mem_receiptPool _) (fun _ h=>(Finset.mem_filter.mp h).2)
        (fun o h=>(specL o (Finset.mem_filter.mp h).1).2.1)
        (fun o h=> sound _ (specL o (Finset.mem_filter.mp h).1).2.2))
      nlinarith
  · let pay (o:H.ResidentObservation):=if m:o∈P then Classical.choose (specP o m).2.2 else o.right
    have receipt (o) (m:o∈P):o.pairedReceipt (pay o) ∧ short (pay o):=by
      simpa [pay,m] using Classical.choose_spec (specP o m).2.2
    apply imageBill (fun o=> receiptSlot J (pay o))
    · exact occupied_receipts W P pay (fun o m => (receipt o m).1.1 ▸ centerHigh _ (specP o m).1)
        (fun o m => (receipt o m).1.2.1 ▸ low _ (specP o m).1)
        (fun o m => sound _ (receipt o m).2)
    · intro i
      apply le_trans (paired_slot_count H.receiptPool J _ i k pay (fun _ _=> H.mem_receiptPool _)
        (fun _ h=>(Finset.mem_filter.mp h).2) (fun o h=> by
          obtain ⟨c,z,t,_⟩:=(receipt o (Finset.mem_filter.mp h).1).1; exact ⟨c,z,t⟩)
        (fun o h=> by
          have m:=(Finset.mem_filter.mp h).1
          obtain ⟨_,_,t,d⟩:=(receipt o m).1
          rw [d,t]
          exact (live o (specP o m).1).trans_lt o.leftLive.1)
        (fun o h=> sound _ (receipt o (Finset.mem_filter.mp h).1).2))
      omega
  · apply imageBill (middleSlot J)
    · apply W.changed
      intro i h
      obtain ⟨o,m,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨e,ed,ez,ef⟩:=(specM o m).2.2.2
      exact ⟨e,Prod.ext ed (congrArg J.index ef),ed ▸ centerHigh o (specM o m).1,ez ▸ low o (specM o m).1⟩
    · intro i
      apply le_trans (single_site M (middleSlot J) (fun a ha b hb eq=>
        early_injective J a b eq (specM a ha).2.1 (live _ (specM a ha).1)
          (specM b hb).2.1 (live _ (specM b hb).1) (specM a ha).2.2.1 (specM b hb).2.2.1) i)
      decide
  · apply imageBill (fun o=> o.left.target)
    · apply Finset.card_le_card
      intro x hx; obtain ⟨o,h,rfl⟩:=Finset.mem_image.mp hx; exact centerHigh _ (specZ _ h).1
    · intro i
      apply le_trans (single_site Z (fun o=> o.left.target) (fun a ha b hb eq=> by
        obtain ⟨aa,ma,la⟩:=(specZ a ha).2.2.2
        obtain ⟨bb,mb,lb⟩:=(specZ b hb).2.2.2
        exact last_injective J a b eq (specZ a ha).2.1 (live _ (specZ a ha).1)
          (specZ b hb).2.1 (live _ (specZ b hb).1) (specZ a ha).2.2.1 (specZ b hb).2.2.1 aa bb ma mb la lb) i)
      decide
  · let pay (o:H.ResidentObservation):=if m:o∈F then (Classical.choose (specF o m).2.2.2).final else o.right
    have receipt (o) (m:o∈F):∃w:H.NeighborTransfer,o.transfer w ∧ w.final=pay o ∧
        (slabFree J w.final ∨ short w.final):=by
      let w:=Classical.choose (specF o m).2.2.2
      have s:=Classical.choose_spec (specF o m).2.2.2
      exact ⟨w,s.1,by simp [w,pay,m],s.2⟩
    apply imageBill (fun o=> receiptSlot J (pay o))
    · apply occupied_receipts W F pay
      · intro o m; obtain ⟨w,h,done,_⟩:=receipt o m; rw [←done]
        exact (w.donor.trans h.1.1) ▸ centerHigh o (specF o m).1
      · intro o m; obtain ⟨w,h,done,_⟩:=receipt o m; rw [←done]
        exact (w.target.trans h.1.2.1) ▸ low o (specF o m).1
      · intro o m; obtain ⟨w,h,eq,ok⟩:=receipt o m
        exact eq ▸ zero_or_short pos short sound _ ok
    · intro i
      apply le_trans (transferred_slot_count J _ i (fun o h=>(specF o (Finset.mem_filter.mp h).1).2.1)
        (fun o h=> live o (specF o (Finset.mem_filter.mp h).1).1)
        (fun o h=>(specF o (Finset.mem_filter.mp h).1).2.2.1) (fun o h=> by
          obtain ⟨m,atSite⟩:=Finset.mem_filter.mp h
          obtain ⟨w,ok,eq,_⟩:=receipt o m
          exact ⟨w,ok,(congrArg (receiptSlot J) eq).trans atSite⟩))
      decide
end ResidentObservation
end DequeSplay.Trace
end
/- BEGIN source module Splay.TransferNeighborBills -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open SplayAllAge
noncomputable section
namespace NeighborSites
def rowRank (A:Finset Nat) (s:Nat):=(A.filter (· < s)).card
theorem rowRank_mono (A:Finset Nat):Monotone (rowRank A):=by
  intro x y le
  apply Finset.card_le_card
  intro t m
  obtain ⟨inA,small⟩:=Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨inA,Nat.lt_of_lt_of_le small le⟩
theorem rowRank_strict (A:Finset Nat) {x y:Nat} (m:x∈A) (lt:x< y) :
    rowRank A x< rowRank A y:=by
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro t mem
    obtain ⟨inA,small⟩:=Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨inA,Nat.lt_trans small lt⟩
  · intro sub
    have:=Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨m,lt⟩))
    omega
theorem rowRank_inRange (A:Finset Nat) {x:Nat} (m:x∈A):rowRank A x< A.card:=by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro sub
  have:=(Finset.mem_filter.mp (sub m)).2
  omega
theorem budget {H:DequeSplay.Trace} (sites:Finset (Nat×Nat)) (A:Finset Nat)
    (J:TimeSlabs) (K C:Nat)
    (hit:∀p∈sites,p.1∈A ∧ p.2< C ∧ ∃e:H.NeighborMark,
      e.donor=p.1 ∧ J.index e.date=p.2 ∧ (H.farTimes e.target).length≤ K) :
    sites.card≤ DequeSoft.coefficient*((K+2)*max A.card C):=by
  classical
  apply Nat.le_trans _ (H.neighborMatrix_budget K A.card C (rowRank A) J.index
    (fun h=> Nat.lt_of_not_ge (fun le=> Nat.not_lt_of_ge (rowRank_mono A le) h)) (fun h=> J.time_lt h))
  apply ReceiptGrid.encode
  · intro p member
    obtain ⟨pa,pc,e,ed,ef,small⟩:=hit p member
    refine ⟨rowRank_inRange _ pa,pc,?_⟩
    change decide (∃e:H.NeighborMark,rowRank A e.donor=rowRank A p.1 ∧
      J.index e.date=p.2 ∧ (H.farTimes e.target).length≤ K) = true
    exact decide_eq_true ⟨e,congrArg (rowRank A) ed,ef,small⟩
  · intro p pm q qm eq
    rcases Nat.lt_trichotomy p.1 q.1 with lt|done|gt
    · have:=rowRank_strict A (hit _ pm).1 lt
      omega
    · exact done
    · have:=rowRank_strict A (hit _ qm).1 gt
      omega
end NeighborSites
namespace ResidentObservation
variable {H:DequeSplay.Trace} {X:Type*} [DecidableEq X]
end ResidentObservation
end
end DequeSplay.Trace
end
/- BEGIN source module Splay.AllAgeGood -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open SplayAllAge
open DequeHorizontal
variable {H:Trace}
def goodWindowsCoefficient:=6*(5*chunkCoefficient+DequeSoft.coefficient+1)
def goodCoefficient:=10*goodWindowsCoefficient
noncomputable def deathSlabs (H:Trace) (A:Finset Nat):=TimeSlabs.ofCuts A.toList H.n
private theorem dates_fit (A:Finset Nat) {t:Nat} (v:t≤ H.n) :
    (H.deathSlabs A).index t< A.card+1:=by
  simpa [deathSlabs] using Nat.lt_succ_of_le (TimeSlabs.within A.toList H.n v)
private theorem actual_windows (H:Trace) (A:Finset Nat) (k K:Nat) (hA:A.Nonempty) (hp:0< K) :
    H.GoodWindows (H.deathSlabs A) A k K K goodWindowsCoefficient:=by
  classical
  let J:=H.deathSlabs A
  have positive:=Finset.card_pos.mpr hA
  have productBound:(K+2)*max A.card (A.card+1)≤(3*K)*(2*A.card):=by
    rw [Nat.max_eq_right (Nat.le_succ _)]
    exact Nat.mul_le_mul (by omega) (by omega)
  let opCost:=5*chunkCoefficient
  let chCost:=DequeSoft.coefficient
  have one:A.card≤ K*A.card:=by simpa using Nat.mul_le_mul_right A.card hp
  constructor
  · intro E high low short
    have raw:=ReceiptSites.budget E J A (A.card+1) k K short low high (fun e _ =>
      dates_fit A (le_of_lt (e.tagOnCapture.1.trans (e.before.trans e.valid))))
    change (E.image (receiptSlot J)).card≤(k+1)*(opCost*((K+2)*max A.card (A.card+1))+A.card) at raw
    apply raw.trans
    have scaled:=Nat.mul_le_mul_left opCost productBound
    have tariff:opCost*((K+2)*max A.card (A.card+1))+A.card≤ goodWindowsCoefficient*K*A.card:=by
      change _ ≤ (6*(opCost+chCost+1))*K*A.card
      nlinarith only [scaled,one,Nat.zero_le (chCost*K*A.card),Nat.zero_le (K*A.card)]
    calc
      _ ≤ (k+1)*(goodWindowsCoefficient*K*A.card):=Nat.mul_le_mul_left _ tariff
      _ = _:=by ring
  · intro S hits
    have raw:=NeighborSites.budget (H:=H) S A J K (A.card+1) (by
      intro i m
      obtain ⟨e,eq,high,low⟩:=hits i m
      obtain rfl:=eq
      exact ⟨high,dates_fit A e.valid.le,e,rfl,rfl,low⟩)
    have scaled:=Nat.mul_le_mul_left chCost productBound
    change S.card≤ chCost*((K+2)*max A.card (A.card+1)) at raw
    change S.card≤(6*(opCost+chCost+1))*K*A.card
    nlinarith only [raw,scaled,Nat.zero_le (opCost*K*A.card),Nat.zero_le (K*A.card)]
namespace ResidentObservation
theorem actual_good_bound (G:Finset H.ResidentObservation) (A:Finset Nat) (k K:Nat)
    (pk:0< k) (pK:0< K)
    (goods:∀o∈G,o.Good (H.deathSlabs A) (fun e=> e.trueLag< k))
    (oldHigh:∀o∈G,o.right.donor∈A) (centerHigh:∀o∈G,o.left.target∈A)
    (low:∀o∈G,(H.farTimes o.right.target).length≤ K) :
    G.card ≤ goodCoefficient*(k+1)^3*K*A.card:=by
  classical
  rcases G.eq_empty_or_nonempty with rfl|occupied
  · simp
  obtain ⟨w,hw⟩:=occupied
  let J:=H.deathSlabs A
  have nonempty:A.Nonempty:=⟨w.right.donor,oldHigh w hw⟩
  have group:=actual_group G J A k K K goodWindowsCoefficient pk (fun e=> e.trueLag< k)
    (fun e h=>(macro_le_trueLag J e).trans_lt h) (actual_windows H A k K nonempty pK)
    goods oldHigh centerHigh low (by
      intro o ho
      have t:=o.right.tagOnCapture.1.trans o.right.before
      have last:=TimeSlabs.before_upper_cut A.toList H.n (Finset.mem_toList.mpr (oldHigh o ho)) t
      exact last.le.trans (le_of_eq o.sameDonor.symm))
  exact group.good_bound (by unfold goodWindowsCoefficient; omega) pK
end ResidentObservation
end DequeSplay.Trace
end
/- BEGIN source module Splay.ActualLagLinear -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
theorem actual_lag_linear (H:Trace) (R:Finset H.Receipt) :
    (∑ e∈R,e.trueLag) ≤ 1600000*(H.cost+H.n):=
  actual_lag_via_cut H R 800000 (fun u hu => H.cut_cost_le u (Nat.le_of_lt hu))
theorem all_lags_linear (H:Trace) :
    (∑ e:H.Receipt,e.trueLag) ≤ 1600000*(H.cost+H.n):=
  actual_lag_linear H Finset.univ
end DequeSplay.Trace
end
/- BEGIN source module Splay.AllAgeVariation -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open SplayAllAge
open Classical
noncomputable section
namespace ResidentObservation
variable {H:DequeSplay.Trace}
def height (H:DequeSplay.Trace):=gainHeight H.activity
def upperHeight (o:H.ResidentObservation):=min (height H o.left.donor) (height H o.left.target)
def lowerHeight (o:H.ResidentObservation):=height H o.right.target
def highNames (H:DequeSplay.Trace) (j g:ℕ):=(Finset.range H.n).filter (fun v=> j+g≤ height H v)
def cuts (H:DequeSplay.Trace) (j g:ℕ):=TimeSlabs.ofCuts (highNames H j g).toList H.n
def fitSite (E:Finset H.ResidentObservation) (j g:ℕ):=
  sitesAt E upperHeight lowerHeight j g
def accepted (E:Finset H.ResidentObservation) (b j g:ℕ):=
  (fitSite E j g).filter (fun o=> o.Good (cuts H j g) (fun e=> e.trueLag< lagCut b g))
def rejected (E:Finset H.ResidentObservation) (b j g:ℕ):=
  fitSite E j g \ accepted E b j g
private def code:(Σ _:ℕ×ℕ,H.ResidentObservation) ↪ DropSite H where
  toFun q:=⟨q.2,q.1.1,q.1.2⟩
  inj':=by
    rintro ⟨⟨j,g⟩,o⟩ ⟨⟨j',g'⟩,o'⟩ eq
    cases eq; rfl
private def unroll (N:Finset ℕ) (Z:ℕ→ℕ→ Finset H.ResidentObservation):=
  ((N×ˢN).sigma (fun i=> Z i.1 i.2)).map code
private theorem unroll_mem {N Z} {s:DropSite H} :
    s∈unroll N Z ↔ s.level∈N ∧ s.slack∈N ∧ s.obs∈Z s.level s.slack:=by
  cases s with
  | mk o j g =>
    constructor
    · intro present
      obtain ⟨⟨⟨i,h⟩,q⟩,found,eq⟩:=Finset.mem_map.mp present
      obtain ⟨index,entry⟩:=Finset.mem_sigma.mp found
      change DropSite.mk q i h=DropSite.mk o j g at eq
      cases eq
      exact ⟨(Finset.mem_product.mp index).1,(Finset.mem_product.mp index).2,entry⟩
    · rintro ⟨ij,ig,z⟩
      apply Finset.mem_map.mpr
      exact ⟨⟨(j,g),o⟩,Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨ij,ig⟩,z⟩,rfl⟩
private theorem unroll_card (N) (Z:ℕ→ℕ→ Finset H.ResidentObservation) :
    (unroll N Z).card=∑j∈N,∑g∈N,(Z j g).card:=by
  rw [unroll,Finset.card_map,Finset.card_sigma,Finset.sum_product]
theorem height_le (x:ℕ):height H x≤ H.n+1:=by
  have bound:=H.activity_le x
  have hh:=Nat.log2_le_self (1+H.activity x)
  change Nat.log2 (1+H.activity x)≤ H.n+1
  omega
theorem light (o:H.ResidentObservation) {j:ℕ} (low:o.lowerHeight< j) :
    (H.farTimes o.right.target).length≤2^j:=by
  have above:=Nat.lt_log2_self (n:=1+H.activity o.right.target)
  change Nat.log2 (1+H.activity o.right.target)< j at low
  have raised:=Nat.pow_le_pow_right (by decide:0<2) (show (1+H.activity o.right.target).log2+1≤ j by omega)
  change H.activity o.right.target≤_
  omega
theorem finite_budget (H:DequeSplay.Trace) :
    (Finset.range H.n).card + ∑x∈Finset.range H.n,H.activity x ≤ 2*H.n:=by
  classical
  have bill:=H.activity_budget
  have base:=List.sum_toFinset (l:=(List.range H.n)) List.nodup_range (f:=fun x:ℕ => 1+H.activity x)
  simp only [List.toFinset_range,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.mul_one] at base
  simpa [CohortBudget.bill,←base] using bill
theorem rejected_budget (E:Finset H.ResidentObservation) (b C:ℕ) (bp:1≤ b)
    (nonterminal:∀o∈E,(H.atTime o.row).roots.getLast?≠some o.right.target)
    (subrun:∀ (Z:Finset (DropSite H)) (e:H.Receipt),
      (DropSite.oldNames Z e).card ≤ C*(1+Nat.log2 (1+e.trueLag))) :
    b*(∑j∈Finset.range (H.n+2),∑g∈Finset.range (H.n+2),(rejected E b j g).card)
      ≤ (4*C+2)*∑e∈H.receiptPool,e.trueLag:=by
  let N:=Finset.range (H.n+2)
  let Z:=unroll N (rejected E b)
  have facts (s:DropSite H) (m:s∈Z):=(Finset.mem_sdiff.mp (unroll_mem.mp m).2.2)
  have ok (s:DropSite H) (m:s∈Z):=Finset.mem_filter.mp (facts s m).1
  have pay:=DropSite.bad_mass Z (cuts H) (height H) H.receiptPool Receipt.trueLag b C bp
    (H.mem_receiptPool) (fun s hs=> by
      obtain ⟨_,_,up,sl⟩:=ok s hs
      exact ⟨up,sl.symm⟩)
    (fun s hs=> by
      have inside:=(facts s hs).1
      have parentMem:=(ok s hs).1
      rcases s.obs.cases_at (cuts H s.level s.slack) (fun e=> e.trueLag< lagCut b s.slack) with good|bad|margin
      · exact ((facts s hs).2 (Finset.mem_filter.mpr ⟨inside,good⟩)).elim
      · exact bad
      · exact (nonterminal s.obs parentMem margin.2).elim)
    (fun e _=> subrun Z e)
  simpa [Z,N,unroll_card] using pay
theorem combined_budget (E:Finset H.ResidentObservation) (b C A:ℕ) (bp:1≤ b)
    (nonterminal:∀o∈E,(H.atTime o.row).roots.getLast?≠some o.right.target)
    (slots:∀j g,(accepted E b j g).card ≤
      A*(lagCut b g+1)^3*2^j*(highNames H j g).card)
    (subrun:∀ (Z:Finset (DropSite H)) (e:H.Receipt),
      (DropSite.oldNames Z e).card ≤ C*(1+Nat.log2 (1+e.trueLag))) :
    b*(∑o∈E,(o.upperHeight-o.lowerHeight)) ≤
      b*((A*(b^2+1)^3)*(6*polyConst 6))*(2*H.n)+(4*C+2)*(∑e∈H.receiptPool,e.trueLag):=by
  classical
  let N:=Finset.range (H.n+2)
  have cover:=coordinate_cover E upperHeight lowerHeight (H.n+1)
    (fun e _=> (Nat.min_le_left ..).trans (height_le (H:=H) _)) (accepted E b) (rejected E b)
    (fun j _ g _ => by
      intro o m
      by_cases hit:o∈accepted E b j g
      · exact Finset.mem_union_left _ hit
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨m,hit⟩))
  have good:=good_sum (Finset.range H.n) H.activity N N b A 3
    (fun j g=>(accepted E b j g).card) (fun j _ g _=> slots j g)
  have incoming:=finite_budget H
  have cost:=rejected_budget E b C bp nonterminal subrun
  have gg:=good.trans (Nat.mul_le_mul_left _ incoming)
  have scaled:=Nat.mul_le_mul_left b (cover.trans (Nat.add_le_add_right gg _))
  change b*(∑o∈E,(o.upperHeight-o.lowerHeight)) ≤ _ at scaled
  rw [Nat.mul_add] at scaled
  calc
    _ ≤ _:=scaled
    _ ≤ b*((A*(b^2+1)^3)*(6*polyConst (2*3))*(2*H.n))+(4*C+2)*(∑e∈H.receiptPool,e.trueLag):=
      Nat.add_le_add_left cost _
    _ = _:=by simp [Nat.mul_assoc]
theorem actual_slots (E:Finset H.ResidentObservation) (b j g:ℕ) (bp:1≤ b) :
    (accepted E b j g).card ≤ goodCoefficient*(lagCut b g+1)^3*2^j*(highNames H j g).card:=by
  have pos:0< lagCut b g:=by
    unfold lagCut
    exact Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  have flags (e:H.ResidentObservation) (m:e∈accepted E b j g) :
      e∈E ∧ e.lowerHeight< j ∧ j≤ e.upperHeight ∧ e.upperHeight-j=g:=
    Finset.mem_filter.mp (Finset.mem_filter.mp m).1
  apply actual_good_bound _ _ _ _ pos (Nat.two_pow_pos j) (fun o m=>(Finset.mem_filter.mp m).2)
  · intro o m
    obtain ⟨_,low,high,eq⟩:=flags o m
    have q:=Nat.min_le_left (height H o.left.donor) (height H o.left.target)
    change o.upperHeight≤ height H o.left.donor at q
    have reach:j+g≤ height H o.right.donor:=by rw [←o.sameDonor]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr o.right.valid,reach⟩
  · intro o m
    obtain ⟨_,low,high,eq⟩:=flags o m
    have q:=Nat.min_le_right (height H o.left.donor) (height H o.left.target)
    change o.upperHeight≤ height H o.left.target at q
    have tag:=(o.adjacent.interior (H.ordered _ o.leftLive.2.1)).1
    have alive:=(H.exact_death o.leftLive.2.1 (Forest.root_mem tag)).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr alive,by omega⟩
  · intro o m; exact o.light (flags o m).2.1
theorem physical_all_ages (E:Finset H.ResidentObservation) (b C:ℕ) (bp:1≤ b)
    (nonterminal:∀o∈E,(H.atTime o.row).roots.getLast?≠some o.right.target)
    (subrun:∀ (Z:Finset (DropSite H)) (e:H.Receipt),
      (DropSite.oldNames Z e).card ≤ C*(1+Nat.log2 (1+e.trueLag))) :
    b*(∑o∈E,(o.upperHeight-o.lowerHeight)) ≤
      b*((goodCoefficient*(b^2+1)^3)*(6*polyConst 6))*(2*H.n)
      +(4*C+2)*(∑e∈H.receiptPool,e.trueLag):=
  combined_budget E b C goodCoefficient bp nonterminal (fun j g=> actual_slots E b j g bp) subrun
theorem physical_traced_bound (E:Finset H.ResidentObservation) (b C:ℕ) (bp:1≤ b)
    (nonterminal:∀o∈E,(H.atTime o.row).roots.getLast?≠some o.right.target)
    (subrun:∀ (Z:Finset (DropSite H)) (e:H.Receipt),
      (DropSite.oldNames Z e).card ≤ C*(1+Nat.log2 (1+e.trueLag))) :
    b*(∑o∈E,(o.upperHeight-o.lowerHeight)) ≤
      b*((goodCoefficient*(b^2+1)^3)*(6*polyConst 6))*(2*H.n)
      +(4*C+2)*(1600000*(H.cost+H.n)):=by
  have pool:H.receiptPool=Finset.univ:=by ext e; simp
  have lag:=H.all_lags_linear
  have first:=physical_all_ages E b C bp nonterminal subrun
  rw [pool] at first
  exact first.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ lag) _)
end ResidentObservation
end
end DequeSplay.Trace
end
/- BEGIN source module Splay.AllAgeCharged -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace.ResidentObservation
open SplayAllAge
noncomputable section
open Classical
def nonterminalPool (H:DequeSplay.Trace):=
  H.observationPool.filter (fun o=>(H.atTime o.row).roots.getLast?≠some o.right.target)
def signedPool (H:DequeSplay.Trace):ℕ:=
  ∑ o∈nonterminalPool H,(o.upperHeight-o.lowerHeight)
def windowCoefficient:ℕ:=2*goodCoefficient*(6*polyConst 6)
def momentCoefficient (C:ℕ):ℕ:=(4*C+2)*1600000
theorem signedPool_eq_capped (H:DequeSplay.Trace) :
    signedPool H = ∑ o∈nonterminalPool H,
      (min (height H o.left.donor) (height H o.left.target) -
        min (height H o.left.donor) (height H o.right.target)):=by
  apply Finset.sum_congr rfl
  intro o m
  change min _ _ - height H o.right.target = min _ _ - min _ _
  omega
theorem charged_pool_bound (H:DequeSplay.Trace) (b C:ℕ) (bp:1≤ b)
    (subrun:∀ (Z:Finset (DropSite H)) (e:H.Receipt),
      (DropSite.oldNames Z e).card ≤ C*(1+Nat.log2 (1+e.trueLag))) :
    b*signedPool H ≤ b*windowCoefficient*(b^2+1)^3*H.n
      + momentCoefficient C*(H.cost+H.n):=by
  have physical:=physical_traced_bound (nonterminalPool H) b C bp
    (fun o m=>(Finset.mem_filter.mp m).2) subrun
  unfold signedPool windowCoefficient momentCoefficient
  convert physical using 1
  ring
end
end DequeSplay.Trace.ResidentObservation
end
/- BEGIN source module Splay.AllAgeAccount -/
section
variable {α β γ:Type _}
namespace SplayAllAge
open DequeSplay.CohortBudget
theorem active_small {I:Type} (A:I → Account) (counted:I → ℕ) (C D B:ℕ)
    (excluded:∀ i,(A i).activeDescents ≤ counted i+B*(A i).endpoints)
    (physical:∀ b,1≤ b → ∀ i,
      b*counted i ≤ b*C*(b^2+1)^3*(A i).input + D*((A i).work+(A i).input)) :
    Small (fun i=>(A i).activeDescents) (fun i=>(A i).work) (fun i=>(A i).input):=by
  intro k
  let b:=(2*k+1)*(D+1)
  let fee:=b*C*(b^2+1)^3+D
  let eFee:=(2*k*B)*(128*(2*k*B)+256)+1
  refine ⟨fee+eFee,?_⟩
  intro i
  have bp:1≤ b:=Nat.mul_pos (by omega) (by omega)
  have ordinary:=physical b bp i
  have short:(2*k)*counted i ≤ (A i).work + fee*(A i).input:=by
    have large:(D+1)*(2*k) ≤ b:=by dsimp [b]; nlinarith
    have ffull:b*C*(b^2+1)^3*(A i).input+D*(A i).input ≤ (D+1)*(fee*(A i).input):=by
      have pos:=Nat.le_mul_of_pos_left (fee*(A i).input) (show 0< D+1 by omega)
      dsimp [fee] at pos ⊢
      nlinarith only [pos]
    have wfull:D*(A i).work ≤ (D+1)*(A i).work:=Nat.mul_le_mul_right _ (by omega)
    have prepaid:=Nat.mul_le_mul_right (counted i) large
    have paid:(D+1)*((2*k)*counted i) ≤ (D+1)*((A i).work+fee*(A i).input):=by
      nlinarith only [ordinary,ffull,wfull,prepaid]
    exact Nat.le_of_mul_le_mul_left paid (by omega)
  have endpoint:=(A i).endpoint_bound (2*k*B)
  have all:=Nat.mul_le_mul_left (2*k) (excluded i)
  change 2*k*B*(A i).endpoints ≤ (A i).work+eFee*(A i).input at endpoint
  have doubled:2*(k*(A i).activeDescents) ≤ 2*(A i).work+(fee+eFee)*(A i).input:=by
    nlinarith only [short,endpoint,all]
  nlinarith only [doubled,Nat.zero_le ((fee+eFee)*(A i).input)]
end SplayAllAge
end
/- BEGIN source module Splay.CohortSignedDecay -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open CohortBudget SplayAllAge
open ResidentObservation
theorem cohort_signed_endpoint (H:Trace) :
    H.cohortAccount.activeDescents ≤ signedPool H + H.cohortAccount.endpoints:=by
  classical
  have paid:=Cohort.genuine_descents H H.cohortAccount.height
  have pool:Cohort.ActiveRow.eligible H = nonterminalPool H:=by
    ext o
    constructor
    · intro m; exact Finset.mem_filter.mpr ⟨H.mem_observationPool _,(Finset.mem_filter.mp m).2⟩
    · intro m; exact Finset.mem_filter.mpr ⟨H.mem_observationPool _,(Finset.mem_filter.mp m).2⟩
  rw [pool] at paid
  rw [signedPool_eq_capped]
  change bill ((List.range H.n).map (Cohort.release H)) (Release.descents H.cohortAccount.height)
    ≤ (∑o∈nonterminalPool H,Cohort.ActiveRow.price H.cohortAccount.height o)+
      bill ((List.range H.n).map (Cohort.release H)) (Release.roundFee H.cohortAccount.height)
  exact paid
theorem cohort_active_of_subrun (C:Nat)
    (subrun:∀ (H:Trace) (Z:Finset (DropSite H)) (e:H.Receipt),
        (DropSite.oldNames Z e).card ≤ C*(1+Nat.log2 (1+e.trueLag))) :
    Small (fun H:Trace=> H.cohortAccount.activeDescents)
      (fun H=> H.cohortAccount.work) (fun H=> H.cohortAccount.input):=by
  apply active_small cohortAccount signedPool windowCoefficient (momentCoefficient C) 1
  · intro H
    simpa using H.cohort_signed_endpoint
  · intro b bp H
    have fee:=charged_pool_bound H b C bp (subrun H)
    rw [account_input,account_work]
    exact fee.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (show H.n≤2*H.n by omega))
      (Nat.mul_le_mul_left _ (by omega)))
end DequeSplay.Trace
end
/- BEGIN source module Splay.CohortResidency -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest
theorem Motion.clean_kept {H:Trace} {t:Nat} {xs ys:List Nat} {z:Nat}
    (valid:t< H.n) (m:Motion t (H.op t) (H.atTime t) xs ys)
    (old:z∈xs) (alive:t< z) (nf:¬(H.op t).Far z)
    (nc:∀p,¬H.Capture t p z):z∈ys:=by
  cases m with
  | quiet _ => exact old
  | steal rem y cut =>
    rcases List.mem_append.mp old with h|h
    · exact h
    · obtain rfl:=List.mem_singleton.mp h
      exact (nf (.inl cut)).elim
  | round pre xs post pop path =>
    have real:=H.step t valid
    rw [pop] at real
    obtain ⟨_,kids,rest,start,_⟩:=real.next_pop
    have root:z∈(H.atTime t).roots:=by rw [path]; simp [old]
    rw [start] at root
    have restMem:z∈rest.roots:=(List.mem_cons.mp root).resolve_left (by omega)
    have full:z∈keep false (H.atTime t).roots:=by
      rw [start]
      change z∈keep true rest.roots
      rcases alive_or_first_or_loss true rest.roots restMem with k|boundary|⟨q,edge⟩
      · exact k
      · simp [trimHead] at boundary
      · exact (nc q (by simpa [Trace.Capture,Trace.pairs,pop,start,match_real] using edge)).elim
    rw [path,keep_append,keep_append] at full
    have sorted:=roots_sorted (H.ordered t (by omega)); rw [path] at sorted
    obtain ⟨front,_,toPost⟩:=List.pairwise_append.mp sorted
    have toBlock:=(List.pairwise_append.mp front).2.2
    rcases List.mem_append.mp full with h|r
    · rcases List.mem_append.mp h with l|l
      · exact (Nat.lt_irrefl z (toBlock z ((keep_sublist _ _).subset l) z old)).elim
      · exact l
    · exact (Nat.lt_irrefl z (toPost z (List.mem_append_right _ old) z ((keep_sublist _ _).subset r))).elim
theorem Follow.kept_of_clean {H s seed} (F:Follow H s seed) {u v z:Nat}
    (beginning:s≤ u) (uv:u≤ v) (endT:v≤ H.n) (future:v≤ z)
    (initial:z∈F.members u)
    (clean:∀t,u≤ t→ t< v→¬(H.op t).Far z ∧ ∀p,¬H.Capture t p z) :
    z∈F.members v:=
  interval_induction (P:=fun t=> z∈F.members t) uv initial (by
    intro t ut tv held
    obtain ⟨nf,nc⟩:=clean t ut tv
    exact (F.next t (by omega) (by omega)).clean_kept (by omega) held (by omega) nf nc)
theorem Follow.of_resident {H:Trace} (r:H.Receipt) {seed:List Nat}
    (F:Follow H (r.donor+1) seed) (initial:r.target∈seed) {row:Nat}
    (atRow:r.residentAt row) (alive:row≤ r.target):r.target∈F.members row:=by
  apply F.kept_of_clean (u:=r.donor+1) (by omega) (by have:=atRow.1; omega) atRow.2.1 alive
  · simpa [F.initial] using initial
  · intro t lo hi; exact atRow.2.2 t (by omega) hi
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortLagBlock -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest
noncomputable section
open Classical
theorem splitIncreasing {α:Type} (key:α→ Nat) (xs:List α)
    (sorted:xs.Pairwise (fun a b=> key a< key b)) (k:Nat) :
    xs = xs.filter (fun a=> decide (key a≤ k)) ++ xs.filter (fun a=> decide (k< key a)):=by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨low,rest⟩:=List.pairwise_cons.mp sorted
    by_cases accepted:key a≤ k
    · simpa [accepted,Nat.not_lt_of_ge accepted] using congrArg (List.cons a) (ih rest)
    · have larger (x) (m:x∈xs):k< key x:=by have:=low x m; omega
      have nil:xs.filter (fun x=> decide (key x≤ k))=[]:=by
        apply List.filter_eq_nil_iff.mpr
        intro x m; simp [Nat.not_le_of_gt (larger x m)]
      have all:xs.filter (fun x=> decide (k< key x))=xs:=
        List.filter_eq_self.mpr (fun x m=> by simp [larger x m])
      simp [accepted,Nat.lt_of_not_ge accepted,nil,all]
def lagEntries {H:Trace} (e:H.Receipt):=
  ((acquisitions H e.donor e.donor).filter (fun a=> decide (e.date< a.1))).filter
    (fun a=> decide (a.1≤ e.acquire))
def lagNames {H:Trace} (e:H.Receipt):=(lagEntries e).map Prod.snd
theorem lagEntries_mem {H:Trace} (e:H.Receipt) {v y} :
    (v,y)∈lagEntries e ↔ (v,y)∈acquisitions H e.donor e.donor ∧ e.date< v ∧ v≤ e.acquire:=by
  simp [lagEntries,and_comm,and_assoc]
theorem lagContains {H:Trace} (e r:H.Receipt) (donor:r.donor=e.donor)
    (old:e.date< r.acquire) (before:r.acquire≤ e.acquire):r.target∈lagNames e:=by
  apply List.mem_map.mpr
  exact ⟨(r.acquire,r.target),(lagEntries_mem e).mpr ⟨donor ▸ receipt_mem r,old,before⟩,rfl⟩
theorem physical_subrun {a:Forest} {xs pre mid post:List Nat} (loc:Place a xs)
    (eq:xs=pre++mid++post):Place a mid:=by
  cases loc with
  | active front back path => exact .active (front++pre) (post++back) (by rw [path,eq]; simp [List.append_assoc])
  | parked p K front back has path =>
    exact .parked p K (front++pre) (post++back) has (by rw [path,eq]; simp [List.append_assoc])
theorem lag_place {H:Trace} (e:H.Receipt) :
    Place (H.atTime (e.donor+1)) (lagNames e):=by
  have atD:=(H.capture_path e.pair).interior (H.ordered _ (Nat.le_of_lt (Nat.lt_trans e.before e.valid)))
  have death:=H.exact_death (Nat.le_of_lt (Nat.lt_trans e.before e.valid)) (root_mem atD.1)
  let A:=acquisitions H e.donor e.donor
  let act:=fun z:Nat×Nat=> decide (e.date< z.1)
  let rest:=A.filter act
  have ord:=chrono H e.donor e.donor (Nat.le_of_lt e.valid)
  have first:=splitIncreasing Prod.fst A ord e.date
  have second:=splitIncreasing Prod.fst rest (ord.filter act) e.acquire
  have both:A = A.filter (fun z=> decide (z.1≤ e.date)) ++ lagEntries e ++
        rest.filter (fun z=> decide (e.acquire< z.1)):=by
    rw [List.append_assoc]
    exact first.trans (congrArg (A.filter (fun z=> decide (z.1≤ e.date)) ++ ·) second)
  apply physical_subrun (released e.valid death.2) (pre:=(A.filter (fun z=> decide (z.1≤ e.date))).map Prod.snd)
    (post:=(rest.filter (fun z=> decide (e.acquire< z.1))).map Prod.snd)
  exact (congrArg (List.map Prod.snd) both).trans (by simp [lagNames])
theorem lag_size {H:Trace} (e:H.Receipt):(lagNames e).length≤1+e.trueLag:=by
  let D:=lagEntries e
  have sorted:=((chrono H e.donor e.donor (Nat.le_of_lt e.valid)).filter
    (fun z=> decide (e.date< z.1))).filter (fun z=> decide (z.1≤ e.acquire))
  have unique:(D.map Prod.fst).Nodup:=List.pairwise_map.mpr (sorted.imp (fun lt=> Nat.ne_of_lt lt))
  have contained:(D.map Prod.fst).toFinset ⊆ insert e.acquire e.lagRows:=by
    intro t mt
    obtain ⟨⟨v,y⟩,seen,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp mt)
    obtain ⟨orig,early,late⟩:=(lagEntries_mem e).mp seen
    obtain ⟨bound,pair,_⟩:=(acquisition_mem H).mp orig
    by_cases last:v=e.acquire
    · simp [last]
    · exact Finset.mem_insert_of_mem (e.lagRows_iff.mpr
        ⟨Nat.lt_trans bound e.valid,early,by omega,y,pair⟩)
  have le:=(Finset.card_le_card contained).trans (Finset.card_insert_le ..)
  rw [List.toFinset_card_of_nodup unique,List.length_map] at le
  simpa [D,lagNames,Trace.Receipt.trueLag,Nat.add_comm] using le
end
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortOldNames -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest
noncomputable section
open Classical
theorem predecessor_unique {a:Forest} (ord:a.Ordered) {x y z:Nat}
    (one:a.Consecutive x z) (two:a.Consecutive y z):x=y:=by
  have ex {u v:Nat} (first:a.Consecutive u z) (second:a.Consecutive v z) (uv:u< v):False:=by
    obtain ⟨_,_,_,K,own,_,interval⟩:=first.interior ord
    obtain ⟨vr,_,vz,_⟩:=second.interior ord
    exact root_not_below ord own (interval v (root_mem vr) uv vz) vr
  exact Nat.le_antisymm (Nat.le_of_not_gt (ex two one)) (Nat.le_of_not_gt (ex one two))
theorem two_mem_length {xs:List Nat} {u v:Nat} (a:u∈xs) (b:v∈xs) (different:u< v) :
    2≤ xs.length:=by
  cases xs with
  | nil => simp at a
  | cons x xs =>
    cases xs with
    | nil => simp at a b; omega
    | cons y ys => simp
abbrev lagTrack {H:Trace} (e:H.Receipt):=follow H (e.donor+1) (lagNames e) (lag_place e)
theorem older_row {H:Trace} (o:H.ResidentObservation)
    (old:o.right.date< o.left.acquire):o.row∈(lagTrack o.right).dates:=by
  let F:=lagTrack o.right
  have r:=o.adjacent.interior (H.ordered _ o.leftLive.2.1)
  have z:o.right.target∈F.members o.row:=F.of_resident o.right
    (lagContains _ _ rfl o.right.tagOnCapture.1 (by omega)) o.rightLive
    (H.live_before_death o.rightLive.2.1 (root_mem r.2.1))
  have initial:=lagContains o.right o.left o.sameDonor old (Nat.le_of_lt o.captures_ordered)
  have c:o.left.target∈F.members o.row:=by
    apply F.kept_of_clean (u:=o.right.donor+1) (by omega) (by have:=o.rightLive.1; omega)
      o.rightLive.2.1 (H.live_before_death o.leftLive.2.1 (root_mem r.1))
    · simpa [F.initial] using initial
    · intro u lo hi; exact o.leftLive.2.2 u (by have:=o.sameDonor; omega) hi
  exact F.mem_dates.mpr ⟨o.row_lt_bound,by have:=o.rightLive.1; omega,
    two_mem_length c z o.ordered,o.pop,o.left.target,c,r.1⟩
end
end DequeSplay.Cohort
namespace DequeSplay.Trace.DropSite
open Cohort
noncomputable section
open Classical
theorem old_names_log {H:DequeSplay.Trace} (Z:Finset (DropSite H)) (e:H.Receipt) :
    (oldNames Z e).card ≤ 2*(1+Nat.log2 (1+e.trueLag)):=by
  let U:=Z.filter (fun s=> s.obs.right=e ∧ e.date< s.obs.left.acquire)
  let D:=U.image (fun s=> s.obs.row)
  have chooseSite (x:Nat) (h:x∈oldNames Z e):∃v∈U,v.obs.left.target=x:=
    Finset.mem_image.mp h
  choose site inU siteName using chooseSite
  let when (x:Nat):=if h:x∈oldNames Z e then (site x h).obs.row else 0
  have counted:(oldNames Z e).card≤ D.card:=by
    apply Finset.card_le_card_of_injOn (f:=when)
    · intro x hx
      change x∈oldNames Z e at hx
      simpa [when,hx,D] using Finset.mem_image_of_mem (fun s=> s.obs.row) (inU x hx)
    · intro x hx y hy same
      change x∈oldNames Z e at hx
      change y∈oldNames Z e at hy
      simp [when,hx,hy] at same
      let a:=(site x hx).obs
      let b:=(site y hy).obs
      have ra:a.right=e:=(Finset.mem_filter.mp (inU x hx)).2.1
      have rb:b.right=e:=(Finset.mem_filter.mp (inU y hy)).2.1
      have ba:(H.atTime a.row).Consecutive b.left.target a.right.target:=by
        rw [show a.row=b.row from same,ra,←rb]; exact b.adjacent
      exact (siteName x hx).symm.trans ((predecessor_unique (H.ordered _ a.leftLive.2.1) a.adjacent ba).trans (siteName y hy))
  have qual (t:Nat) (tD:t∈D):t∈(lagTrack e).dates:=by
    obtain ⟨v,vm,rfl⟩:=Finset.mem_image.mp tD
    obtain ⟨_,right,low⟩:=Finset.mem_filter.mp vm
    subst e; exact older_row _ low
  have bound:=(lagTrack e).count_dates D qual
  have size:=lag_size e
  have doubled:1+(lagNames e).length ≤ 2*(1+e.trueLag):=by omega
  have lb:(1+(lagNames e).length).log2 ≤ (2*(1+e.trueLag)).log2:=
    (Nat.le_log2 (by omega)).mpr (((Nat.le_log2 (by omega:1+(lagNames e).length≠0)).mp (Nat.le_refl _)).trans doubled)
  rw [Nat.log2_two_mul (by omega)] at lb
  omega
end
end DequeSplay.Trace.DropSite
end
/- BEGIN source module Splay.CohortNativeLinear -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
open CohortBudget
theorem cohort_active_small :
    Small (fun H:Trace=> H.cohortAccount.activeDescents)
      (fun H=> H.cohortAccount.work) (fun H=> H.cohortAccount.input):=
  cohort_active_of_subrun 2 (fun _ Z e=> DropSite.old_names_log Z e)
def ExitCovered (H:Trace) (B:Nat):Prop:=
  ∃ exits:List OwnerStep,
    (steps H.ownerColumns).Subperm
      ((((List.range H.n).map (Cohort.release H)).flatMap Release.ordinary) ++ exits) ∧
    (exits.map OwnerStep.old).Subperm (exitCopies B ((List.range H.n).map (Cohort.release H)))
def YoungCovered (H:Trace) (B:Nat):Prop:=
  ∀ a:Nat,∃ young rest:List OwnerStep,
    (steps H.ownerColumns).Subperm (young++rest) ∧
    (young.map OwnerStep.current).Subperm H.rawPairs ∧
    (young.map OwnerStep.sister).Subperm ((List.replicate a H.rawPairs).flatten) ∧
    rest.length ≤ B*(a+2)*(2*H.n)+H.cost/2^a
theorem native_of_exit_covers (B₁ B₂:Nat) (exit:∀H,ExitCovered H B₁)
    (young:∀H,YoungCovered H B₂):∃C:Nat,∀H:Trace,H.cost≤ C*H.n:=by
  let B:=max B₁ B₂
  apply actual_linear_of_covers B _ cohort_active_small
  intro H
  constructor
  · obtain ⟨xs,cv,fee⟩:=exit H
    refine ⟨xs,cv,fee.trans ?_⟩
    apply List.Sublist.subperm
    apply List.Sublist.flatMap_right
    intro r _
    apply (List.replicate_sublist_replicate _).mpr
    exact Nat.mul_le_mul_right _ (Nat.le_max_left ..)
  · intro a
    obtain ⟨ys,rs,cv,paid,prev,bound⟩:=young H a
    refine ⟨ys,rs,cv,paid,prev,?_⟩
    rw [account_input,account_work]
    exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_max_right ..))) _)
end DequeSplay.Trace
end
/- BEGIN source module Splay.CohortExitLocal -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest CohortBudget
theorem consecutive_adj (xs:List Nat):consecutive xs=adj xs:=by
  induction xs using adj.induct <;> simp_all [consecutive,adj]
theorem physical_matching {H:Trace} {t} (v:t< H.n) (pop:H.op t=.pop t) :
    matchRow false (H.atTime t).roots=H.pairs t:=by
  have st:=H.step t v
  rw [pop] at st
  obtain ⟨_,K,rs,a,_⟩:=st.next_pop
  simp [Trace.pairs,pop,a,roots,matchRow,match_real]
def Least (xs:List Nat) (y:Nat):=y∈xs ∧ ∀z∈xs,y≤ z
def Greatest (xs:List Nat) (y:Nat):=y∈xs ∧ ∀z∈xs,z≤ y
theorem least_unique {xs:List Nat} {x y:Nat} (l:Least xs x) (r:Least xs y):x=y:=
  Nat.le_antisymm (l.2 _ r.1) (r.2 _ l.1)
theorem greatest_unique {xs:List Nat} {x y:Nat} (l:Greatest xs x) (r:Greatest xs y):x=y:=
  Nat.le_antisymm (r.2 _ l.1) (l.2 _ r.1)
theorem trimHead_least {xs:List Nat} {b:Bool} {y:Nat} (m:y∈trimHead b xs)
    (sorted:xs.Pairwise (·<·)):Least xs y:=by
  cases xs with
  | nil => cases b <;> simp [trimHead] at m
  | cons x xs =>
    cases b <;> simp [trimHead] at m
    subst y
    exact ⟨List.mem_cons_self,fun z h=> by rcases List.mem_cons.mp h with rfl|h <;>
      first | exact Nat.le_refl _ | exact Nat.le_of_lt ((List.pairwise_cons.mp sorted).1 _ h)⟩
def Internal (H:Trace) (t:Nat) (xs:List Nat) (y:Nat):Prop:=
  ∃x,(x,y)∈adj xs ∧ ∃e:H.Receipt,e.donor=x ∧ e.target=y ∧ e.acquire=t
namespace Follow
variable {H:Trace} {s:Nat} {seed:List Nat}
theorem loss_cases (F:Follow H s seed) {t y} (start:s≤ t) (v:t< H.n)
    (old:y∈F.members t) (lost:y∉F.members (t+1)) :
    H.op t=.shift y ∨
      Active H t (F.members t) ∧
      (Least (F.members t) y ∨ Greatest (F.members t) y ∨ Internal H t (F.members t) y):=by
  classical
  have mv:=F.next t start v
  generalize xx:F.members t=xs at mv old ⊢
  generalize yy:F.members (t+1)=ys at mv lost
  have sorted:=(F.placed t start (by omega)).sorted (H.ordered t (by omega))
  rw [xx] at sorted
  cases mv with
  | quiet a no sleep => exact False.elim (lost old)
  | steal ys z eq =>
    have member:y∈ys ∨ y=z:=by simpa using old
    exact .inl (member.resolve_left lost ▸ eq)
  | round pre xs post pop path =>
    have active:Active H t xs:=⟨pop,y,old,by rw [path]; simp [old]⟩
    refine .inr ⟨active,?_⟩
    rcases alive_or_first_or_loss (advance false pre) xs old with kept|head|⟨x,m⟩
    · exact False.elim (lost kept)
    · exact .inl (trimHead_least head sorted)
    · by_cases terminal:∀z∈xs,z≤ y
      · exact .inr (.inl ⟨old,terminal⟩)
      push Not at terminal
      obtain ⟨z,zmem,big⟩:=terminal
      have adjM:(x,y)∈adj xs:=by
        rw [←consecutive_adj]
        exact (match_adj _ _).subset m
      have pair:H.Capture t x y:=by
        change (x,y)∈H.pairs t
        rw [←physical_matching v pop,path]
        exact (match_infix false pre xs post).subset m
      have zr:z∈(H.atTime t).roots:=by rw [path]; simp [zmem]
      exact .inr (.inr ⟨x,adjM,H.guarded_receipt v pair big zr⟩)
theorem seed_exits (F:Follow H s seed) (sH:s≤ H.n) {y} (init:y∈seed) :
    ∃t,s≤ t ∧ t< H.n ∧ y∈F.members t ∧ y∉F.members (t+1):=by
  classical
  have yes:y∈F.members s:=by rw [F.initial]; exact init
  have gone:y∉F.members H.n:=by
    intro m
    have endLive:=(F.placed H.n sH le_rfl).alive m
    simp [H.finish,labels] at endLive
  by_contra! none
  have every:∀j,s≤ j → j≤ H.n → y∈F.members j:=by
    intro j sj jH
    exact interval_induction (P:=fun t=> y∈F.members t) sj yes
      (fun t lo hi h=> none t lo (by omega) h)
  exact gone (every _ sH le_rfl)
end Follow
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortExitTickets -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open CohortBudget
namespace Follow
variable {H:Trace} {s:Nat} {seed:List Nat}
def Multi (F:Follow H s seed) (t:Nat):=s≤ t ∧ t< H.n ∧
    2≤(F.members t).length ∧ Active H t (F.members t)
def BadExit (F:Follow H s seed) (t y:Nat):Prop:=
  s≤ t ∧ t< H.n ∧ y∈F.members t ∧ y∉F.members (t+1) ∧ ¬Internal H t (F.members t) y
def beforeRank (D:Finset Nat) (t:Nat):=(D.filter (·< t)).card
private theorem beforeRank_lt {D:Finset Nat} {i j u:Nat}
    (inside:u∈D) (lo:i≤ u) (hi:u< j):beforeRank D i < beforeRank D j:=by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_of_subset (by
    intro x h; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,by have:=(Finset.mem_filter.mp h).2; omega⟩) |>.mpr
  exact ⟨u,Finset.mem_filter.mpr ⟨inside,hi⟩,fun h=> by have:=(Finset.mem_filter.mp h).2; omega⟩
private theorem singleton_same {xs:List Nat} (l:xs.length<2) {x y:Nat}
    (a:x∈xs) (b:y∈xs):x=y:=by
  cases xs with
  | nil => simp at a
  | cons z zs =>
    have len:zs.length=0:=by simpa using l
    have e:=List.length_eq_zero_iff.mp len; subst zs
    simp at a b; exact a.trans b.symm
noncomputable def ticket (F:Follow H s seed) (D:Finset Nat) (t y:Nat):Nat:=by
  classical
  exact if (F.members t).length<2 then 3*D.card+1 else
    3*beforeRank D t + (if H.op t=.shift y then 0 else if Least (F.members t) y then 1 else 2)
theorem ticket_injective (F:Follow H s seed) (D:Finset Nat) (horizon:Nat)
    (complete:∀u,u< horizon → (u∈D ↔ Multi F u))
    {i j x y} (early:i< horizon) (late:j< horizon)
    (a:F.BadExit i x) (b:F.BadExit j y) (same:F.ticket D i x=F.ticket D j y):x=y:=by
  classical
  obtain ⟨si,iv,xi,xg,xb⟩:=a
  obtain ⟨sj,jv,yj,yg,yb⟩:=b
  have rk {t}:beforeRank D t≤ D.card:=Finset.card_le_card (Finset.filter_subset ..)
  have rankSm {t} (inD:t∈D):beforeRank D t< D.card:=by
    apply Finset.card_lt_card
    exact (Finset.ssubset_iff_of_subset (Finset.filter_subset ..)).mpr
      ⟨t,inD,by simp⟩
  have smallVsBig {u v l m} (small:(F.members u).length<2) (big:¬(F.members v).length<2)
      (bound:v< horizon) (w:F.BadExit v m):F.ticket D u l ≠ F.ticket D v m:=by
    obtain ⟨sv,vv,vm,loss,norm⟩:=w
    simp only [ticket,small,big,ite_true,ite_false]
    split_ifs with hit left
    · have:=rk (t:=v); omega
    all_goals
      have hg:=(F.loss_cases sv vv vm loss).resolve_left hit
      have inD:v∈D:=(complete v bound).2 ⟨sv,vv,by omega,hg.1⟩
      have:=rankSm inD
      omega
  by_cases ss:(F.members i).length<2
  · by_cases st:(F.members j).length<2
    · rcases le_total i j with ij|ji
      · exact singleton_same ss xi ((F.shrinks si ij (by omega)).subset yj)
      · exact singleton_same st ((F.shrinks sj ji (by omega)).subset xi) yj
    · exact False.elim <| smallVsBig ss st late ⟨sj,jv,yj,yg,yb⟩ same
  by_cases st:(F.members j).length<2
  · exact False.elim <| smallVsBig st ss early ⟨si,iv,xi,xg,xb⟩ same.symm
  simp only [ticket,ss,st,ite_false] at same
  have acts (t z:Nat) (st:s≤ t) (tv:t< H.n) (m:z∈F.members t)
      (gone:z∉F.members (t+1)) (bad:¬Internal H t (F.members t) z)
      (notCut:H.op t≠.shift z) :
      Active H t (F.members t) ∧ (Least (F.members t) z ∨ Greatest (F.members t) z):=by
    obtain ⟨act,head|last|good⟩:=(F.loss_cases st tv m gone).resolve_left notCut
    · exact ⟨act,.inl head⟩
    · exact ⟨act,.inr last⟩
    · exact False.elim (bad good)
  have hitDate {u v} (hu:u∈D) (hv:v∈D) (matchRank:beforeRank D u=beforeRank D v):u=v:=by
    rcases lt_trichotomy u v with uv|eq|vu
    · have:=beforeRank_lt hu le_rfl uv; omega
    · exact eq
    · have:=beforeRank_lt hv le_rfl vu; omega
  have theftOrder {u v a b} (lo:s≤ u) (uv:u< v) (vH:v< H.n) (vE:v< horizon)
      (uOp:H.op u=.shift a) (vOp:H.op v=.shift b) (ua:a∈F.members u)
      (vb:b∈F.members v) (vSize:2≤(F.members v).length):beforeRank D u< beforeRank D v:=by
    obtain ⟨q,uq,qv,act⟩:=two_promotions_need_round F lo uv vH uOp vOp ua vb
    have shr:=(F.shrinks (by omega:s≤ q) (by omega:q≤ v) (by omega)).length_le
    have mark:=(complete q (by omega)).2 ⟨by omega,by omega,by omega,act⟩
    exact beforeRank_lt mark (by omega) qv
  by_cases cutI:H.op i=.shift x
  · by_cases cutJ:H.op j=.shift y
    · simp only [cutI,cutJ,ite_true,Nat.add_zero] at same
      rcases lt_trichotomy i j with ij|eq|ji
      · have:=theftOrder si ij jv late cutI cutJ xi yj (by omega); omega
      · subst j; exact Op.shift.inj (cutI.symm.trans cutJ)
      · have:=theftOrder sj ji iv early cutJ cutI yj xi (by omega); omega
    · simp only [cutI,cutJ,ite_true,ite_false,Nat.add_zero] at same; split at same <;> omega
  by_cases cutJ:H.op j=.shift y
  · simp only [cutI,cutJ,ite_true,ite_false,Nat.add_zero] at same; split at same <;> omega
  obtain ⟨actI,ei⟩:=acts i x si iv xi xg xb cutI
  obtain ⟨actJ,ej⟩:=acts j y sj jv yj yg yb cutJ
  have di:=(complete i early).2 ⟨si,iv,by omega,actI⟩
  have dj:=(complete j late).2 ⟨sj,jv,by omega,actJ⟩
  simp only [cutI,cutJ,ite_false] at same
  by_cases hi:Least (F.members i) x <;> by_cases hj:Least (F.members j) y <;>
    simp only [hi,hj,ite_true,ite_false] at same
  · have:=hitDate di dj (by omega); subst j; exact least_unique hi hj
  · omega
  · omega
  · have:=hitDate di dj (by omega); subst j
    exact greatest_unique (ei.resolve_left hi) (ej.resolve_left hj)
theorem ticket_lt (F:Follow H s seed) (D:Finset Nat) (t y:Nat) :
    F.ticket D t y < 3*(1+D.card):=by
  classical
  have b:beforeRank D t≤ D.card:=Finset.card_le_card (Finset.filter_subset ..)
  simp only [ticket]; split_ifs <;> omega
end Follow
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortExitOwner -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open Forest CohortBudget
theorem receipt_death {H:Trace} (e:H.Receipt):H.op e.donor=.pop e.donor:=by
  have row:=e.pair
  have eb:=e.before
  have ev:=e.valid
  have live:=((H.capture_path row).interior (H.ordered _ (by omega))).1
  exact (H.exact_death (by omega) (root_mem live)).2
theorem receipt_seed {H:Trace} (e:H.Receipt):e.target∈names H e.donor e.donor:=
  List.mem_map.mpr ⟨(e.acquire,e.target),receipt_mem e,rfl⟩
theorem owner_exit {H:Trace} {q:OwnerStep} (owned:H.OwnerTransition q)
    {seed:List Nat} (F:Follow H (q.old+1) seed) (old:q.target∈seed) :
    ∃t,q.old+1≤ t ∧ t< H.n ∧ q.target∈F.members t ∧ q.target∉F.members (t+1) ∧
      (F.BadExit t q.target ∨ (t∈F.dates ∧ (q.next,q.target)∈(F.activeRound t).ordinary)):=by
  classical
  obtain ⟨a,ao,ay⟩:=owned.old
  obtain ⟨b,bo,byT⟩:=owned.next
  have pv:=a.valid
  have succ:=owned.increasing
  have after:=a.next_acquisition b (ay.trans byT.symm) (by omega)
  obtain ⟨t,lo,tH,hit,depart⟩:=F.seed_exits (by omega) old
  refine ⟨t,lo,tH,hit,depart,?_⟩
  by_cases i:Internal H t (F.members t) q.target
  · obtain ⟨x,adjacent,e,ex,ey,et⟩:=i
    have eb:=e.before
    have bafter:t≤ b.acquire:=by
      by_contra! bad
      have no:=((F.resident (u:=q.old+1) (v:=t) (by omega) lo (by omega) hit)
        b.acquire (by omega) bad).2 b.donor
      exact no (by simpa [byT] using b.pair)
    have same:x=q.next:=by
      rcases lt_trichotomy x q.next with lt|eq|gt
      · exact (owned.no_middle x (by omega) lt ⟨e,ex,ey⟩).elim
      · exact eq
      · have:=b.next_acquisition e (byT.trans ey.symm) (by omega)
        have:=b.before
        omega
    rw [same] at ex adjacent
    have nm:2≤(F.members t).length:=by
      cases xs:F.members t with
      | nil => simp [xs,adj] at adjacent
      | cons a as =>
        cases as with
        | nil => simp [xs,adj] at adjacent
        | cons z zs => simp
    have cap:=e.pair
    rw [et,ex,ey] at cap
    have active:Active H t (F.members t):=
      ⟨(H.capture_installs tH cap).1,q.target,hit,
        ((H.capture_path cap).interior (H.ordered t (by omega))).2.1⟩
    exact .inr ⟨F.mem_dates.mpr ⟨tH,lo,nm,active⟩,F.ordinary_mem.mpr ⟨adjacent,e,ex,ey,et⟩⟩
  · exact .inl ⟨lo,tH,hit,depart,i⟩
theorem owner_exit_real {H:Trace} {q:OwnerStep} (owned:H.OwnerTransition q)
    (val:q.old< H.n) (pop:H.op q.old=.pop q.old) :
    let F:=track H q.old val pop
    ∃t,q.old+1≤ t ∧ t< H.n ∧ q.target∈F.members t ∧ q.target∉F.members (t+1) ∧
      (F.BadExit t q.target ∨ (t∈F.dates ∧ (q.next,q.target)∈(F.activeRound t).ordinary)):=by
  obtain ⟨a,eq,name⟩:=owned.old
  apply owner_exit owned
  simpa [←eq,←name] using receipt_seed a
theorem owner_real_bound {H:Trace} {q:OwnerStep} (owned:H.OwnerTransition q) :
    q.old< H.n ∧ H.op q.old=.pop q.old:=by
  obtain ⟨a,eq,ay⟩:=owned.old
  simpa [←eq] using And.intro a.valid (receipt_death a)
theorem multi_dates {H s seed} (F:Follow H s seed) (u) :
    u∈F.dates.toFinset ↔ F.Multi u:=by
  simp only [List.mem_toFinset,F.mem_dates,Follow.Multi]
  tauto
theorem dates_nodup {H s seed} (F:Follow H s seed):F.dates.Nodup:=
  List.Nodup.filter _ List.nodup_range
theorem ordinary_in_release {H:Trace} {q:OwnerStep} (v:q.old< H.n)
    (pop:H.op q.old=.pop q.old) {t}
    (d:t∈(track H q.old v pop).dates) (m:(q.next,q.target)∈((track H q.old v pop).activeRound t).ordinary) :
    q∈(release H q.old).ordinary:=by
  have yes:q.old< H.n ∧ H.op q.old=.pop q.old:=⟨v,pop⟩
  simp only [release,dif_pos yes,releaseOf,Release.ordinary]
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨t,d,rfl⟩,
    List.mem_map.mpr ⟨(q.next,q.target),m,by cases q; rfl⟩⟩
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortExitPrefix -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open CohortBudget
namespace Follow
variable {H:Trace} {s:Nat} {seed:List Nat}
theorem bad_prefix_card (F:Follow H s seed) (horizon:Nat) (E:Finset Nat)
    (exits:∀y∈E,∃t,t< horizon ∧ F.BadExit t y) :
    E.card ≤ 3*(1+(F.dates.filter (·< horizon)).length):=by
  classical
  let ds:=F.dates.filter (·< horizon)
  let D:=ds.toFinset
  let day (y:Nat):=if m:y∈E then (exits y m).choose else 0
  have daySpec {y} (m:y∈E):day y< horizon ∧ F.BadExit (day y) y:=by
    simpa only [day,dif_pos m] using (exits y m).choose_spec
  have exactD:∀t,t< horizon→(t∈D ↔ F.Multi t):=by
    intro t lo
    simp only [D,ds,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,lo,and_true]
    simpa using multi_dates F t
  have size:D.card=ds.length:=List.toFinset_card_of_nodup ((dates_nodup F).filter _)
  have bill:=Finset.card_le_card_of_injOn (s:=E) (t:=Finset.range (3*(1+D.card)))
    (fun y => F.ticket D (day y) y) (fun y _=> Finset.mem_range.mpr (F.ticket_lt _ _ _)) (by
      intro x hx y hy eq
      exact F.ticket_injective D horizon exactD (daySpec hx).1 (daySpec hy).1 (daySpec hx).2 (daySpec hy).2 eq)
  simpa only [Finset.card_range,size,ds] using bill
end Follow
theorem transition_by_old_target {H:Trace} {a b:OwnerStep}
    (ha:H.OwnerTransition a) (hb:H.OwnerTransition b) (old:a.old=b.old)
    (target:a.target=b.target):a=b:=by
  have matchNext:a.next=b.next:=by
    rcases lt_trichotomy a.next b.next with lt|eq|gt
    · have m:=hb.no_middle a.next (old ▸ ha.increasing) lt
      exact (m (target ▸ ha.next)).elim
    · exact eq
    · have m:=ha.no_middle b.next (old.symm ▸ hb.increasing) gt
      exact (m (target.symm ▸ hb.next)).elim
  cases a; cases b
  simp_all
theorem exit_or_ordinary {H:Trace} {q:OwnerStep} (owned:H.OwnerTransition q)
    (valid:q.old< H.n) (pop:H.op q.old=.pop q.old)
    (no:q∉(release H q.old).ordinary) :
    ∃t,t< H.n ∧ (track H q.old valid pop).BadExit t q.target:=by
  obtain ⟨t,_,h,_,_,bad|⟨date,ordinary⟩⟩:=owner_exit_real owned valid pop
  · exact ⟨t,h,bad⟩
  · exact (no (ordinary_in_release valid pop date ordinary)).elim
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortAllExits -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open CohortBudget
noncomputable def externalSteps (H:Trace):=
  (steps H.ownerColumns).filter (fun q=> decide (q∉(release H q.old).ordinary))
private theorem release_donor_all (H:Trace) (p:Nat):(release H p).donor=p:=by
  unfold release; split <;> rfl
private theorem physical_exit_local (H:Trace) (p:Nat) (valid:p< H.n)
    (pop:H.op p=.pop p) :
    ((externalSteps H).filter (fun q=> q.old==p)).length ≤ 3*(1+(release H p).rounds.length):=by
  classical
  let F:=track H p valid pop
  let es:=(externalSteps H).filter (fun q=> q.old==p)
  have step (q) (m:q∈es):H.OwnerTransition q ∧ q.old=p ∧ q∉(release H q.old).ordinary:=by
    rcases List.mem_filter.mp m with ⟨n,eq⟩
    rcases List.mem_filter.mp n with ⟨orig,notOrd⟩
    exact ⟨(H.owner_step_iff q).mp orig,by simpa using eq,by simpa using notOrd⟩
  have nd:es.Nodup:=(H.steps_nodup.filter _).filter _
  let E:=es.toFinset.image OwnerStep.target
  have unique:Set.InjOn OwnerStep.target (↑es.toFinset):=by
    intro a ma b mb eq
    obtain ⟨sa,ao,_⟩:=step a (List.mem_toFinset.mp ma)
    obtain ⟨sb,bo,_⟩:=step b (List.mem_toFinset.mp mb)
    exact transition_by_old_target sa sb (ao.trans bo.symm) eq
  have exactSize:E.card=es.length:=
    (Finset.card_image_of_injOn unique).trans (List.toFinset_card_of_nodup nd)
  have paid (y:Nat) (mem:y∈E):∃t,t< H.n ∧ F.BadExit t y:=by
    obtain ⟨q,m,rfl⟩:=Finset.mem_image.mp mem
    obtain ⟨h,eq,no⟩:=step q (List.mem_toFinset.mp m)
    subst p
    exact exit_or_ordinary h valid pop no
  have bound:=F.bad_prefix_card H.n E paid
  have allDates:(F.dates.filter (·< H.n))=F.dates:=
    List.filter_eq_self.mpr (fun t m=> by simpa using (F.mem_dates.mp m).1)
  have yes:p< H.n ∧ H.op p=.pop p:=⟨valid,pop⟩
  simpa only [exactSize,allDates,release,dif_pos yes,releaseOf,List.length_map,F,es] using bound
private theorem contains_piece {α β:Type} (f:α→ List β) {xs:List α} {x}
    (m:x∈xs):(f x).Sublist (xs.flatMap f):=by
  simpa only [List.flatMap] using List.sublist_flatten_of_mem (List.mem_map.mpr ⟨x,m,rfl⟩:f x∈xs.map f)
theorem physical_all (H:Trace) (B:Nat) (enough:3≤ B) :
    ∃exits:List OwnerStep,
      (steps H.ownerColumns).Subperm
        ((((List.range H.n).map (release H)).flatMap Release.ordinary) ++ exits) ∧
      (exits.map OwnerStep.old).Subperm (exitCopies B ((List.range H.n).map (release H))):=by
  classical
  refine ⟨externalSteps H,H.steps_nodup.subperm ?_,List.subperm_iff_count.mpr ?_⟩
  · intro q m
    by_cases paid:q∈(release H q.old).ordinary
    · have v:=(owner_real_bound ((H.owner_step_iff q).mp m)).1
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨q.old,List.mem_range.mpr v,rfl⟩,paid⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨m,by simpa using paid⟩)
  · intro p
    by_cases present:p∈(externalSteps H).map OwnerStep.old
    · obtain ⟨q,m,eq⟩:=List.mem_map.mp present
      have owned:=(H.owner_step_iff q).mp (List.mem_filter.mp m).1
      obtain ⟨valid,pop⟩:=owner_real_bound owned
      rw [eq] at valid pop
      have cost:=physical_exit_local H p valid pop
      have lc:List.count p ((externalSteps H).map OwnerStep.old) =
          ((externalSteps H).filter (fun q=> q.old==p)).length:=by
        simp only [List.count_eq_length_filter,List.filter_map,List.length_map]; rfl
      have donor:=release_donor_all H p
      let r:=release H p
      have contains:=contains_piece (fun s:Release=> List.replicate (B*(1+s.rounds.length)) s.donor)
          (List.mem_map.mpr ⟨p,List.mem_range.mpr valid,rfl⟩ :
            r∈(List.range H.n).map (release H))
      have low:=List.subperm_iff_count.mp contains.subperm p
      change List.count p (List.replicate (B*(1+r.rounds.length)) r.donor) ≤ _ at low
      have fee:List.count p (List.replicate (B*(1+r.rounds.length)) r.donor)=B*(1+r.rounds.length):=by
        simp [r,donor]
      rw [fee] at low
      rw [lc]
      exact cost.trans ((Nat.mul_le_mul_right (1+r.rounds.length) enough).trans low)
    · simp [List.count_eq_zero_of_not_mem present]
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortYoungWindow -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort.Follow
variable {H:Trace} {s:Nat} {seed:List Nat} (F:Follow H s seed)
noncomputable def earlyDates (a:Nat):=F.dates.take a
noncomputable def cutoff (a:Nat):=(F.dates.drop a).headD H.n
theorem dates_order:F.dates.Pairwise (·<·):=List.pairwise_lt_range.filter _
theorem young_window (a:Nat) :
    (∀t,t∈F.earlyDates a ↔ t∈F.dates ∧ t< F.cutoff a) ∧
    F.cutoff a≤ H.n ∧ (F.cutoff a=H.n ∨
      (F.earlyDates a).length=a ∧ F.cutoff a∈F.dates):=by
  have eq:F.earlyDates a++F.dates.drop a=F.dates:=List.take_append_drop ..
  have sorted:=F.dates_order
  cases tail:F.dates.drop a with
  | nil =>
    have same:F.earlyDates a=F.dates:=by simpa [tail] using eq
    have bound:F.cutoff a=H.n:=by simp [cutoff,tail]
    rw [same,bound]
    exact ⟨fun t=>⟨fun m=>⟨m,(F.mem_dates.mp m).1⟩,And.left⟩,by omega,.inl rfl⟩
  | cons u us =>
    rw [tail] at eq
    have split:=List.pairwise_append.mp (eq ▸ sorted:(F.earlyDates a++u::us).Pairwise (·<·))
    have bound:F.cutoff a=u:=by simp [cutoff,tail]
    rw [bound]
    have first:u∈F.dates:=eq ▸ (List.mem_append_right _ (show u∈u::us from List.mem_cons_self))
    have lengthy:(F.earlyDates a).length=a:=by
      have l:=congrArg List.length tail
      simp only [List.length_drop,List.length_cons] at l
      simp [earlyDates,List.length_take,Nat.min_eq_left (show a≤ F.dates.length by omega)]
    refine ⟨fun t=>⟨fun m=>⟨eq ▸ List.mem_append_left _ m,split.2.2 t m u List.mem_cons_self⟩,?_⟩,
      Nat.le_of_lt (F.mem_dates.mp first).1,.inr ⟨lengthy,first⟩⟩
    rintro ⟨m,lo⟩
    rw [← eq] at m
    rcases List.mem_append.mp m with yes|no
    · exact yes
    · rcases List.mem_cons.mp no with rfl|later
      · omega
      · have:=(List.pairwise_cons.mp split.2.1).1 _ later; omega
theorem early_length (a:Nat):(F.earlyDates a).length≤ a:=by
  simp [earlyDates,List.length_take]
theorem cutoff_size (a:Nat) (start:s≤ H.n) :
    (F.members (F.cutoff a)).length ≤ 1+seed.length/2^a:=by
  obtain ⟨earlier,bound,endEq|⟨exactly,active⟩⟩:=F.young_window a
  · have no:F.members H.n=[]:=by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x m
      have real:=(F.placed H.n start (by omega)).alive m
      simp [H.finish,Forest.labels] at real
    simp [endEq,no]
  · let R:=(F.earlyDates a).toFinset
    have card:R.card=a:=(List.toFinset_card_of_nodup
      ((List.Nodup.filter _ List.nodup_range:F.dates.Nodup).sublist (List.take_sublist ..))).trans exactly
    have short:=F.after_rounds R (fun t m=>(earlier t).mp (List.mem_toFinset.mp m) |>.1) (F.cutoff a)
      (fun t m=>(earlier t).mp (List.mem_toFinset.mp m) |>.2) (F.mem_dates.mp active).2.1 bound
    rw [card] at short
    have div:(F.members (F.cutoff a)).length-1 ≤ seed.length/2^a:=by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [Nat.mul_comm]
      omega
    omega
end DequeSplay.Cohort.Follow
end
/- BEGIN source module Splay.CohortYoung -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open CohortBudget
noncomputable section
open Classical
def Young (H:Trace) (a:Nat) (q:OwnerStep):Prop:=
  ∃(v:q.old< H.n) (pop:H.op q.old=.pop q.old),
    ∃t∈(track H q.old v pop).earlyDates a,
      (q.next,q.target)∈((track H q.old v pop).activeRound t).ordinary
def youngSteps (H:Trace) (a:Nat):=
  (steps H.ownerColumns).filter (fun q=> decide (Young H a q))
def olderSteps (H:Trace) (a:Nat):=
  (steps H.ownerColumns).filter (fun q=> decide (¬Young H a q))
end
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortYoungRemainder -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open CohortBudget
noncomputable section
open Classical
theorem early_filtered_length {H s seed} (F:Follow H s seed) (a:Nat) :
    (F.dates.filter (·< F.cutoff a)).length≤ a:=by
  let D:=F.dates.filter (·< F.cutoff a)
  have sub:D.toFinset ⊆ (F.earlyDates a).toFinset:=by
    intro t ht
    exact List.mem_toFinset.mpr ((F.young_window a).1 t |>.mpr
      (by simpa [D] using List.mem_toFinset.mp ht))
  have bill:=(List.toFinset_card_of_nodup ((dates_nodup F).filter (·< F.cutoff a))).symm.le
  exact bill.trans ((Finset.card_le_card sub).trans ((List.toFinset_card_le (l:=F.earlyDates a)).trans (F.early_length a)))
theorem old_donor_count {H:Trace} {p a:Nat} (U:Finset OwnerStep)
    (valid:∀q∈U,H.OwnerTransition q ∧ q.old=p ∧ ¬Young H a q) :
    U.card≤3*(1+a)+1+(release H p).children.length/2^a:=by
  classical
  rcases U.eq_empty_or_nonempty with rfl|⟨v,vm⟩
  · simp
  obtain ⟨ownV,donV,_⟩:=valid v vm
  have pp:p< H.n ∧ H.op p=.pop p:=by simpa [donV] using owner_real_bound ownV
  obtain ⟨pBound,pop⟩:=pp
  clear donV
  let F:=track H p pBound pop
  let E:=U.image OwnerStep.target
  let B:=E.filter (fun y=>∃t,t< F.cutoff a ∧ F.BadExit t y)
  have card:E.card=U.card:=Finset.card_image_of_injOn (by
    intro q mq r mr same
    obtain ⟨oq,dq,_⟩:=valid q mq
    obtain ⟨orr,dr,_⟩:=valid r mr
    exact transition_by_old_target oq orr (dq.trans dr.symm) same)
  have window:=F.young_window a
  have reached:p+1≤ F.cutoff a:=by
    rcases window.2.2 with last|⟨_,m⟩
    · omega
    · exact (F.mem_dates.mp m).2.1
  have cover:E⊆B∪(F.members (F.cutoff a)).toFinset:=by
    intro y h
    obtain ⟨q,qmem,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨oq,dq,no⟩:=valid q qmem
    subst p
    obtain ⟨t,_,tv,live,_,out⟩:=owner_exit_real oq pBound pop
    by_cases early:t< F.cutoff a
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image_of_mem _ qmem,t,early,?_⟩
      rcases out with bad|⟨date,pair⟩
      · exact bad
      · exact (no ⟨pBound,pop,t,(window.1 t).mpr ⟨date,early⟩,pair⟩).elim
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
        ((F.shrinks reached (by omega) (by omega:t≤ H.n)).subset live))
  have before:=F.bad_prefix_card (F.cutoff a) B (fun _ m=>(Finset.mem_filter.mp m).2)
  have cheap:=early_filtered_length F a
  have tail:=F.cutoff_size a (by omega)
  have final:=(Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have uniq:=List.toFinset_card_le (l:=F.members (F.cutoff a))
  have real:(release H p).children=names H p p:=by
    simp [release,pBound,pop,releaseOf]
  rw [real]
  omega
theorem older_length (H:Trace) (a:Nat) :
    (olderSteps H a).length ≤ (3*(1+a)+1)*H.n + H.cohortAccount.work/2^a:=by
  let L:=olderSteps H a
  let S:=L.toFinset
  let d (p:Nat):=(release H p).children.length
  have members {q} (h:q∈S):H.OwnerTransition q ∧ ¬Young H a q:=by
    obtain ⟨owned,no⟩:=List.mem_filter.mp (List.mem_toFinset.mp h)
    exact ⟨(H.owner_step_iff _).1 owned,of_decide_eq_true no⟩
  have nodup:L.Nodup:=(H.steps_nodup).filter _
  have sum:=Finset.card_eq_sum_card_fiberwise (s:=S) (f:=OwnerStep.old) (t:=Finset.range H.n)
    (fun q m=> Finset.mem_range.mpr (owner_real_bound (members m).1).1)
  have cap:=Finset.sum_le_sum (s:=Finset.range H.n) (f:=fun p=>(S.filter (fun q=> q.old=p)).card)
    (g:=fun p=>3*(1+a)+1+d p/2^a) (fun p _=> old_donor_count _ (by
      intro q qm; obtain ⟨m,atP⟩:=Finset.mem_filter.mp qm
      exact ⟨(members m).1,atP,(members m).2⟩))
  have child:=H.cohortAccount.childMass
  rw [H.account_releases,bill_map] at child
  have ls:=List.sum_toFinset d (List.nodup_range (n:=H.n))
  have range:(List.range H.n).toFinset=Finset.range H.n:=by ext; simp
  rw [range] at ls
  have volume:(∑p∈Finset.range H.n,d p) ≤ H.cohortAccount.work:=
    ls.le.trans child
  have group:(∑p∈Finset.range H.n,d p/2^a) ≤ H.cohortAccount.work/2^a:=by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun p _=> Nat.div_mul_le_self (d p) (2^a))).trans volume
  rw [Finset.sum_add_distrib] at cap
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.mul_comm H.n] at cap
  have result:=(List.toFinset_card_of_nodup nodup).symm.le.trans ((Nat.le_of_eq sum).trans cap)
  exact result.trans (Nat.add_le_add_left group _)
end
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortYoungSisters -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open CohortBudget
noncomputable section
open Classical
private theorem young_mem {H:Trace} {a:Nat} {q:OwnerStep} (m:q∈youngSteps H a) :
    Young H a q:=of_decide_eq_true (List.mem_filter.mp m).2
private theorem early_witness {H:Trace} {a:Nat} {q:OwnerStep}
    (young:Young H a q) {p x} (same:q.sister=(p,x))
    (valid:p< H.n) (pop:H.op p=.pop p) :
    ∃t∈(track H p valid pop).earlyDates a,∃e:H.Receipt,
      e.donor=x ∧ e.target=q.target ∧ e.acquire=t:=by
  obtain ⟨qp,qx⟩:=Prod.mk.inj same
  subst p;subst x
  obtain ⟨v,y,t,time,hit⟩:=young
  exact ⟨t,time,((track H q.old v y).ordinary_mem.mp hit).2⟩
private theorem sister_raw {H:Trace} {a:Nat} {q:OwnerStep} (young:Young H a q) :
    q.sister∈H.rawPairs:=by
  obtain ⟨v,y,t,time,hit⟩:=young
  let F:=track H q.old v y
  have mem:t∈F.dates:=(List.take_sublist ..).subset time
  obtain ⟨valid,lower,_,_⟩:=F.mem_dates.mp mem
  obtain ⟨pre,post,split⟩:=list_adj_parts (F.ordinary_mem.mp hit).1
  have mm:q.next∈F.members t:=by simp [split]
  obtain ⟨e,ep,en,_⟩:=F.resident_receipt (by omega) valid.le mm
  exact List.mem_flatMap.mpr ⟨e.acquire,List.mem_range.mpr (e.before.trans e.valid),
    by simpa only [Trace.Capture,OwnerStep.sister,ep,en] using e.pair⟩
theorem young_sisters (H:Trace) (a:Nat) :
    ((youngSteps H a).map OwnerStep.sister).Subperm ((List.replicate a H.rawPairs).flatten):=by
  classical
  apply List.subperm_iff_count.mpr
  rintro ⟨p,x⟩
  letI:BEq (Nat × Nat):=instBEqOfDecidableEq
  let L:=youngSteps H a
  let keep (q:OwnerStep):=q.sister==(p,x)
  let B:=L.filter keep
  have card:(L.map OwnerStep.sister).count (p,x)=B.toFinset.card:=by
    have nd:B.Nodup:=((H.steps_nodup).filter _).filter _
    rw [List.toFinset_card_of_nodup nd]
    rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    rfl
  change (L.map OwnerStep.sister).count (p,x)≤_
  rw [card]
  by_cases no:B=[]
  · simp [no]
  obtain ⟨q,qB⟩:=List.exists_mem_of_ne_nil B no
  have parts (z) (m:z∈B):Young H a z ∧ z.sister=(p,x):=by
    obtain ⟨inside,same⟩:=List.mem_filter.mp m
    exact ⟨young_mem inside,of_decide_eq_true (by simpa [keep] using same)⟩
  obtain ⟨qy,qs⟩:=parts q qB
  obtain ⟨qv,qp,_⟩:=qy
  have peq:= (Prod.mk.inj qs).1
  have valid:p< H.n:=by simpa only [←peq] using qv
  have pop:H.op p=.pop p:=by simpa only [←peq] using qp
  let D:=(track H p valid pop).earlyDates a
  have support (q:OwnerStep) (m:q∈B) :
      ∃t∈D,∃e:H.Receipt,e.donor=x ∧ e.target=q.target ∧ e.acquire=t:=
    early_witness (parts q m).1 (parts q m).2 valid pop
  let index (q:OwnerStep):=if m:q∈B then Classical.choose (support q m) else 0
  have dates (q) (m:q∈B):index q∈D ∧ ∃e:H.Receipt,
      e.donor=x ∧ e.target=q.target ∧ e.acquire=index q:=by
    simpa only [index,dif_pos m] using Classical.choose_spec (support q m)
  have cost:=Finset.card_le_card_of_injOn (s:=B.toFinset) (t:=D.toFinset) index
    (by intro q m;exact List.mem_toFinset.mpr (dates q (List.mem_toFinset.mp m)).1)
    (by
      intro u um w wm it
      have ua:=List.mem_toFinset.mp um
      have wa:=List.mem_toFinset.mp wm
      obtain ⟨e,ex,ez,et⟩:=(dates u ua).2
      obtain ⟨f,fx,fz,ft⟩:=(dates w wa).2
      have same:=e.equal_of_acquire f (ex.trans fx.symm) (et.trans (it.trans ft.symm))
      have target:=ez.symm.trans ((congrArg Trace.Receipt.target same).trans fz)
      obtain ⟨uo,uw⟩:=Prod.mk.inj ((parts u ua).2.trans (parts w wa).2.symm)
      cases u;cases w;simp_all)
  have limit:B.toFinset.card≤ a:=cost.trans ((List.toFinset_card_le D).trans ((track H p valid pop).early_length a))
  have actual:(p,x)∈H.rawPairs:=qs ▸ sister_raw (parts q qB).1
  have pos:=List.count_pos_iff.mpr actual
  have big:a≤ a*H.rawPairs.count (p,x):=by simpa using Nat.mul_le_mul_left a pos
  exact limit.trans (by simpa [List.count_flatten] using big)
end
end DequeSplay.Cohort
end
/- BEGIN source module Splay.CohortYoungCover -/
section
variable {α β γ:Type _}
namespace DequeSplay.Cohort
open CohortBudget
theorem young_covered (H:Trace):H.YoungCovered 3:=by
  classical
  intro a
  refine ⟨youngSteps H a,olderSteps H a,?_,?_,young_sisters H a,?_⟩
  · have coverage:=(List.filter_append_perm (fun q=> decide (Young H a q)) (steps H.ownerColumns)).symm
    simpa [youngSteps,olderSteps] using coverage.subperm
  · exact ((List.filter_sublist ..).map OwnerStep.current).subperm.trans H.current_subperm
  · have sum:=older_length H a
    rw [H.account_work] at sum
    exact sum.trans (Nat.add_le_add_right (by nlinarith) _)
end DequeSplay.Cohort
end
/- BEGIN source module Splay.NativeLinear -/
section
variable {α β γ:Type _}
namespace DequeSplay.Trace
theorem native_linear:∃ C:Nat,∀ H:Trace,H.cost ≤ C*H.n:=
  native_of_exit_covers 3 3 (fun H=> Cohort.physical_all H 3 (by decide)) Cohort.young_covered
end DequeSplay.Trace
end
/- BEGIN source module AlgoLib.DataStructures.BinaryTree.BinaryTree -/
section
variable {α β γ:Type _}
/-
Copyright (c) 2025 Sorrachai Yingchareonthawornchai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Antoine du Fresne von Hohenesche,
  Sorrachai Yingchareonthawornchai
-/
set_option linter.style.header false
variable {α:Type}
namespace BinaryTree
section CoreDefs
@[simp] lemma num_nodes_empty:num_nodes (nil:BinaryTree α) = 0:=rfl
@[simp] lemma num_nodes_node (l:BinaryTree α) (k:α) (r:BinaryTree α) :
    (l △[k] r).num_nodes = 1 + l.num_nodes + r.num_nodes:=rfl
def toKeyList:BinaryTree α → List α
  | .nil => []
  | l △[k] r => l.toKeyList ++ [k] ++ r.toKeyList
@[simp] lemma toKeyList_empty:toKeyList (nil:BinaryTree α) = []:=rfl
@[simp] lemma toKeyList_node (l:BinaryTree α) (k:α) (r:BinaryTree α) :
    (l △[k] r).toKeyList = l.toKeyList ++ [k] ++ r.toKeyList:=rfl
lemma eq_nil_of_toKeyList_eq_nil {t:BinaryTree α} (h:toKeyList t = []):t = nil:=by
  cases t <;> simp_all
lemma num_nodes_eq_length_toKeyList (t:BinaryTree α):t.num_nodes = t.toKeyList.length:=by
  induction t <;> simp_all; omega
def BST_contains [LinearOrder α] (t:BinaryTree α) (q:α):Prop:=
  match t with
  | .nil => False
  | l △[key] r =>
    if q < key then
      l.BST_contains q
    else if key < q then
      r.BST_contains q
    else
      True
end CoreDefs
section Membership
@[simp] lemma not_mem_nil (a:α):a ∉ (nil:BinaryTree α):=nofun
@[simp] lemma mem_node_iff {a k:α} {l r:BinaryTree α} :
    a ∈ (l △[k] r) ↔ a = k ∨ a ∈ l ∨ a ∈ r:=by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · cases h with
    | here    => exact Or.inl rfl
    | left h  => exact Or.inr (Or.inl h)
    | right h => exact Or.inr (Or.inr h)
  · rcases h with rfl | h | h
    · exact .here
    · exact .left h
    · exact .right h
theorem mem_iff_mem_toKeyList {a:α} {t:BinaryTree α} :
    a ∈ t ↔ a ∈ t.toKeyList:=by
  induction t with
  | nil => simp
  | node k l r ihl ihr =>
    rw [toKeyList_node,mem_node_iff]
    simp only [List.mem_append,List.mem_singleton,ihl,ihr]
    tauto
instance decidableMem [DecidableEq α] (a:α):∀ t:BinaryTree α,Decidable (a ∈ t)
  | .nil       => isFalse nofun
  | l △[k] r =>
    haveI:Decidable (a ∈ l):=decidableMem a l
    haveI:Decidable (a ∈ r):=decidableMem a r
    decidable_of_iff (a = k ∨ a ∈ l ∨ a ∈ r) mem_node_iff.symm
end Membership
section Transformations
def mirror:BinaryTree α → BinaryTree α
  | .nil => .nil
  | l △[k] r => r.mirror △[k] l.mirror
@[simp] lemma mirror_empty:(nil:BinaryTree α).mirror = nil:=rfl
@[simp] lemma mirror_node (l:BinaryTree α) (k:α) (r:BinaryTree α) :
    (l △[k] r).mirror = r.mirror △[k] l.mirror:=rfl
@[simp] lemma mirror_mirror (t:BinaryTree α):t.mirror.mirror = t:=by
  induction t <;> simp_all
@[simp] lemma num_nodes_mirror (t:BinaryTree α):t.mirror.num_nodes = t.num_nodes:=by
  induction t <;> simp_all [num_nodes]; omega
@[simp] lemma toKeyList_mirror (t:BinaryTree α):t.mirror.toKeyList = t.toKeyList.reverse:=by
  induction t <;> simp_all [toKeyList]
@[simp] lemma mirror_rotateRight (t:BinaryTree α) :
    (rotateRight t).mirror = rotateLeft t.mirror:=by
  rcases t with _ | ⟨k,(_ | ⟨lk,ll,lr⟩),r⟩ <;>
    simp [rotateRight,rotateLeft,mirror]
@[simp] lemma mirror_rotateLeft (t:BinaryTree α) :
    (rotateLeft t).mirror = rotateRight t.mirror:=by
  rcases t with _ | ⟨k,l,(_ | ⟨rk,rl,rr⟩)⟩ <;>
    simp [rotateRight,rotateLeft,mirror]
@[simp] theorem num_nodes_rotateRight (t:BinaryTree α) :
    (rotateRight t).num_nodes = t.num_nodes:=by
  rcases t with _ | ⟨k,(_ | ⟨lk,ll,lr⟩),r⟩ <;>
    simp [rotateRight]; omega
@[simp] theorem num_nodes_rotateLeft (t:BinaryTree α) :
    (rotateLeft t).num_nodes = t.num_nodes:=by
  have h:=num_nodes_rotateRight t.mirror
  simp only [← mirror_rotateLeft,num_nodes_mirror] at h; exact h
end Transformations
section ContainsLemmas
@[simp] lemma not_contains_empty [LinearOrder α] (q:α) :
    ¬ (nil:BinaryTree α).BST_contains q:=nofun
@[simp] lemma contains_node_lt [LinearOrder α] {l:BinaryTree α} {k q:α}
    {r:BinaryTree α} (h:q < k) :
    (l △[k] r).BST_contains q ↔ l.BST_contains q:=by
  simp [BST_contains,h]
@[simp] lemma contains_node_gt [LinearOrder α] {l:BinaryTree α} {k q:α}
    {r:BinaryTree α} (h:k < q) :
    (l △[k] r).BST_contains q ↔ r.BST_contains q:=by
  simp [BST_contains,h,not_lt_of_gt h]
@[simp] lemma contains_node_not_eq_not_lt [LinearOrder α]
    {l:BinaryTree α} {k q:α} {r:BinaryTree α}
    (h1:¬ q = k) (h2:¬ q < k) :
    (l △[k] r).BST_contains q ↔ r.BST_contains q:=by
  have hgt:k < q:=lt_of_le_of_ne (Std.not_lt.mp h2) (Ne.symm (Ne.intro h1))
  simp [BST_contains,hgt,not_lt_of_gt hgt]
end ContainsLemmas
section Invariants
end Invariants
section IsBSTAccessors
@[simp] lemma IsBSTAux_nil [LinearOrder α] (lb ub:Option α) :
    IsBSTAux (.nil:BinaryTree α) lb ub:=.nil lb ub
@[simp] lemma IsBSTAux_node [LinearOrder α] (l:BinaryTree α) (k:α) (r:BinaryTree α)
    (lb ub:Option α) :
    IsBSTAux (l △[k] r) lb ub ↔
      lb.elim True (· < k) ∧ ub.elim True (k < ·) ∧
      IsBSTAux l lb (some k) ∧ IsBSTAux r (some k) ub:=
  ⟨fun h => by cases h with | node hlb hub hl hr => exact ⟨hlb,hub,hl,hr⟩,
   fun ⟨h1,h2,h3,h4⟩ => .node h1 h2 h3 h4⟩
@[simp] lemma IsBST_node [LinearOrder α] (l:BinaryTree α) (k:α) (r:BinaryTree α) :
    IsBST (l △[k] r) ↔ IsBSTAux l none (some k) ∧ IsBSTAux r (some k) none:=by
  simp [IsBST,IsBSTAux_node]
private lemma IsBSTAux_children_none [LinearOrder α] {t:BinaryTree α} {x y:Option α}
    (h:IsBSTAux t x y):IsBSTAux t none y ∧ IsBSTAux t x none:=by
  induction h <;> simp_all
theorem IsBST_left_of_IsBST [LinearOrder α] {k:α} {l r:BinaryTree α}
    (hbst:IsBST (l △[k] r)):IsBST l:=
  (IsBSTAux_children_none ((IsBST_node l k r).mp hbst).1).2
theorem IsBST_right_of_IsBST [LinearOrder α] {k:α} {l r:BinaryTree α}
    (hbst:IsBST (l △[k] r)):IsBST r:=
  (IsBSTAux_children_none ((IsBST_node l k r).mp hbst).2).1
end IsBSTAccessors
section BSTMembership
private lemma IsBSTAux.lt_of_mem_ub [LinearOrder α] {t:BinaryTree α} {q ub:α}
    {lb:Option α} (h:IsBSTAux t lb (some ub)) (hmem:q ∈ t):q < ub:=by
  induction t generalizing lb ub with
  | nil => simp at hmem
  | node k l r ihl ihr =>
    obtain ⟨_,hub,hl,hr⟩:=(IsBSTAux_node l k r lb (some ub)).mp h
    rcases mem_node_iff.mp hmem with rfl | hml | hmr
    · exact hub
    · exact lt_trans (ihl hl hml) hub
    · exact ihr hr hmr
private lemma IsBSTAux.gt_of_mem_lb [LinearOrder α] {t:BinaryTree α} {q lb:α}
    {ub:Option α} (h:IsBSTAux t (some lb) ub) (hmem:q ∈ t):lb < q:=by
  induction t generalizing lb ub with
  | nil => simp at hmem
  | node k l r ihl ihr =>
    obtain ⟨hlb,_,hl,hr⟩:=(IsBSTAux_node l k r (some lb) ub).mp h
    rcases mem_node_iff.mp hmem with rfl | hml | hmr
    · exact hlb
    · exact ihl hl hml
    · exact lt_trans hlb (ihr hr hmr)
private theorem IsBSTAux.mem_imp_contains [LinearOrder α] {t:BinaryTree α} {q:α}
    {lb ub:Option α} (h:IsBSTAux t lb ub) (hmem:q ∈ t):t.BST_contains q:=by
  induction t generalizing lb ub with
  | nil => simp at hmem
  | node k l r ihl ihr =>
    obtain ⟨_,_,hl,hr⟩:=(IsBSTAux_node l k r lb ub).mp h
    rcases mem_node_iff.mp hmem with rfl | hml | hmr
    · simp [BST_contains]
    · have hlt:q < k:=IsBSTAux.lt_of_mem_ub hl hml
      simp only [BST_contains,if_pos hlt]
      exact ihl hl hml
    · have hgt:k < q:=IsBSTAux.gt_of_mem_lb hr hmr
      simp only [BST_contains,if_neg (not_lt.mpr hgt.le),if_pos hgt]
      exact ihr hr hmr
theorem mem_imp_contains [LinearOrder α] {t:BinaryTree α} (hbst:IsBST t)
    {q:α} (hmem:q ∈ t):t.BST_contains q:=
  IsBSTAux.mem_imp_contains hbst hmem
theorem lt_of_IsBST_left [LinearOrder α] (l:BinaryTree α) (k:α) (r:BinaryTree α)
    (hbst:IsBST (l △[k] r)) {q:α} (hql:q ∈ l):q < k:=
  IsBSTAux.lt_of_mem_ub ((IsBST_node l k r).mp hbst).1 hql
theorem gt_of_IsBST_right [LinearOrder α] (l:BinaryTree α) (k:α) (r:BinaryTree α)
    (hbst:IsBST (l △[k] r)) {q:α} (hqr:q ∈ r):k < q:=
  IsBSTAux.gt_of_mem_lb ((IsBST_node l k r).mp hbst).2 hqr
theorem ne_nil_of_mem {t:BinaryTree α} (q:α) (hq:q ∈ t):t ≠ nil:=by
  rintro rfl; exact not_mem_nil q hq
end BSTMembership
end BinaryTree
section BSTStructure
namespace BST
end BST
end BSTStructure
end
/- BEGIN source module AlgoLib.DataStructures.SplayTree.Basic -/
section
variable {α β γ:Type _}
/-
Copyright (c) 2026 Sorrachai Yingchareonthawornchai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Antoine du Fresne von Hohenesche,
  Sorrachai Yingchareonthawornchai
-/
variable {α:Type}
namespace SplayTree
open BinaryTree
section Definitions
def Dir.flip:Dir → Dir
  | .L => .R
  | .R => .L
@[simp] lemma Dir.flip_flip (d:Dir):d.flip.flip = d:=by cases d <;> rfl
@[simp] lemma Dir.flip_ne (d:Dir):d.flip ≠ d:=by cases d <;> simp [flip]
@[simp] lemma Dir.ne_flip (d:Dir):d ≠ d.flip:=by cases d <;> simp [flip]
@[simp] lemma mirror_bringUp (d:Dir) (t:BinaryTree α) :
    (d.bringUp t).mirror = d.flip.bringUp t.mirror:=by
  cases d <;> simp [Dir.bringUp,Dir.flip]
def Frame.flip (f:Frame α):Frame α:=
  { dir:=f.dir.flip,key:=f.key,sibling:=f.sibling.mirror }
@[simp] lemma mirror_attach (c:BinaryTree α) (f:Frame α) :
    (f.attach c).mirror = f.flip.attach c.mirror:=by
  cases f with | mk d k s =>
    cases d <;> simp [Frame.attach,Frame.flip,Dir.flip]
@[simp] lemma mirror_applyChild_bringUp (d₁ d₂:Dir)
    (t:BinaryTree α) :
    (applyChild d₁ d₂.bringUp t).mirror =
      applyChild d₁.flip d₂.flip.bringUp t.mirror:=by
  rcases t with _ | ⟨k,l,r⟩
  · cases d₁ <;> cases d₂ <;> simp [applyChild]
  · cases d₁ <;> cases d₂ <;>
      simp only [applyChild,Dir.flip,Dir.bringUp,
        mirror_node] <;> congr 1 <;>
      first | exact mirror_rotateRight _ | exact mirror_rotateLeft _
def reassemble (c:BinaryTree α) (path:List (Frame α)):BinaryTree α:=
  path.foldl (fun c' f => f.attach c') c
@[simp] lemma reassemble_nil (c:BinaryTree α):reassemble c [] = c:=rfl
@[simp] lemma reassemble_cons (c:BinaryTree α) (f:Frame α) (rest:List (Frame α)) :
    reassemble c (f :: rest) = reassemble (f.attach c) rest:=rfl
def Frame.nodes (f:Frame α):ℕ:=1 + f.sibling.num_nodes
def pathNodes:List (Frame α) → ℕ
  | [] => 0
  | f :: rest => f.nodes + pathNodes rest
end Definitions
section SplayUpInduction
@[simp] theorem splayUp_nil (c:BinaryTree α):splayUp c [] = c:=rfl
@[simp] theorem splayUp_singleton (c:BinaryTree α) (f:Frame α) :
    splayUp c [f] = f.dir.bringUp (f.attach c):=rfl
theorem splayUp_induction
    {motive:BinaryTree α → List (Frame α) → Prop}
    (nil:∀ c,motive c [])
    (single:∀ c f,motive c [f])
    (step:∀ c f1 f2 rest,
      (∀ c',motive c' rest) → motive c (f1 :: f2 :: rest))
    (c:BinaryTree α) (path:List (Frame α)):motive c path:=by
  induction path using List.twoStepInduction generalizing c with
  | nil => exact nil c
  | singleton f => exact single c f
  | cons_cons f1 f2 rest ih _ => exact step c f1 f2 rest (fun c' => ih c')
end SplayUpInduction
section NodeCount
@[simp] lemma pathNodes_nil:pathNodes ([]:List (Frame α)) = 0:=rfl
@[simp] lemma pathNodes_cons (f:Frame α) (rest:List (Frame α)) :
    pathNodes (f :: rest) = f.nodes + pathNodes rest:=rfl
@[simp]
theorem num_nodes_Frame_attach (c:BinaryTree α) (f:Frame α) :
    (f.attach c).num_nodes = c.num_nodes + f.nodes:=by
  unfold Frame.attach Frame.nodes
  cases f.dir <;> simp <;> omega
@[simp]
theorem num_nodes_bringUp (d:Dir) (t:BinaryTree α) :
    (d.bringUp t).num_nodes = t.num_nodes:=by
  cases d <;> simp [Dir.bringUp]
@[simp]
theorem num_nodes_applyChild (d:Dir) (op:BinaryTree α → BinaryTree α)
    (hop:∀ s,(op s).num_nodes = s.num_nodes) (t:BinaryTree α) :
    (applyChild d op t).num_nodes = t.num_nodes:=by
  cases t with
  | nil => rfl
  | node k l r =>
    cases d <;> simp [applyChild,hop]
@[simp]
theorem num_nodes_applyChild_bringUp (d₁ d₂:Dir) (t:BinaryTree α) :
    (applyChild d₁ d₂.bringUp t).num_nodes = t.num_nodes:=
  num_nodes_applyChild _ _ (num_nodes_bringUp _) _
@[simp]
theorem num_nodes_splayUp (c:BinaryTree α) (path:List (Frame α)) :
    (splayUp c path).num_nodes = c.num_nodes + pathNodes path:=by
  induction path using List.twoStepInduction generalizing c with
  | nil => simp [splayUp]
  | singleton f => simp [splayUp,Frame.nodes,pathNodes]
  | cons_cons f1 f2 rest ih _ =>
    unfold splayUp
    split_ifs with h
    · rw [ih]; simp [Frame.nodes,pathNodes_cons]; omega
    · rw [ih]; simp [Frame.nodes,pathNodes_cons]; omega
theorem num_nodes_descend_go [LinearOrder α] (t:BinaryTree α) (q:α) (acc:List (Frame α)) :
    let r:=descend.go q t acc
    r.1.num_nodes + pathNodes r.2 = t.num_nodes + pathNodes acc:=by
  induction t generalizing acc with
  | nil => simp [descend.go]
  | node k l r ihl ihr =>
    unfold descend.go
    split_ifs with h1 h2
    · simp
    · have:=ihl (acc:=⟨.L,k,r⟩ :: acc)
      simp [Frame.nodes] at this ⊢; omega
    · have:=ihr (acc:=⟨.R,k,l⟩ :: acc)
      simp [Frame.nodes] at this ⊢; omega
theorem num_nodes_descend [LinearOrder α] (t:BinaryTree α) (q:α) :
    (descend t q).1.num_nodes + pathNodes (descend t q).2 = t.num_nodes:=by
  have:=num_nodes_descend_go t q []
  simpa [descend] using this
@[simp]
theorem num_nodes_splay [LinearOrder α] (t:BinaryTree α) (q:α) :
    (splay t q).num_nodes = t.num_nodes:=by
  unfold splay
  have hd:=num_nodes_descend t q
  match h:descend t q with
  | (.nil,[]) =>
      rw [h] at hd
      simp at hd
      simp [hd]
  | (.nil,f :: rest) =>
      rw [h] at hd
      simp only [num_nodes_splayUp,num_nodes_Frame_attach,
        num_nodes_empty,pathNodes_cons] at hd ⊢
      omega
  | (.node k l r,path) =>
      rw [h] at hd
      simp only [num_nodes_splayUp]
      omega
end NodeCount
section DescendLemmas
@[simp] lemma descend_empty [LinearOrder α] (q:α):descend .nil q = (.nil,[]):=rfl
lemma descend_go_append [LinearOrder α] (q:α) (t:BinaryTree α) (acc:List (Frame α)) :
    descend.go q t acc =
      ((descend.go q t []).1,(descend.go q t []).2 ++ acc):=by
  induction t generalizing acc with
  | nil => simp [descend.go]
  | node k l r ihl ihr =>
    unfold descend.go
    split_ifs with h1 h2
    · simp
    · rw [ihl (acc:=⟨.L,k,r⟩ :: acc),
        ihl (acc:=[⟨.L,k,r⟩])]; simp
    · rw [ihr (acc:=⟨.R,k,l⟩ :: acc),
        ihr (acc:=[⟨.R,k,l⟩])]; simp
lemma descend_node_eq [LinearOrder α] (l:BinaryTree α) (k:α) (r:BinaryTree α) :
    descend (l △[k] r) k = (l △[k] r,[]):=by
  simp [descend,descend.go]
lemma descend_node_lt [LinearOrder α] {l:BinaryTree α} {k:α}
    {r:BinaryTree α} {q:α} (h:q < k) :
    descend (l △[k] r) q =
      ((descend l q).1,
       (descend l q).2 ++ [⟨.L,k,r⟩]):=by
  have hne:q ≠ k:=ne_of_lt h
  change descend.go q (l △[k] r) [] = _
  unfold descend.go
  rw [if_neg hne,if_pos h,descend_go_append q l [⟨.L,k,r⟩]]; rfl
lemma descend_node_gt [LinearOrder α] {l:BinaryTree α} {k:α}
    {r:BinaryTree α} {q:α} (h:k < q) :
    descend (l △[k] r) q =
      ((descend r q).1,
       (descend r q).2 ++ [⟨.R,k,l⟩]):=by
  have hne:q ≠ k:=ne_of_gt h
  change descend.go q (l △[k] r) [] = _
  unfold descend.go
  rw [if_neg hne,if_neg (not_lt.mpr h.le),
      descend_go_append q r [⟨.R,k,l⟩]]; rfl
theorem descend_go_preserves_tree [LinearOrder α] (t:BinaryTree α)
  (q:α) (acc:List (Frame α)) :
    reassemble (descend.go q t acc).1 (descend.go q t acc).2 =
      reassemble t acc:=by
  induction t generalizing acc with
  | nil => simp [descend.go]
  | node k l r ihl ihr =>
    unfold descend.go
    split_ifs with h1 h2
    · simp
    · exact ihl (acc:=⟨.L,k,r⟩ :: acc)
    · exact ihr (acc:=⟨.R,k,l⟩ :: acc)
theorem descend_preserves_tree [LinearOrder α] (t:BinaryTree α) (q:α) :
    reassemble (descend t q).1 (descend t q).2 = t:=by
  have:=descend_go_preserves_tree t q []
  simpa [descend] using this
end DescendLemmas
end SplayTree
end
/- BEGIN source module Challenge.MainDefinitions -/
section
variable {α β γ:Type _}
variable {α:Type}
namespace BinaryTree
end BinaryTree
namespace SplayTree
open BinaryTree
def DequeOp.isPop:DequeOp α → Bool
  | .pop => true
  | _ => false
def DequeOp.isEject:DequeOp α → Bool
  | .eject => true
  | _ => false
def popCount {m:ℕ} (ops:Fin m → DequeOp α):ℕ:=
  (Finset.univ.filter (fun i:Fin m => (ops i).isPop)).card
def ejectCount {m:ℕ} (ops:Fin m → DequeOp α):ℕ:=
  (Finset.univ.filter (fun i:Fin m => (ops i).isEject)).card
end SplayTree
end
/- BEGIN source module AlgoLib.DataStructures.SplayTree.Correctness -/
section
variable {α β γ:Type _}
/-
Copyright (c) 2026 Sorrachai Yingchareonthawornchai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Antoine du Fresne von Hohenesche,
  Sorrachai Yingchareonthawornchai
-/
variable {α:Type}
namespace SplayTree
open BinaryTree
section ToKeyListPreservation
@[simp] theorem toKeyList_rotateRight (t:BinaryTree α) :
    (rotateRight t).toKeyList = t.toKeyList:=by
  cases t; · rfl
  rename_i k l r
  cases l <;> simp [rotateRight,toKeyList]
@[simp] theorem toKeyList_rotateLeft (t:BinaryTree α) :
    (rotateLeft t).toKeyList = t.toKeyList:=by
  cases t; · rfl
  rename_i k l r
  cases r <;> simp [rotateLeft,toKeyList]
@[simp] theorem toKeyList_bringUp (d:Dir) (t:BinaryTree α) :
    (d.bringUp t).toKeyList = t.toKeyList:=by
  cases d <;> simp [Dir.bringUp]
@[simp] theorem toKeyList_applyChild (d:Dir) (op:BinaryTree α → BinaryTree α)
    (hop:∀ s,(op s).toKeyList = s.toKeyList) (t:BinaryTree α) :
    (applyChild d op t).toKeyList = t.toKeyList:=by
  cases t with
  | nil => rfl
  | node k l r => cases d <;> simp [applyChild,toKeyList,hop]
@[simp]
theorem toKeyList_applyChild_bringUp (d₁ d₂:Dir) (t:BinaryTree α) :
    (applyChild d₁ d₂.bringUp t).toKeyList = t.toKeyList:=
  toKeyList_applyChild _ _ (toKeyList_bringUp _) _
@[simp] theorem toKeyList_Frame_attach (c:BinaryTree α) (f:Frame α) :
    (f.attach c).toKeyList =
      (match f.dir with
        | .L => c.toKeyList ++ [f.key] ++ f.sibling.toKeyList
        | .R => f.sibling.toKeyList ++ [f.key] ++ c.toKeyList):=by
  unfold Frame.attach
  cases f.dir <;> simp [toKeyList]
lemma reassemble_toKeyList_congr {c1 c2:BinaryTree α} (path:List (Frame α))
    (h:c1.toKeyList = c2.toKeyList) :
    (reassemble c1 path).toKeyList = (reassemble c2 path).toKeyList:=by
  induction path generalizing c1 c2 with
  | nil => simp [h]
  | cons f rest ih =>
    apply ih
    simp [h]
@[simp]
theorem toKeyList_splayUp (c:BinaryTree α) (path:List (Frame α)) :
    (splayUp c path).toKeyList = (reassemble c path).toKeyList:=by
  induction c,path using splayUp_induction with
  | nil c => simp
  | single c f =>
    simp [splayUp,reassemble]
  | step c f1 f2 rest ih =>
    unfold splayUp; split_ifs <;>
      (rw [ih]; apply reassemble_toKeyList_congr; simp)
@[simp]
theorem toKeyList_splay [LinearOrder α] (t:BinaryTree α) (q:α) :
    (splay t q).toKeyList = t.toKeyList:=by
  unfold splay
  have hpres:=descend_preserves_tree t q
  match h:descend t q with
  | (.nil,[]) =>
      rw [h] at hpres
      simp at hpres
      simp [← hpres]
  | (.nil,f :: rest) =>
      rw [h] at hpres
      rw [toKeyList_splayUp,← hpres]
      simp [reassemble]
  | (.node k l r,path) =>
      rw [h] at hpres
      rw [toKeyList_splayUp,← hpres]
end ToKeyListPreservation
section BSTPreservation
private lemma IsBSTAux_iff_bounded_sorted (t:BinaryTree α) [LinearOrder α] :
    ∀ lb ub:Option α,
    IsBSTAux t lb ub ↔
      (∀ x ∈ t.toKeyList,lb.elim True (· < x)) ∧
      (∀ x ∈ t.toKeyList,ub.elim True (x < ·)) ∧
      t.toKeyList.Pairwise (· < ·):=by
  induction t with
  | nil => intro lb ub; simp
  | node k l r ihl ihr =>
    intro lb ub
    rw [IsBSTAux_node,ihl lb (some k),ihr (some k) ub]
    simp only [Option.elim,toKeyList_node,List.mem_append,List.mem_singleton]
    grind
theorem IsBST_iff_toKeyList_sorted [LinearOrder α] (t:BinaryTree α) :
    IsBST t ↔ t.toKeyList.Pairwise (· < ·):=by
  simp only [IsBST,IsBSTAux_iff_bounded_sorted t none none,Option.elim]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨fun _ _ => trivial,fun _ _ => trivial,h⟩⟩
lemma IsBST_of_toKeyList_eq [LinearOrder α] {t t':BinaryTree α}
    (h:t'.toKeyList = t.toKeyList) (hbst:IsBST t):IsBST t':=by
  rw [IsBST_iff_toKeyList_sorted] at hbst ⊢; rwa [h]
theorem IsBST_splay [LinearOrder α] (t:BinaryTree α) (q:α) (h:IsBST t) :
    IsBST (splay t q):=
  IsBST_of_toKeyList_eq (toKeyList_splay t q) h
end BSTPreservation
section RootOfContainedKey
theorem descend_contains [LinearOrder α] (t:BinaryTree α) (q:α) (h:t.BST_contains q) :
    ∃ l r,(descend t q).1 = l △[q] r:=by
  induction t with
  | nil => simp [BST_contains] at h
  | node k lt rt ihl ihr =>
    simp only [BST_contains] at h
    by_cases hlt:q < k
    · simp only [hlt,ite_true] at h
      obtain ⟨l',r',hd⟩:=ihl h
      exact ⟨l',r',by rw [descend_node_lt hlt]; exact hd⟩
    · simp only [hlt,ite_false] at h
      by_cases hgt:k < q
      · simp only [hgt,ite_true] at h
        obtain ⟨l',r',hd⟩:=ihr h
        exact ⟨l',r',by rw [descend_node_gt hgt]; exact hd⟩
      · have hqk:q = k:=le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst hqk; exact ⟨lt,rt,by rw [descend_node_eq]⟩
theorem splayUp_root_key_of_node :
    ∀ (path:List (Frame α)) (l:BinaryTree α) (k:α) (r:BinaryTree α),
      ∃ l' r',splayUp (l △[k] r) path = l' △[k] r':=by
  intro path
  induction path using List.twoStepInduction with
  | nil => intro l k r; exact ⟨l,r,rfl⟩
  | singleton f =>
    intro l k r; obtain ⟨d,kf,s⟩:=f
    cases d <;> simp [splayUp,Dir.bringUp,Frame.attach,
      rotateRight,rotateLeft]
  | cons_cons f1 f2 rest ih _ =>
    intro l k r; simp only [splayUp]
    obtain ⟨d1,k1,s1⟩:=f1; obtain ⟨d2,k2,s2⟩:=f2
    suffices ∃ l' r',(if d1 = d2 then _ else _) =
        l' △[k] r' by
      obtain ⟨l',r',heq⟩:=this; rw [heq]; exact ih l' k r'
    cases d1 <;> cases d2 <;>
      simp [Frame.attach,Dir.bringUp,applyChild,
        rotateRight,rotateLeft]
theorem splay_root_of_contains [LinearOrder α] (t:BinaryTree α) (q:α)
    (hc:t.BST_contains q):∃ l r,splay t q = l △[q] r:=by
  obtain ⟨lr,rr,hd⟩:=descend_contains t q hc
  unfold splay
  rcases hdecomp:descend t q with ⟨reached,path⟩
  rw [hdecomp] at hd
  subst hd
  exact splayUp_root_key_of_node path lr q rr
theorem splay_root_of_contains' [LinearOrder α] (t:BinaryTree α) (q:α)
    (hbst:IsBST t) (h:q ∈ t):∃ l r,splay t q = l △[q] r:=
  splay_root_of_contains t q (mem_imp_contains hbst h)
end RootOfContainedKey
end SplayTree
end
/- BEGIN source module Challenge.HelperDefinitions -/
section
variable {α β γ:Type _}
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
variable {α:Type}
namespace SplayTree
open BinaryTree
def DequeOp.sameKind {β:Type}:DequeOp α → DequeOp β → Prop
  | .pop,.pop => True
  | .push _,.push _ => True
  | .eject,.eject => True
  | .inject _,.inject _ => True
  | _,_ => False
def keyFinset [DecidableEq α]:BinaryTree α → Finset α
  | .nil => ∅
  | .node k l r => insert k (keyFinset l ∪ keyFinset r)
def leftSpine:BinaryTree α → List α
  | .nil => []
  | .node k l _ => leftSpine l ++ [k]
def rightSpine:BinaryTree α → List α
  | .nil => []
  | .node k _ r => k :: rightSpine r
def rightSpineBottomUp (t:BinaryTree α):List α:=
  (rightSpine t).reverse
def subtreeAtKey [LinearOrder α]:BinaryTree α → α → BinaryTree α
  | .nil,_ => .nil
  | t@(.node k l r),v =>
    if v < k then subtreeAtKey l v
    else if k < v then subtreeAtKey r v
    else t
def lcaBST [LinearOrder α]:BinaryTree α → α → α → Option α
  | .nil,_,_ => none
  | .node k l r,x,y =>
    if x < k ∧ y < k then lcaBST l x y
    else if k < x ∧ k < y then lcaBST r x y
    else some k
def IsLCAClosed [LinearOrder α] (t:BinaryTree α) (S:Set α):Prop:=
  ∀ x ∈ t,∀ y ∈ t,x ∈ S → y ∈ S → ∀ z,lcaBST t x y = some z → z ∈ S
noncomputable def restrictTree (t:BinaryTree α) (S:Set α):BinaryTree α:=
  open Classical in
  match t with
  | .nil => .nil
  | .node u A B =>
    if u ∈ S then .node u (restrictTree A S) (restrictTree B S)
    else if ∃ b ∈ B,b ∈ S then restrictTree B S
    else restrictTree A S
def IsRightRotEdge [LinearOrder α] (t:BinaryTree α) (x p:α):Prop:=
  ∃ A B C:BinaryTree α,p ∈ t ∧ subtreeAtKey t p = .node p (.node x A B) C
def IsLeftRotEdge [LinearOrder α] (t:BinaryTree α) (x p:α):Prop:=
  ∃ A B C:BinaryTree α,p ∈ t ∧ subtreeAtKey t p = .node p A (.node x B C)
def IsSingleRotEdge [LinearOrder α] (t:BinaryTree α) (x p:α):Prop:=
  (x < p ∧ IsRightRotEdge t x p) ∨ (p < x ∧ IsLeftRotEdge t x p)
def rotateRightEdge [LinearOrder α]:BinaryTree α → α → α → BinaryTree α
  | .nil,_,_ => .nil
  | .node k l r,x,p =>
    if p < k then .node k (rotateRightEdge l x p) r
    else if k < p then .node k l (rotateRightEdge r x p)
    else match l with
      | .node lx a b => if lx = x then .node lx a (.node k b r) else .node k l r
      | .nil => .node k l r
def rotateLeftEdge [LinearOrder α]:BinaryTree α → α → α → BinaryTree α
  | .nil,_,_ => .nil
  | .node k l r,x,p =>
    if p < k then .node k (rotateLeftEdge l x p) r
    else if k < p then .node k l (rotateLeftEdge r x p)
    else match r with
      | .node rx b c => if rx = x then .node rx (.node k l b) c else .node k l r
      | .nil => .node k l r
def rotateEdge [LinearOrder α] (t:BinaryTree α) (x p:α):BinaryTree α:=
  if x < p then rotateRightEdge t x p
  else if p < x then rotateLeftEdge t x p
  else t
def spliceMin:BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node _ .nil r => r
  | .node k l r => .node k (spliceMin l) r
def spliceMax:BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node _ l .nil => l
  | .node k l r => .node k l (spliceMax r)
def adjacentPairs:List α → List (α × α)
  | a :: b :: rest => (a,b) :: adjacentPairs rest
  | _ => []
def popCascadePairs (t:BinaryTree α):List (α × α):=
  adjacentPairs (leftSpine t).tail
def ejectCascadePairs (t:BinaryTree α):List (α × α):=
  adjacentPairs (rightSpineBottomUp t).tail
def popCascade [LinearOrder α] (t:BinaryTree α):BinaryTree α:=
  (popCascadePairs t).foldl (fun acc p => rotateRightEdge acc p.1 p.2) (spliceMin t)
def ejectCascade [LinearOrder α] (t:BinaryTree α):BinaryTree α:=
  (ejectCascadePairs t).foldl (fun acc p => rotateLeftEdge acc p.1 p.2) (spliceMax t)
def popDeletedKeys [LinearOrder α] {m:ℕ} (init:BinaryTree α)
    (ops:Fin m → DequeOp α):List α:=
  (List.finRange m).filterMap (fun i =>
    if (ops i).isPop then (dequeSeq init ops i.castSucc).minKey? else none)
def ejectDeletedKeys [LinearOrder α] {m:ℕ} (init:BinaryTree α)
    (ops:Fin m → DequeOp α):List α:=
  (List.finRange m).filterMap (fun i =>
    if (ops i).isEject then (dequeSeq init ops i.castSucc).maxKey? else none)
structure ThreeWayKeyAssignment [LinearOrder α] {m:ℕ}
    (init:BST α) (ops:Fin m → DequeOp α) where
  T0:BinaryTree ℝ
  opsR:Fin m → DequeOp ℝ
  Lm:ℝ
  Rm:ℝ
  hLmRm:Lm < Rm
  hKind:∀ i:Fin m,DequeOp.sameKind (ops i) (opsR i)
  hValidR:ValidDequeSeq T0 opsR
  hBST:∀ t:Fin (m + 1),(dequeSeq T0 opsR t).IsBST
  hShape:∀ t:Fin (m + 1),
    (dequeSeq T0 opsR t).map (fun _ => ()) = (dequeSeq init.tree ops t).map (fun _ => ())
  hCost:dequeSequenceCost T0 opsR = dequeSequenceCost init.tree ops
  everPresentKeys:Finset ℝ:=
    open Classical in
    keyFinset T0 ∪ Finset.univ.biUnion (fun i:Fin m =>
      match opsR i with
      | .push x => {x}
      | .inject x => {x}
      | _ => ∅)
  hActiveSub:∀ t:Fin (m + 1),
    (open Classical in keyFinset (dequeSeq T0 opsR t)) ⊆ everPresentKeys
  hEverCard:everPresentKeys.card + (popCount ops + ejectCount ops) = init.tree.num_nodes + m
  hSurviving :
    (open Classical in keyFinset (dequeSeq T0 opsR (Fin.last m))) =
      everPresentKeys.filter (fun x => Lm < x ∧ x < Rm)
  hPopOrder :
    let pKeys:=popDeletedKeys T0 opsR
    pKeys.Pairwise (· < ·) ∧ pKeys.length = popCount ops ∧
      (open Classical in pKeys.toFinset) = everPresentKeys.filter (· ≤ Lm)
  hEjectOrder :
    let eKeys:=ejectDeletedKeys T0 opsR
    eKeys.Pairwise (· > ·) ∧ eKeys.length = ejectCount ops ∧
      (open Classical in eKeys.toFinset) = everPresentKeys.filter (Rm ≤ ·)
noncomputable def ThreeWayKeyAssignment.VL [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops):Finset ℝ:=
  asn.everPresentKeys.filter (· ≤ asn.Lm)
noncomputable def ThreeWayKeyAssignment.VM [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops):Finset ℝ:=
  asn.everPresentKeys.filter (fun x => asn.Lm < x ∧ x < asn.Rm)
noncomputable def ThreeWayKeyAssignment.VR [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops):Finset ℝ:=
  asn.everPresentKeys.filter (asn.Rm ≤ ·)
noncomputable def ThreeWayKeyAssignment.treeAt [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (t:Fin (m + 1)):BinaryTree ℝ:=
  dequeSeq asn.T0 asn.opsR t
noncomputable def ThreeWayKeyAssignment.U [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (t:Fin (m + 1)):BinaryTree ℝ:=
  restrictTree (asn.treeAt t) {x:ℝ | x ≤ asn.Lm}
noncomputable def ThreeWayKeyAssignment.W [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (t:Fin (m + 1)):BinaryTree ℝ:=
  restrictTree (asn.treeAt t) {x:ℝ | asn.Rm ≤ x}
noncomputable def ThreeWayKeyAssignment.cPopU [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops):ℕ:=
  open Classical in
  ∑ i:Fin m,
    if (asn.opsR i).isPop then
      ((popCascadePairs (asn.treeAt i.castSucc)).filter
        (fun p => p.1 ∈ asn.VL ∧ p.2 ∈ asn.VL)).length
    else 0
noncomputable def ThreeWayKeyAssignment.cEjectW [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops):ℕ:=
  open Classical in
  ∑ i:Fin m,
    if (asn.opsR i).isEject then
      ((ejectCascadePairs (asn.treeAt i.castSucc)).filter
        (fun p => p.1 ∈ asn.VR ∧ p.2 ∈ asn.VR)).length
    else 0
noncomputable def ThreeWayKeyAssignment.ejectInducedLeftRotsOnU [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops):ℕ:=
  open Classical in
  ∑ i:Fin m,
    if (asn.opsR i).isEject then
      ((ejectCascadePairs (asn.treeAt i.castSucc)).filter
        (fun p => p.1 ∈ asn.VL ∧ p.2 ∈ asn.VL)).length
    else 0
noncomputable def ThreeWayKeyAssignment.popInducedRightRotsOnW [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops):ℕ:=
  open Classical in
  ∑ i:Fin m,
    if (asn.opsR i).isPop then
      ((popCascadePairs (asn.treeAt i.castSucc)).filter
        (fun p => p.1 ∈ asn.VR ∧ p.2 ∈ asn.VR)).length
    else 0
def rightSpineConcat:BinaryTree α → BinaryTree α → BinaryTree α
  | .nil,b => b
  | .node k l r,b => .node k l (rightSpineConcat r b)
def rotateLeftAtRightSpine1:BinaryTree α → ℕ → BinaryTree α
  | _,0 => .nil
  | t,1 => BinaryTree.rotateLeft t
  | .nil,_ + 2 => .nil
  | .node k l r,d + 2 => .node k l (rotateLeftAtRightSpine1 r (d + 1))
inductive OneSidedOp where
  | push (w:ℕ):OneSidedOp
  | pop (s:ℕ):OneSidedOp
  | rightSpineLeftRot (d:ℕ):OneSidedOp
  deriving DecidableEq,Repr
def OneSidedOp.Valid (P:ℕ) (t:BinaryTree ℕ):OneSidedOp → Prop
  | .push w => 1 ≤ w ∧ w ≤ P ∧ ∀ k ∈ t,w < k
  | .pop s => t ≠ .nil ∧ t.minKey? = some s
  | .rightSpineLeftRot d => 1 ≤ d ∧ d + 1 ≤ (rightSpine t).length
def OneSidedOp.step (t:BinaryTree ℕ):OneSidedOp → BinaryTree ℕ
  | .push w => SplayTree.push t w
  | .pop _ => popCascade t
  | .rightSpineLeftRot d => rotateLeftAtRightSpine1 t d
def OneSidedOp.cascadeRots (t:BinaryTree ℕ):OneSidedOp → ℕ
  | .pop _ => (popCascadePairs t).length
  | _ => 0
def ValidOneSidedOps (P:ℕ):BinaryTree ℕ → List OneSidedOp → Prop
  | _,[] => True
  | t,op :: rest => op.Valid P t ∧ ValidOneSidedOps P (op.step t) rest
def oneSidedCascadeCost:BinaryTree ℕ → List OneSidedOp → ℕ
  | _,[] => 0
  | t,op :: rest => op.cascadeRots t + oneSidedCascadeCost (op.step t) rest
end SplayTree
end
/- BEGIN source module Solution.TreeFacts -/
section
variable {α β γ:Type _}
namespace SplayDeque.Direct
variable {α:Type}
inductive ForallTree (p:α → Prop):BinaryTree α → Prop
  | left:ForallTree p .nil
  | node (l:BinaryTree α) (key:α) (r:BinaryTree α) :
      ForallTree p l → p key → ForallTree p r →
      ForallTree p (.node key l r)
theorem forallTree_iff (p:α → Prop) (t:BinaryTree α) :
    ForallTree p t ↔ ∀ k ∈ t,p k:=by
  induction t with
  | nil =>
    constructor
    · simp
    · intro _; exact .left
  | node k l r ihl ihr =>
    constructor
    · intro h x hx
      cases h with
      | node _ _ _ hl hk hr =>
        rcases BinaryTree.mem_node_iff.mp hx with h | h | h
        · simpa [h] using hk
        · exact ihl.mp hl x h
        · exact ihr.mp hr x h
    · intro h
      exact .node l k r (ihl.mpr (fun x hx => h x (.left hx)))
        (h k .here) (ihr.mpr (fun x hx => h x (.right hx)))
theorem isBSTAux_of_mem_bounds [LinearOrder α] {t:BinaryTree α}
    (h:t.IsBST) (lb ub:Option α)
    (hlo:∀ x ∈ t,lb.elim True (· < x))
    (hhi:∀ x ∈ t,ub.elim True (x < ·)) :
    t.IsBSTAux lb ub:=by
  induction t generalizing lb ub with
  | nil => exact .nil lb ub
  | node k l r ihl ihr =>
    refine .node (hlo k .here) (hhi k .here) ?_ ?_
    · exact ihl (BinaryTree.IsBST_left_of_IsBST h) lb (some k)
        (fun x hx => hlo x (.left hx))
        (fun _ hx => BinaryTree.lt_of_IsBST_left l k r h hx)
    · exact ihr (BinaryTree.IsBST_right_of_IsBST h) (some k) ub
        (fun _ hx => BinaryTree.gt_of_IsBST_right l k r h hx)
        (fun x hx => hhi x (.right hx))
theorem isBSTNil [LinearOrder α]:(BinaryTree.nil:BinaryTree α).IsBST:=
  .nil none none
theorem isBSTNode [LinearOrder α] (key:α) (l r:BinaryTree α)
    (hlt:ForallTree (· < key) l) (hgt:ForallTree (key < ·) r)
    (hl:l.IsBST) (hr:r.IsBST):(BinaryTree.node key l r).IsBST:=by
  refine BinaryTree.IsBSTAux.node trivial trivial ?_ ?_
  · exact isBSTAux_of_mem_bounds hl none (some key) (by simp)
      ((forallTree_iff _ _).mp hlt)
  · exact isBSTAux_of_mem_bounds hr (some key) none
      ((forallTree_iff _ _).mp hgt) (by simp)
theorem isBSTNode_iff [LinearOrder α] (key:α) (l r:BinaryTree α) :
    (BinaryTree.node key l r).IsBST ↔
      ForallTree (· < key) l ∧ ForallTree (key < ·) r ∧ l.IsBST ∧ r.IsBST:=by
  constructor
  · intro h
    exact ⟨(forallTree_iff _ _).mpr (fun _ hx => BinaryTree.lt_of_IsBST_left l key r h hx),
      (forallTree_iff _ _).mpr (fun _ hx => BinaryTree.gt_of_IsBST_right l key r h hx),
      BinaryTree.IsBST_left_of_IsBST h,BinaryTree.IsBST_right_of_IsBST h⟩
  · rintro ⟨hlt,hgt,hl,hr⟩
    exact isBSTNode key l r hlt hgt hl hr
end SplayDeque.Direct
namespace BinaryTree.IsBST
variable {α:Type} [LinearOrder α]
end BinaryTree.IsBST
end
/- BEGIN source module Solution.EmptyingMod1 -/
section
variable {α β γ:Type _}
namespace Solution.EmptyingMod1
open SplayTree
namespace SpineFoldInternal
open SplayTree BinaryTree
end SpineFoldInternal
namespace EmptyingSimInternal
open SplayTree BinaryTree
theorem mem_keyFinset_iff {α:Type} [DecidableEq α] (t:BinaryTree α) (x:α) :
    x ∈ keyFinset t ↔ x ∈ t:=by
  induction t with
  | nil => simp [keyFinset]
  | node k l r ihl ihr =>
    simp [keyFinset,ihl,ihr,BinaryTree.mem_node_iff]
theorem toKeyList_toFinset_eq_keyFinset {α:Type} [DecidableEq α] (t:BinaryTree α) :
    t.toKeyList.toFinset = keyFinset t:=by
  ext x
  simp [mem_keyFinset_iff,BinaryTree.mem_iff_mem_toKeyList]
theorem nodup_toKeyList_of_isBST {α:Type} [LinearOrder α] {t:BinaryTree α} (ht:t.IsBST) :
    t.toKeyList.Nodup:=by
  have h:=(SplayTree.IsBST_iff_toKeyList_sorted t).mp ht
  exact h.imp (fun hab => ne_of_lt hab)
theorem card_keyFinset_of_isBST {α:Type} [LinearOrder α] [DecidableEq α]
    {t:BinaryTree α} (ht:t.IsBST) :
    (keyFinset t).card = t.num_nodes:=by
  rw [← toKeyList_toFinset_eq_keyFinset,List.toFinset_card_of_nodup (nodup_toKeyList_of_isBST ht),
    BinaryTree.num_nodes_eq_length_toKeyList]
theorem num_nodes_map {α β:Type} (f:α → β) (t:BinaryTree α) :
    (t.map f).num_nodes = t.num_nodes:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr =>
    show 1 + (l.map f).num_nodes + (r.map f).num_nodes = 1 + l.num_nodes + r.num_nodes
    omega
theorem minKey_eq_head_toKeyList {α:Type} (t:BinaryTree α) :
    t.minKey? = t.toKeyList.head?:=by
  induction t with
  | nil => rfl
  | node k l r ihl _ =>
    simp only [BinaryTree.minKey?,BinaryTree.toKeyList_node,ihl]
    cases l.toKeyList <;> rfl
theorem maxKey_eq_getLast_toKeyList {α:Type} (t:BinaryTree α) :
    t.maxKey? = t.toKeyList.getLast?:=by
  induction t with
  | nil => rfl
  | node k l r _ ihr =>
    cases r with
    | nil =>
      simp [BinaryTree.maxKey?,BinaryTree.toKeyList_node]
    | node rk rl rr =>
      have hr_ne:(BinaryTree.node rk rl rr).toKeyList ≠ []:=by
        simp [BinaryTree.toKeyList_node]
      have hmax_some:∃ m,(BinaryTree.node rk rl rr).maxKey? = some m:=by
        rw [ihr]
        exact Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp hr_ne)
      obtain ⟨m,hm⟩:=hmax_some
      have h_eq:(BinaryTree.node k l (.node rk rl rr)).maxKey? = some m:=by
        show (match (BinaryTree.node rk rl rr).maxKey? with
              | none => some k
              | some x => some x) = some m
        rw [hm]
      rw [h_eq,BinaryTree.toKeyList_node,List.append_assoc,
        List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_append_of_ne_nil _ hr_ne,← ihr,hm]
theorem minKey_eq_none_iff {α:Type} (t:BinaryTree α) :
    t.minKey? = none ↔ t = .nil:=by
  rw [minKey_eq_head_toKeyList]
  cases h:t.toKeyList with
  | nil =>
    simp [BinaryTree.eq_nil_of_toKeyList_eq_nil h]
  | cons a as =>
    simp only [List.head?_cons,reduceCtorEq,false_iff]
    rintro rfl
    simp at h
theorem maxKey_eq_none_iff {α:Type} (t:BinaryTree α) :
    t.maxKey? = none ↔ t = .nil:=by
  rw [maxKey_eq_getLast_toKeyList]
  cases h:t.toKeyList with
  | nil =>
    simp [BinaryTree.eq_nil_of_toKeyList_eq_nil h]
  | cons a as =>
    have hne:t.toKeyList ≠ []:=by simp [h]
    rw [← h]
    simp only [List.getLast?_eq_none_iff,hne,false_iff]
    rintro rfl
    simp at hne
theorem exists_minKey_of_ne_nil {α:Type} {t:BinaryTree α} (ht:t ≠ .nil) :
    ∃ x,t.minKey? = some x:=by
  cases hm:t.minKey? with
  | none => exact absurd ((minKey_eq_none_iff t).mp hm) ht
  | some x => exact ⟨x,rfl⟩
theorem exists_maxKey_of_ne_nil {α:Type} {t:BinaryTree α} (ht:t ≠ .nil) :
    ∃ x,t.maxKey? = some x:=by
  cases hm:t.maxKey? with
  | none => exact absurd ((maxKey_eq_none_iff t).mp hm) ht
  | some x => exact ⟨x,rfl⟩
theorem mem_of_minKey {α:Type} {t:BinaryTree α} {x:α} (h:t.minKey? = some x) :
    x ∈ t:=by
  rw [BinaryTree.mem_iff_mem_toKeyList]
  rw [minKey_eq_head_toKeyList] at h
  exact List.mem_of_head? h
theorem mem_of_maxKey {α:Type} {t:BinaryTree α} {x:α} (h:t.maxKey? = some x) :
    x ∈ t:=by
  rw [BinaryTree.mem_iff_mem_toKeyList]
  rw [maxKey_eq_getLast_toKeyList] at h
  exact List.mem_of_getLast? h
theorem minKey_le_of_mem {α:Type} [LinearOrder α] {t:BinaryTree α} (ht:t.IsBST)
    {m x:α} (hmin:t.minKey? = some m) (hx:x ∈ t):m ≤ x:=by
  rw [minKey_eq_head_toKeyList] at hmin
  rw [BinaryTree.mem_iff_mem_toKeyList] at hx
  have hsort:=(SplayTree.IsBST_iff_toKeyList_sorted t).mp ht
  cases hlist:t.toKeyList with
  | nil => simp [hlist] at hmin
  | cons a rest =>
    simp only [hlist,List.head?_cons,Option.some.injEq] at hmin
    subst hmin
    rw [hlist] at hsort hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hsort).1 x hrest)
theorem le_maxKey_of_mem {α:Type} [LinearOrder α] {t:BinaryTree α} (ht:t.IsBST)
    {m x:α} (hmax:t.maxKey? = some m) (hx:x ∈ t):x ≤ m:=by
  rw [maxKey_eq_getLast_toKeyList] at hmax
  rw [BinaryTree.mem_iff_mem_toKeyList] at hx
  have hsort:=(SplayTree.IsBST_iff_toKeyList_sorted t).mp ht
  have hrev:t.toKeyList.reverse.Pairwise (· > ·):=List.Pairwise.reverse hsort
  have hhead:t.toKeyList.reverse.head? = some m:=by
    rwa [List.head?_reverse]
  have hxrev:x ∈ t.toKeyList.reverse:=List.mem_reverse.mpr hx
  cases hlist:t.toKeyList.reverse with
  | nil => simp [hlist] at hhead
  | cons a rest =>
    simp only [hlist,List.head?_cons,Option.some.injEq] at hhead
    subst hhead
    rw [hlist] at hrev hxrev
    rcases List.mem_cons.mp hxrev with rfl | hrest
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hrev).1 x hrest)
theorem mem_splay_pop_iff {α:Type} [LinearOrder α] {t:BinaryTree α} (ht:t.IsBST)
    {q:α} (hmin:t.minKey? = some q) (x:α) :
    x ∈ SplayTree.pop t ↔ x ∈ t ∧ x ≠ q:=by
  have hq_mem:q ∈ t:=mem_of_minKey hmin
  obtain ⟨lr,rr,hsplay⟩:=SplayTree.splay_root_of_contains' t q ht hq_mem
  have hs_bst:(splay t q).IsBST:=SplayTree.IsBST_splay t q ht
  have hs_keys:(splay t q).toKeyList = t.toKeyList:=SplayTree.toKeyList_splay t q
  rw [hsplay] at hs_bst hs_keys
  have hlr_nil:lr = .nil:=by
    cases lr with
    | nil => rfl
    | node lk ll lr' =>
      have hlt:lk < q:=BinaryTree.lt_of_IsBST_left _ q rr hs_bst .here
      have hlk_mem:lk ∈ t:=by
        rw [BinaryTree.mem_iff_mem_toKeyList,← hs_keys]
        simp [BinaryTree.toKeyList_node]
      exact absurd (minKey_le_of_mem ht hmin hlk_mem) (not_le.mpr hlt)
  subst hlr_nil
  have hpop:SplayTree.pop t = rr:=by
    simp [SplayTree.pop,hmin,hsplay]
  rw [hpop,BinaryTree.mem_iff_mem_toKeyList,BinaryTree.mem_iff_mem_toKeyList]
  have hlist:q :: rr.toKeyList = t.toKeyList:=by
    simpa [BinaryTree.toKeyList_node] using hs_keys
  have hnodup:(q :: rr.toKeyList).Nodup:=by
    rw [hlist]; exact nodup_toKeyList_of_isBST ht
  rw [← hlist]
  have hq_not_rr:q ∉ rr.toKeyList:=(List.nodup_cons.mp hnodup).1
  simp only [List.mem_cons]
  constructor
  · intro hx
    exact ⟨Or.inr hx,fun heq => hq_not_rr (heq ▸ hx)⟩
  · rintro ⟨rfl | hx,hne⟩
    · exact absurd rfl hne
    · exact hx
theorem mem_splay_eject_iff {α:Type} [LinearOrder α] {t:BinaryTree α} (ht:t.IsBST)
    {q:α} (hmax:t.maxKey? = some q) (x:α) :
    x ∈ SplayTree.eject t ↔ x ∈ t ∧ x ≠ q:=by
  have hq_mem:q ∈ t:=mem_of_maxKey hmax
  obtain ⟨lr,rr,hsplay⟩:=SplayTree.splay_root_of_contains' t q ht hq_mem
  have hs_bst:(splay t q).IsBST:=SplayTree.IsBST_splay t q ht
  have hs_keys:(splay t q).toKeyList = t.toKeyList:=SplayTree.toKeyList_splay t q
  rw [hsplay] at hs_bst hs_keys
  have hrr_nil:rr = .nil:=by
    cases rr with
    | nil => rfl
    | node rk rl rr' =>
      have hgt:q < rk:=BinaryTree.gt_of_IsBST_right lr q _ hs_bst .here
      have hrk_mem:rk ∈ t:=by
        rw [BinaryTree.mem_iff_mem_toKeyList,← hs_keys]
        simp [BinaryTree.toKeyList_node]
      exact absurd (le_maxKey_of_mem ht hmax hrk_mem) (not_le.mpr hgt)
  subst hrr_nil
  have hej:SplayTree.eject t = lr:=by
    simp [SplayTree.eject,hmax,hsplay]
  rw [hej,BinaryTree.mem_iff_mem_toKeyList,BinaryTree.mem_iff_mem_toKeyList]
  have hlist:lr.toKeyList ++ [q] = t.toKeyList:=by
    simpa [BinaryTree.toKeyList_node] using hs_keys
  have hnodup:(lr.toKeyList ++ [q]).Nodup:=by
    rw [hlist]; exact nodup_toKeyList_of_isBST ht
  rw [← hlist]
  have hq_not_lr:q ∉ lr.toKeyList:=by
    intro hmem
    have:=(List.nodup_append.mp hnodup).2.2 q hmem q (List.mem_singleton_self q)
    exact this rfl
  simp only [List.mem_append,List.mem_singleton]
  constructor
  · intro hx
    exact ⟨Or.inl hx,fun heq => hq_not_lr (heq ▸ hx)⟩
  · rintro ⟨hx | rfl,hne⟩
    · exact hx
    · exact absurd rfl hne
theorem toKeyList_rotateRightEdge {α:Type} [LinearOrder α]
    (t:BinaryTree α) (x p:α) :
    (rotateRightEdge t x p).toKeyList = t.toKeyList:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr =>
    simp only [rotateRightEdge]
    split_ifs with h1 h2
    · simp [ihl]
    · simp [ihr]
    · cases l with
      | nil => rfl
      | node lx a b =>
        dsimp only
        split_ifs
        · simp [BinaryTree.toKeyList_node,List.append_assoc]
        · rfl
theorem isBST_rotateRightEdge {α:Type} [LinearOrder α]
    {t:BinaryTree α} (ht:t.IsBST) (x p:α) :
    (rotateRightEdge t x p).IsBST:=
  SplayTree.IsBST_of_toKeyList_eq (toKeyList_rotateRightEdge t x p) ht
theorem toKeyList_spliceMin_sub {α:Type} (t:BinaryTree α) :
    ∀ x ∈ (spliceMin t).toKeyList,x ∈ t.toKeyList:=by
  induction t with
  | nil => intro x hx; cases hx
  | node k l r ihl _ =>
    cases l with
    | nil =>
      intro x hx
      simp [spliceMin,BinaryTree.toKeyList_node] at hx ⊢
      exact Or.inr hx
    | node lk ll lr =>
      intro x hx
      have hsp:spliceMin (.node k (.node lk ll lr) r) =
          .node k (spliceMin (.node lk ll lr)) r:=rfl
      rw [hsp,BinaryTree.toKeyList_node] at hx
      rw [← BinaryTree.mem_iff_mem_toKeyList]
      simp only [List.mem_append,List.mem_singleton] at hx
      rcases hx with (hxl | rfl) | hxr
      · exact .left (BinaryTree.mem_iff_mem_toKeyList.mpr (ihl x hxl))
      · exact .here
      · exact .right (BinaryTree.mem_iff_mem_toKeyList.mpr hxr)
theorem isBST_spliceMin {α:Type} [LinearOrder α] {t:BinaryTree α} (ht:t.IsBST) :
    (spliceMin t).IsBST:=by
  induction t with
  | nil => exact ht
  | node k l r ihl _ =>
    obtain ⟨hlt,hgt,hl,hr⟩:=(SplayDeque.Direct.isBSTNode_iff k l r).mp ht
    cases l with
    | nil => exact hr
    | node lk ll lr =>
      have hsp:spliceMin (.node k (.node lk ll lr) r) =
          .node k (spliceMin (.node lk ll lr)) r:=rfl
      rw [hsp]
      refine SplayDeque.Direct.isBSTNode k _ r ?_ hgt (ihl hl) hr
      rw [SplayDeque.Direct.forallTree_iff] at hlt ⊢
      intro x hx
      apply hlt x
      rw [BinaryTree.mem_iff_mem_toKeyList] at hx ⊢
      exact toKeyList_spliceMin_sub _ x hx
theorem toKeyList_spliceMax_sub {α:Type} (t:BinaryTree α) :
    ∀ x ∈ (spliceMax t).toKeyList,x ∈ t.toKeyList:=by
  induction t with
  | nil => intro x hx; cases hx
  | node k l r _ ihr =>
    cases r with
    | nil =>
      intro x hx
      simp [spliceMax,BinaryTree.toKeyList_node] at hx ⊢
      exact Or.inl hx
    | node rk rl rr =>
      intro x hx
      have hsp:spliceMax (.node k l (.node rk rl rr)) =
          .node k l (spliceMax (.node rk rl rr)):=rfl
      rw [hsp,BinaryTree.toKeyList_node] at hx
      rw [← BinaryTree.mem_iff_mem_toKeyList]
      simp only [List.mem_append,List.mem_singleton] at hx
      rcases hx with (hxl | rfl) | hxr
      · exact .left (BinaryTree.mem_iff_mem_toKeyList.mpr hxl)
      · exact .here
      · exact .right (BinaryTree.mem_iff_mem_toKeyList.mpr (ihr x hxr))
theorem isBST_spliceMax {α:Type} [LinearOrder α] {t:BinaryTree α} (ht:t.IsBST) :
    (spliceMax t).IsBST:=by
  induction t with
  | nil => exact ht
  | node k l r _ ihr =>
    obtain ⟨hlt,hgt,hl,hr⟩:=(SplayDeque.Direct.isBSTNode_iff k l r).mp ht
    cases r with
    | nil => exact hl
    | node rk rl rr =>
      have hsp:spliceMax (.node k l (.node rk rl rr)) =
          .node k l (spliceMax (.node rk rl rr)):=rfl
      rw [hsp]
      refine SplayDeque.Direct.isBSTNode k l _ hlt ?_ hl (ihr hr)
      rw [SplayDeque.Direct.forallTree_iff] at hgt ⊢
      intro x hx
      apply hgt x
      rw [BinaryTree.mem_iff_mem_toKeyList] at hx ⊢
      exact toKeyList_spliceMax_sub _ x hx
theorem restrictTree_eq_self_of_forall {α:Type} (t:BinaryTree α) (S:Set α)
    (h:∀ x ∈ t,x ∈ S):restrictTree t S = t:=by
  induction t with
  | nil => simp [restrictTree]
  | node u A B ihA ihB =>
    have hu:u ∈ S:=h u .here
    have hA:∀ x ∈ A,x ∈ S:=fun x hx => h x (.left hx)
    have hB:∀ x ∈ B,x ∈ S:=fun x hx => h x (.right hx)
    simp [restrictTree,hu,ihA hA,ihB hB]
noncomputable abbrev projL {α:Type} [LinearOrder α] (L:α) (t:BinaryTree α):BinaryTree α:=
  restrictTree t {x:α | x ≤ L}
@[simp] theorem projL_nil {α:Type} [LinearOrder α] (L:α) :
    projL L (.nil:BinaryTree α) = .nil:=by
  simp [projL,restrictTree]
theorem projL_node_le {α:Type} [LinearOrder α] (L u:α) (A B:BinaryTree α)
    (ht:(BinaryTree.node u A B).IsBST) (hu:u ≤ L) :
    projL L (.node u A B) = .node u A (projL L B):=by
  have hA:∀ x ∈ A,x ∈ {x:α | x ≤ L}:=fun x hx =>
    le_trans (le_of_lt (BinaryTree.lt_of_IsBST_left A u B ht hx)) hu
  simp [projL,restrictTree,hu,restrictTree_eq_self_of_forall A _ hA]
theorem projL_node_gt {α:Type} [LinearOrder α] (L u:α) (A B:BinaryTree α)
    (ht:(BinaryTree.node u A B).IsBST) (hu:L < u) :
    projL L (.node u A B) = projL L A:=by
  have hnotu:¬ (u ≤ L):=not_le.mpr hu
  have hnotB:¬ (∃ b ∈ B,b ≤ L):=by
    rintro ⟨b,hb,hbL⟩
    exact absurd (lt_trans hu (BinaryTree.gt_of_IsBST_right A u B ht hb)) (not_lt.mpr hbL)
  simp [projL,restrictTree,hnotu,hnotB]
theorem toKeyList_projL {α:Type} [LinearOrder α] (L:α) :
    ∀ {t:BinaryTree α},t.IsBST →
      (projL L t).toKeyList = (open Classical in t.toKeyList.filter (fun x => decide (x ≤ L)))
  | .nil,_ => by simp
  | .node u A B,ht => by
    have hA_bst:=BinaryTree.IsBST_left_of_IsBST ht
    have hB_bst:=BinaryTree.IsBST_right_of_IsBST ht
    by_cases hu:u ≤ L
    · rw [projL_node_le L u A B ht hu,BinaryTree.toKeyList_node,BinaryTree.toKeyList_node,
        toKeyList_projL L hB_bst]
      have hA_all:(open Classical in A.toKeyList.filter (fun x => decide (x ≤ L))) =
          A.toKeyList:=by
        open Classical in
        rw [List.filter_eq_self]
        intro x hx
        rw [← BinaryTree.mem_iff_mem_toKeyList] at hx
        simp [le_trans (le_of_lt (BinaryTree.lt_of_IsBST_left A u B ht hx)) hu]
      open Classical in
      simp [List.filter_append,hu,hA_all]
    · have hgt:L < u:=lt_of_not_ge hu
      rw [projL_node_gt L u A B ht hgt,BinaryTree.toKeyList_node,toKeyList_projL L hA_bst]
      have hB_none:(open Classical in B.toKeyList.filter (fun x => decide (x ≤ L))) = []:=by
        open Classical in
        rw [List.filter_eq_nil_iff]
        intro x hx
        rw [← BinaryTree.mem_iff_mem_toKeyList] at hx
        simp [not_le.mpr (lt_trans hgt (BinaryTree.gt_of_IsBST_right A u B ht hx))]
      open Classical in
      simp [List.filter_append,hu,hB_none]
theorem isBST_projL {α:Type} [LinearOrder α] (L:α) {t:BinaryTree α} (ht:t.IsBST) :
    (projL L t).IsBST:=by
  rw [SplayTree.IsBST_iff_toKeyList_sorted,toKeyList_projL L ht]
  open Classical in
  exact List.Pairwise.filter _ ((SplayTree.IsBST_iff_toKeyList_sorted t).mp ht)
theorem mem_projL_iff {α:Type} [LinearOrder α] (L:α) {t:BinaryTree α} (ht:t.IsBST)
    (x:α):x ∈ projL L t ↔ x ∈ t ∧ x ≤ L:=by
  open Classical in
  rw [BinaryTree.mem_iff_mem_toKeyList,toKeyList_projL L ht,List.mem_filter,
    ← BinaryTree.mem_iff_mem_toKeyList,decide_eq_true_eq]
theorem mem_leftSpine {α:Type} {t:BinaryTree α} {x:α} (hx:x ∈ leftSpine t):x ∈ t:=by
  induction t with
  | nil => simp [leftSpine] at hx
  | node k l r ihl _ =>
    simp only [leftSpine,List.mem_append,List.mem_singleton] at hx
    rcases hx with hl | rfl
    · exact .left (ihl hl)
    · exact .here
theorem leftSpine_projL {α:Type} [LinearOrder α] (L:α) :
    ∀ {t:BinaryTree α},t.IsBST →
      leftSpine (projL L t) = (open Classical in (leftSpine t).filter (fun x => decide (x ≤ L)))
  | .nil,_ => by simp [leftSpine]
  | .node u A B,ht => by
    have hA_bst:=BinaryTree.IsBST_left_of_IsBST ht
    by_cases hu:u ≤ L
    · rw [projL_node_le L u A B ht hu]
      have hA_all:(open Classical in (leftSpine A).filter (fun x => decide (x ≤ L))) =
          leftSpine A:=by
        open Classical in
        rw [List.filter_eq_self]
        intro x hx
        simp [le_trans (le_of_lt (BinaryTree.lt_of_IsBST_left A u B ht (mem_leftSpine hx))) hu]
      open Classical in
      simp [leftSpine,List.filter_append,hu,hA_all]
    · have hgt:L < u:=lt_of_not_ge hu
      rw [projL_node_gt L u A B ht hgt,leftSpine_projL L hA_bst]
      open Classical in
      simp [leftSpine,List.filter_append,hu]
theorem pairwise_leftSpine {α:Type} [LinearOrder α] {t:BinaryTree α} (ht:t.IsBST) :
    (leftSpine t).Pairwise (· < ·):=by
  induction t with
  | nil => simp [leftSpine]
  | node k l r ihl _ =>
    rw [leftSpine,List.pairwise_append]
    refine ⟨ihl (BinaryTree.IsBST_left_of_IsBST ht),List.pairwise_singleton _ _,?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    rw [hb]
    exact BinaryTree.lt_of_IsBST_left l k r ht (mem_leftSpine ha)
theorem projL_spliceMin {α:Type} [LinearOrder α] (L:α) :
    ∀ {t:BinaryTree α} {xMin:α},t.IsBST → t.minKey? = some xMin → xMin ≤ L →
      projL L (spliceMin t) = spliceMin (projL L t)
  | .nil,_,_,hmin,_ => by simp [BinaryTree.minKey?] at hmin
  | .node u .nil B,xMin,ht,hmin,hxL => by
    simp only [BinaryTree.minKey?,Option.some.injEq] at hmin
    subst hmin
    rw [projL_node_le L u .nil B ht hxL]
    rfl
  | .node u (.node lk ll lr) B,xMin,ht,hmin,hxL => by
    have hL_bst:=BinaryTree.IsBST_left_of_IsBST ht
    have hsp_bst:=isBST_spliceMin ht
    obtain ⟨m',hm'⟩:=exists_minKey_of_ne_nil (t:=BinaryTree.node lk ll lr) (by simp)
    have hmin_eq:(BinaryTree.node u (.node lk ll lr) B).minKey? = some m':=by
      show (match (BinaryTree.node lk ll lr).minKey? with
            | none => some u | some x => some x) = some m'
      rw [hm']
    rw [hmin_eq,Option.some.injEq] at hmin
    subst m'
    have hx_memL:xMin ∈ BinaryTree.node lk ll lr:=mem_of_minKey hm'
    have hx_mem_proj:xMin ∈ projL L (.node lk ll lr):=
      (mem_projL_iff L hL_bst xMin).mpr ⟨hx_memL,hxL⟩
    have hproj_ne:projL L (.node lk ll lr) ≠ .nil:=BinaryTree.ne_nil_of_mem xMin hx_mem_proj
    have hsp_eq:spliceMin (.node u (.node lk ll lr) B) =
        .node u (spliceMin (.node lk ll lr)) B:=rfl
    rw [hsp_eq] at hsp_bst ⊢
    by_cases hu:u ≤ L
    · rw [projL_node_le L u _ B hsp_bst hu,projL_node_le L u _ B ht hu]
      cases hproj:projL L (.node lk ll lr) with
      | nil => exact absurd hproj hproj_ne
      | node pk pl pr =>
        have hproj_self:projL L (.node lk ll lr) = .node lk ll lr:=by
          apply restrictTree_eq_self_of_forall
          intro y hy
          exact le_trans (le_of_lt (BinaryTree.lt_of_IsBST_left _ u B ht hy)) hu
        rw [hproj_self] at hproj
        cases hproj
        rfl
    · have hgt:L < u:=lt_of_not_ge hu
      rw [projL_node_gt L u _ B hsp_bst hgt,projL_node_gt L u _ B ht hgt,
        projL_spliceMin L hL_bst hm' hxL]
theorem projL_spliceMax_of_gt {α:Type} [LinearOrder α] (L:α) :
    ∀ {t:BinaryTree α} {xMax:α},t.IsBST → t.maxKey? = some xMax → L < xMax →
      projL L (spliceMax t) = projL L t
  | .nil,_,_,hmax,_ => by simp [BinaryTree.maxKey?] at hmax
  | .node u A .nil,xMax,ht,hmax,hxL => by
    simp only [BinaryTree.maxKey?,Option.some.injEq] at hmax
    subst hmax
    rw [projL_node_gt L u A .nil ht hxL]
    rfl
  | .node u A (.node rk rl rr),xMax,ht,hmax,hxL => by
    have hR_bst:=BinaryTree.IsBST_right_of_IsBST ht
    have hsp_bst:=isBST_spliceMax ht
    obtain ⟨m',hm'⟩:=exists_maxKey_of_ne_nil (t:=BinaryTree.node rk rl rr) (by simp)
    have hmax_eq:(BinaryTree.node u A (.node rk rl rr)).maxKey? = some m':=by
      show (match (BinaryTree.node rk rl rr).maxKey? with
            | none => some u | some x => some x) = some m'
      rw [hm']
    rw [hmax_eq,Option.some.injEq] at hmax
    subst m'
    have hsp_eq:spliceMax (.node u A (.node rk rl rr)) =
        .node u A (spliceMax (.node rk rl rr)):=rfl
    rw [hsp_eq] at hsp_bst ⊢
    by_cases hu:u ≤ L
    · rw [projL_node_le L u A _ hsp_bst hu,projL_node_le L u A _ ht hu,
        projL_spliceMax_of_gt L hR_bst hm' hxL]
    · have hgt:L < u:=lt_of_not_ge hu
      rw [projL_node_gt L u A _ hsp_bst hgt,projL_node_gt L u A _ ht hgt]
theorem projL_rotateRightEdge {α:Type} [LinearOrder α] (L:α) :
    ∀ {t:BinaryTree α},t.IsBST → ∀ {x p:α},x < p →
      projL L (rotateRightEdge t x p) =
        if p ≤ L then rotateRightEdge (projL L t) x p else projL L t
  | .nil,_,x,p,_ => by
    split_ifs <;> simp [rotateRightEdge]
  | .node k l r,ht,x,p,hxp => by
    have hl_bst:=BinaryTree.IsBST_left_of_IsBST ht
    have hr_bst:=BinaryTree.IsBST_right_of_IsBST ht
    have hrot_bst:=isBST_rotateRightEdge ht x p
    by_cases hpk:p < k
    · have hrot_eq:rotateRightEdge (.node k l r) x p = .node k (rotateRightEdge l x p) r:=by
        simp [rotateRightEdge,hpk]
      rw [hrot_eq] at hrot_bst ⊢
      by_cases hkL:k ≤ L
      · have hpL:p ≤ L:=le_trans (le_of_lt hpk) hkL
        simp only [hpL,↓reduceIte]
        rw [projL_node_le L k _ r hrot_bst hkL,projL_node_le L k l r ht hkL]
        simp [rotateRightEdge,hpk]
      · have hgt:L < k:=lt_of_not_ge hkL
        rw [projL_node_gt L k _ r hrot_bst hgt,projL_node_gt L k l r ht hgt]
        exact projL_rotateRightEdge L hl_bst hxp
    · by_cases hkp:k < p
      · have hrot_eq:rotateRightEdge (.node k l r) x p = .node k l (rotateRightEdge r x p):=by
          simp [rotateRightEdge,hpk,hkp]
        rw [hrot_eq] at hrot_bst ⊢
        by_cases hkL:k ≤ L
        · rw [projL_node_le L k l _ hrot_bst hkL,projL_node_le L k l r ht hkL,
            projL_rotateRightEdge L hr_bst hxp]
          split_ifs with hpL
          · simp [rotateRightEdge,hpk,hkp]
          · rfl
        · have hgt:L < k:=lt_of_not_ge hkL
          have hp_gt:¬ (p ≤ L):=not_le.mpr (lt_trans hgt hkp)
          simp only [hp_gt,↓reduceIte]
          rw [projL_node_gt L k l _ hrot_bst hgt,projL_node_gt L k l r ht hgt]
      · have hpk_eq:p = k:=le_antisymm (not_lt.mp hkp) (not_lt.mp hpk)
        subst hpk_eq
        cases l with
        | nil =>
          have hrot_eq:rotateRightEdge (.node p .nil r) x p = .node p .nil r:=by
            simp [rotateRightEdge]
          rw [hrot_eq]
          split_ifs with hpL
          · rw [projL_node_le L p .nil r ht hpL]
            simp [rotateRightEdge]
          · rfl
        | node lx a b =>
          by_cases hlx:lx = x
          · subst hlx
            have hrot_eq:rotateRightEdge (.node p (.node lx a b) r) lx p =
                .node lx a (.node p b r):=by
              simp [rotateRightEdge]
            rw [hrot_eq] at hrot_bst ⊢
            have hx_bst:=hl_bst
            have hpr_bst:(BinaryTree.node p b r).IsBST:=
              BinaryTree.IsBST_right_of_IsBST hrot_bst
            by_cases hpL:p ≤ L
            · have hxL:lx ≤ L:=le_trans (le_of_lt hxp) hpL
              simp only [hpL,↓reduceIte]
              rw [projL_node_le L lx a _ hrot_bst hxL,
                projL_node_le L p b r hpr_bst hpL,
                projL_node_le L p (.node lx a b) r ht hpL]
              simp [rotateRightEdge]
            · simp only [hpL,↓reduceIte]
              have hp_gt:L < p:=lt_of_not_ge hpL
              by_cases hxL:lx ≤ L
              · rw [projL_node_le L lx a _ hrot_bst hxL,
                  projL_node_gt L p b r hpr_bst hp_gt,
                  projL_node_gt L p (.node lx a b) r ht hp_gt,
                  projL_node_le L lx a b hx_bst hxL]
              · have hx_gt:L < lx:=lt_of_not_ge hxL
                rw [projL_node_gt L lx a _ hrot_bst hx_gt,
                  projL_node_gt L p (.node lx a b) r ht hp_gt,
                  projL_node_gt L lx a b hx_bst hx_gt]
          · have hrot_eq:rotateRightEdge (.node p (.node lx a b) r) x p =
                .node p (.node lx a b) r:=by
              simp [rotateRightEdge,hlx]
            rw [hrot_eq]
            split_ifs with hpL
            · rw [projL_node_le L p (.node lx a b) r ht hpL]
              simp [rotateRightEdge,hlx]
            · rfl
theorem dequeSeq_zero {α:Type} [LinearOrder α] {m:ℕ}
    (init:BinaryTree α) (ops:Fin m → DequeOp α) :
    dequeSeq init ops 0 = init:=rfl
theorem dequeSeq_succ {α:Type} [LinearOrder α] {m:ℕ}
    (init:BinaryTree α) (ops:Fin m → DequeOp α) (i:Fin m) :
    dequeSeq init ops i.succ = (ops i).step (dequeSeq init ops i.castSucc):=by
  show (if h:i.val < m then (ops ⟨i.val,h⟩).step (dequeSeq init ops i.castSucc) else _) = _
  simp [i.isLt]
def isInsertOp {α:Type}:DequeOp α → Bool
  | .push _ => true
  | .inject _ => true
  | _ => false
noncomputable def visitedKeys {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops):(k:ℕ) → k ≤ m → Finset ℝ
  | 0,_ => open Classical in keyFinset asn.T0
  | k + 1,hk =>
    open Classical in
    visitedKeys asn k (Nat.le_of_succ_le hk) ∪ keyFinset (asn.treeAt ⟨k + 1,Nat.succ_lt_succ hk⟩)
theorem subset_visitedKeys {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (s:Fin (m + 1)) (k:ℕ) (hk:k ≤ m)
    (hsk:s.val ≤ k) :
    (open Classical in keyFinset (asn.treeAt s)) ⊆ visitedKeys asn k hk:=by
  induction k with
  | zero =>
    have hs0:s = 0:=Fin.ext (Nat.eq_zero_of_le_zero hsk)
    subst hs0
    exact Finset.Subset.refl _
  | succ k ih =>
    by_cases hlt:s.val ≤ k
    · exact Finset.Subset.trans (ih (Nat.le_of_succ_le hk) hlt)
        (open Classical in Finset.subset_union_left)
    · have hseq:s = ⟨k + 1,Nat.succ_lt_succ hk⟩:=Fin.ext (by dsimp; omega)
      subst hseq
      exact open Classical in Finset.subset_union_right
theorem visitedKeys_succ_eq {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (i:Fin m) :
    visitedKeys asn (i.val + 1) i.isLt =
      open Classical in
      match asn.opsR i with
      | .push x => insert x (visitedKeys asn i.val (Nat.le_of_lt i.isLt))
      | .inject x => insert x (visitedKeys asn i.val (Nat.le_of_lt i.isLt))
      | .pop => visitedKeys asn i.val (Nat.le_of_lt i.isLt)
      | .eject => visitedKeys asn i.val (Nat.le_of_lt i.isLt):=by
  open Classical in
  have hprev:keyFinset (asn.treeAt i.castSucc) ⊆ visitedKeys asn i.val (Nat.le_of_lt i.isLt):=
    subset_visitedKeys asn i.castSucc i.val (Nat.le_of_lt i.isLt) le_rfl
  have hstep:asn.treeAt ⟨i.val + 1,Nat.succ_lt_succ i.isLt⟩ =
      (asn.opsR i).step (asn.treeAt i.castSucc):=
    dequeSeq_succ asn.T0 asn.opsR i
  have hbst:(asn.treeAt i.castSucc).IsBST:=asn.hBST i.castSucc
  have hval:(asn.opsR i).Valid (asn.treeAt i.castSucc):=asn.hValidR i
  change visitedKeys asn i.val (Nat.le_of_lt i.isLt) ∪
      keyFinset (asn.treeAt ⟨i.val + 1,Nat.succ_lt_succ i.isLt⟩) = _
  rw [hstep]
  rcases hop:asn.opsR i with _ | x | _ | x
  · rw [hop] at hval
    obtain ⟨q,hmin⟩:=exists_minKey_of_ne_nil hval
    apply Finset.union_eq_left.mpr
    intro y hy
    apply hprev
    rw [mem_keyFinset_iff] at hy ⊢
    exact ((mem_splay_pop_iff hbst hmin y).mp hy).1
  · ext y
    simp only [DequeOp.step,SplayTree.push,keyFinset,Finset.notMem_empty,false_or,
      Finset.mem_union,Finset.mem_insert]
    constructor
    · rintro (hy | rfl | hy)
      · exact Or.inr hy
      · exact Or.inl rfl
      · exact Or.inr (hprev hy)
    · rintro (rfl | hy)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hy
  · rw [hop] at hval
    obtain ⟨q,hmax⟩:=exists_maxKey_of_ne_nil hval
    apply Finset.union_eq_left.mpr
    intro y hy
    apply hprev
    rw [mem_keyFinset_iff] at hy ⊢
    exact ((mem_splay_eject_iff hbst hmax y).mp hy).1
  · ext y
    simp only [DequeOp.step,SplayTree.inject,keyFinset,Finset.notMem_empty,or_false,
      Finset.mem_union,Finset.mem_insert]
    constructor
    · rintro (hy | rfl | hy)
      · exact Or.inr hy
      · exact Or.inl rfl
      · exact Or.inr (hprev hy)
    · rintro (rfl | hy)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hy
theorem visitedKeys_last_eq_everPresent {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) :
    visitedKeys asn m le_rfl = asn.everPresentKeys:=by
  open Classical in
  apply Finset.Subset.antisymm
  · have hsub:∀ (k:ℕ) (hk:k ≤ m),visitedKeys asn k hk ⊆ asn.everPresentKeys:=by
      intro k
      induction k with
      | zero =>
        intro _
        exact asn.hActiveSub 0
      | succ k ih =>
        intro hk
        exact Finset.union_subset (ih (Nat.le_of_succ_le hk))
          (asn.hActiveSub ⟨k + 1,Nat.succ_lt_succ hk⟩)
    exact hsub m le_rfl
  · intro x hx
    by_cases hxL:x ≤ asn.Lm
    · have hmem:x ∈ asn.everPresentKeys.filter (· ≤ asn.Lm):=Finset.mem_filter.mpr ⟨hx,hxL⟩
      rw [← asn.hPopOrder.2.2,List.mem_toFinset] at hmem
      simp only [popDeletedKeys,List.mem_filterMap,List.mem_finRange,true_and] at hmem
      obtain ⟨j,hj⟩:=hmem
      split_ifs at hj with hpop
      have hx_tree:x ∈ asn.treeAt j.castSucc:=mem_of_minKey hj
      exact subset_visitedKeys asn j.castSucc m le_rfl (Nat.le_of_lt j.isLt)
        ((mem_keyFinset_iff _ x).mpr hx_tree)
    · by_cases hxR:asn.Rm ≤ x
      · have hmem:x ∈ asn.everPresentKeys.filter (asn.Rm ≤ ·):=Finset.mem_filter.mpr ⟨hx,hxR⟩
        rw [← asn.hEjectOrder.2.2,List.mem_toFinset] at hmem
        simp only [ejectDeletedKeys,List.mem_filterMap,List.mem_finRange,true_and] at hmem
        obtain ⟨j,hj⟩:=hmem
        split_ifs at hj with hej
        have hx_tree:x ∈ asn.treeAt j.castSucc:=mem_of_maxKey hj
        exact subset_visitedKeys asn j.castSucc m le_rfl (Nat.le_of_lt j.isLt)
          ((mem_keyFinset_iff _ x).mpr hx_tree)
      · have hmid:asn.Lm < x ∧ x < asn.Rm:=⟨lt_of_not_ge hxL,lt_of_not_ge hxR⟩
        have hmem:x ∈ asn.everPresentKeys.filter (fun y => asn.Lm < y ∧ y < asn.Rm):=
          Finset.mem_filter.mpr ⟨hx,hmid⟩
        rw [← asn.hSurviving] at hmem
        exact subset_visitedKeys asn (Fin.last m) m le_rfl le_rfl hmem
theorem visitedKeys_card_add_tail {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (k:ℕ) (hk:k ≤ m) :
    (visitedKeys asn m le_rfl).card ≤
      (visitedKeys asn k hk).card +
        (Finset.univ.filter (fun j:Fin m => k ≤ j.val ∧ isInsertOp (asn.opsR j))).card:=by
  obtain ⟨d,hd⟩:∃ d,m - k = d:=⟨m - k,rfl⟩
  induction d generalizing k with
  | zero =>
    have hkm:k = m:=by omega
    subst k
    have hemp:Finset.univ.filter (fun j:Fin m => m ≤ j.val ∧ isInsertOp (asn.opsR j)) = ∅:=by
      ext j; simp
    rw [hemp]; simp
  | succ d ih =>
    have hlt:k < m:=by omega
    let ik:Fin m:=⟨k,hlt⟩
    have hih:=ih (k + 1) hlt (by omega)
    have hstep:=visitedKeys_succ_eq asn ik
    have hsplit :
        (Finset.univ.filter (fun j:Fin m => k ≤ j.val ∧ isInsertOp (asn.opsR j))).card =
        (if isInsertOp (asn.opsR ik) then 1 else 0) +
          (Finset.univ.filter (fun j:Fin m => k + 1 ≤ j.val ∧ isInsertOp (asn.opsR j))).card:=by
      by_cases hins:isInsertOp (asn.opsR ik) = true
      · have h_eq:Finset.univ.filter (fun j:Fin m => k ≤ j.val ∧ isInsertOp (asn.opsR j)) =
            insert ik (Finset.univ.filter (fun j:Fin m => k + 1 ≤ j.val ∧ isInsertOp (asn.opsR j))):=by
          ext j
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
          constructor
          · rintro ⟨hkj,hjins⟩
            by_cases hjk:j.val = k
            · exact Or.inl (Fin.ext hjk)
            · exact Or.inr ⟨by omega,hjins⟩
          · rintro (rfl | ⟨hkj,hjins⟩)
            · exact ⟨le_rfl,hins⟩
            · exact ⟨by omega,hjins⟩
        have hnotmem:ik ∉ Finset.univ.filter (fun j:Fin m => k + 1 ≤ j.val ∧ isInsertOp (asn.opsR j)):=by
          simp [ik]
        rw [h_eq,Finset.card_insert_of_notMem hnotmem]
        simp [hins]
        omega
      · have h_eq:Finset.univ.filter (fun j:Fin m => k ≤ j.val ∧ isInsertOp (asn.opsR j)) =
            Finset.univ.filter (fun j:Fin m => k + 1 ≤ j.val ∧ isInsertOp (asn.opsR j)):=by
          ext j
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          constructor
          · rintro ⟨hkj,hjins⟩
            by_cases hjk:j.val = k
            · have:j = ik:=Fin.ext hjk
              subst this
              exact absurd hjins hins
            · exact ⟨by omega,hjins⟩
          · rintro ⟨hkj,hjins⟩
            exact ⟨by omega,hjins⟩
        rw [h_eq]
        simp [hins]
    rw [hsplit]
    open Classical in
    rcases hop:asn.opsR ik with _ | x | _ | x
    · rw [hop] at hstep
      have heq_vis:visitedKeys asn (k + 1) hlt = visitedKeys asn k hk:=hstep
      rw [heq_vis] at hih
      simpa [isInsertOp] using hih
    · rw [hop] at hstep
      have hins_le:(visitedKeys asn (k + 1) hlt).card ≤ (visitedKeys asn k hk).card + 1:=by
        change (visitedKeys asn (ik.val + 1) ik.isLt).card ≤ _
        rw [hstep]
        exact Finset.card_insert_le _ _
      have h1:(if isInsertOp (DequeOp.push x) = true then 1 else 0) = 1:=rfl
      rw [h1]
      omega
    · rw [hop] at hstep
      have heq_vis:visitedKeys asn (k + 1) hlt = visitedKeys asn k hk:=hstep
      rw [heq_vis] at hih
      simpa [isInsertOp] using hih
    · rw [hop] at hstep
      have hins_le:(visitedKeys asn (k + 1) hlt).card ≤ (visitedKeys asn k hk).card + 1:=by
        change (visitedKeys asn (ik.val + 1) ik.isLt).card ≤ _
        rw [hstep]
        exact Finset.card_insert_le _ _
      have h1:(if isInsertOp (DequeOp.inject x) = true then 1 else 0) = 1:=rfl
      rw [h1]
      omega
theorem visitedKeys_card_prefix {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (k:ℕ) (hk:k ≤ m) :
    (visitedKeys asn k hk).card ≤
      init.tree.num_nodes +
        (Finset.univ.filter (fun j:Fin m => j.val < k ∧ isInsertOp (asn.opsR j))).card:=by
  induction k with
  | zero =>
    open Classical in
    have hcard0:(keyFinset asn.T0).card = asn.T0.num_nodes:=
      card_keyFinset_of_isBST (asn.hBST 0)
    have hshape0:asn.T0.num_nodes = init.tree.num_nodes:=by
      have hs:=congrArg BinaryTree.num_nodes (asn.hShape 0)
      simpa [num_nodes_map,dequeSeq_zero] using hs
    have hemp:Finset.univ.filter (fun j:Fin m => j.val < 0 ∧ isInsertOp (asn.opsR j)) = ∅:=by
      ext j; simp
    rw [hemp]
    simp [visitedKeys,hcard0,hshape0]
  | succ k ih =>
    let ik:Fin m:=⟨k,hk⟩
    have hih:=ih (Nat.le_of_succ_le hk)
    have hstep:=visitedKeys_succ_eq asn ik
    have hsplit :
        (Finset.univ.filter (fun j:Fin m => j.val < k + 1 ∧ isInsertOp (asn.opsR j))).card =
        (Finset.univ.filter (fun j:Fin m => j.val < k ∧ isInsertOp (asn.opsR j))).card +
          (if isInsertOp (asn.opsR ik) then 1 else 0):=by
      by_cases hins:isInsertOp (asn.opsR ik) = true
      · have h_eq:Finset.univ.filter (fun j:Fin m => j.val < k + 1 ∧ isInsertOp (asn.opsR j)) =
            insert ik (Finset.univ.filter (fun j:Fin m => j.val < k ∧ isInsertOp (asn.opsR j))):=by
          ext j
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
          constructor
          · rintro ⟨hkj,hjins⟩
            by_cases hjk:j.val = k
            · exact Or.inl (Fin.ext hjk)
            · exact Or.inr ⟨by omega,hjins⟩
          · rintro (rfl | ⟨hkj,hjins⟩)
            · exact ⟨by dsimp [ik]; omega,hins⟩
            · exact ⟨by omega,hjins⟩
        have hnotmem:ik ∉ Finset.univ.filter (fun j:Fin m => j.val < k ∧ isInsertOp (asn.opsR j)):=by
          simp [ik]
        rw [h_eq,Finset.card_insert_of_notMem hnotmem]
        simp [hins]
      · have h_eq:Finset.univ.filter (fun j:Fin m => j.val < k + 1 ∧ isInsertOp (asn.opsR j)) =
            Finset.univ.filter (fun j:Fin m => j.val < k ∧ isInsertOp (asn.opsR j)):=by
          ext j
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          constructor
          · rintro ⟨hkj,hjins⟩
            by_cases hjk:j.val = k
            · have:j = ik:=Fin.ext hjk
              subst this
              exact absurd hjins hins
            · exact ⟨by omega,hjins⟩
          · rintro ⟨hkj,hjins⟩
            exact ⟨by omega,hjins⟩
        rw [h_eq]
        simp [hins]
    rw [hsplit]
    open Classical in
    rcases hop:asn.opsR ik with _ | x | _ | x
    · rw [hop] at hstep
      have heq_vis:visitedKeys asn (k + 1) hk = visitedKeys asn k (Nat.le_of_succ_le hk):=hstep
      rw [heq_vis]
      simpa [isInsertOp] using hih
    · rw [hop] at hstep
      have heq_vis:visitedKeys asn (k + 1) hk =
          insert x (visitedKeys asn k (Nat.le_of_succ_le hk)):=hstep
      rw [heq_vis]
      have hins_le:=Finset.card_insert_le x (visitedKeys asn k (Nat.le_of_succ_le hk))
      have h1:(if isInsertOp (DequeOp.push x) = true then 1 else 0) = 1:=rfl
      rw [h1]
      omega
    · rw [hop] at hstep
      have heq_vis:visitedKeys asn (k + 1) hk = visitedKeys asn k (Nat.le_of_succ_le hk):=hstep
      rw [heq_vis]
      simpa [isInsertOp] using hih
    · rw [hop] at hstep
      have heq_vis:visitedKeys asn (k + 1) hk =
          insert x (visitedKeys asn k (Nat.le_of_succ_le hk)):=hstep
      rw [heq_vis]
      have hins_le:=Finset.card_insert_le x (visitedKeys asn k (Nat.le_of_succ_le hk))
      have h1:(if isInsertOp (DequeOp.inject x) = true then 1 else 0) = 1:=rfl
      rw [h1]
      omega
theorem insertCount_add_deletes_eq_m {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) :
    (Finset.univ.filter (fun i:Fin m => isInsertOp (asn.opsR i))).card +
      (popCount ops + ejectCount ops) = m:=by
  unfold popCount ejectCount
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter]
  have hsum :
      (∑ i:Fin m,if isInsertOp (asn.opsR i) then 1 else 0) +
      ((∑ i:Fin m,if (ops i).isPop then 1 else 0) +
       (∑ i:Fin m,if (ops i).isEject then 1 else 0)) =
      ∑ _i:Fin m,(1:ℕ):=by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hk:=asn.hKind i
    rcases h1:ops i with _ | _ | _ | _ <;> rcases h2:asn.opsR i with _ | _ | _ | _ <;>
      · rw [h1,h2] at hk
        simp [DequeOp.sameKind,isInsertOp,DequeOp.isPop,DequeOp.isEject] at hk ⊢
  simpa using hsum
theorem fresh_of_inject {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (i:Fin m) (z:ℝ)
    (hop:asn.opsR i = .inject z) :
    z ∉ visitedKeys asn i.val (Nat.le_of_lt i.isLt):=by
  intro hmem
  open Classical in
  have hstep:=visitedKeys_succ_eq asn i
  rw [hop] at hstep
  dsimp only at hstep
  rw [Finset.insert_eq_of_mem hmem] at hstep
  have hpre:=visitedKeys_card_prefix asn i.val (Nat.le_of_lt i.isLt)
  have htail:=visitedKeys_card_add_tail asn (i.val + 1) i.isLt
  rw [hstep] at htail
  have hsplit_all :
      (Finset.univ.filter (fun j:Fin m => j.val < i.val ∧ isInsertOp (asn.opsR j))).card + 1 +
      (Finset.univ.filter (fun j:Fin m => i.val + 1 ≤ j.val ∧ isInsertOp (asn.opsR j))).card =
      (Finset.univ.filter (fun j:Fin m => isInsertOp (asn.opsR j))).card:=by
    have hins_i:isInsertOp (asn.opsR i) = true:=by simp [hop,isInsertOp]
    rw [Finset.card_filter,Finset.card_filter,Finset.card_filter]
    have hpoint:∀ j:Fin m,
        (if j.val < i.val ∧ isInsertOp (asn.opsR j) then 1 else 0) +
        (if j = i then 1 else 0) +
        (if i.val + 1 ≤ j.val ∧ isInsertOp (asn.opsR j) then 1 else 0) =
        (if isInsertOp (asn.opsR j) then 1 else 0):=by
      intro j
      by_cases hji:j = i
      · subst hji; simp [hins_i]
      · have hjne:j.val ≠ i.val:=fun h => hji (Fin.ext h)
        by_cases hjlt:j.val < i.val
        · have hnotge:¬ (i.val + 1 ≤ j.val):=by omega
          simp [hji,hjlt,hnotge]
        · have hge:i.val + 1 ≤ j.val:=by omega
          simp [hji,hjlt,hge]
    have hsum :
        ∑ j:Fin m,
          ((if j.val < i.val ∧ isInsertOp (asn.opsR j) then 1 else 0) +
           (if j = i then 1 else 0) +
           (if i.val + 1 ≤ j.val ∧ isInsertOp (asn.opsR j) then 1 else 0)) =
        ∑ j:Fin m,(if isInsertOp (asn.opsR j) then 1 else 0):=
      Finset.sum_congr rfl (fun j _ => hpoint j)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
    have hsingle:(∑ j:Fin m,if j = i then 1 else 0) = 1:=by simp
    omega
  have hever:=visitedKeys_last_eq_everPresent asn
  have hcard_ever:=asn.hEverCard
  have hm_eq:=insertCount_add_deletes_eq_m asn
  rw [hever] at htail
  omega
theorem sublist_pair_of_lt {α:Type} [LinearOrder α] {xs:List α}
    (hsort:xs.Pairwise (· < ·)) {u z:α} (hu:u ∈ xs) (hz:z ∈ xs) (huz:u < z) :
    [u,z].Sublist xs:=by
  induction xs with
  | nil => simp at hu
  | cons a as ih =>
    obtain ⟨ha_lt,has_sort⟩:=List.pairwise_cons.mp hsort
    rcases List.mem_cons.mp hu with rfl | hu_as
    · rcases List.mem_cons.mp hz with rfl | hz_as
      · exact absurd huz (lt_irrefl _)
      · exact List.Sublist.cons_cons u (List.singleton_sublist.mpr hz_as)
    · rcases List.mem_cons.mp hz with rfl | hz_as
      · exact absurd (lt_trans (ha_lt u hu_as) huz) (lt_irrefl _)
      · exact List.Sublist.cons a (ih has_sort hu_as hz_as)
theorem lt_of_mem_U_before_inject {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (i:Fin m) (z:ℝ)
    (hop:asn.opsR i = .inject z) (hzL:z ≤ asn.Lm)
    (s:Fin (m + 1)) (hsi:s.val ≤ i.val) (u:ℝ) (hu:u ∈ asn.U s) :
    u < z:=by
  have hs_bst:(asn.treeAt s).IsBST:=asn.hBST s
  obtain ⟨hu_tree,huL⟩:=(mem_projL_iff asn.Lm hs_bst u).mp hu
  by_cases hu_at_i:u ∈ asn.treeAt i.castSucc
  · have hval:=asn.hValidR i
    rw [hop] at hval
    exact hval u hu_at_i
  · have hex_pop_u:∃ ju:Fin m,ju.val < i.val ∧
        (asn.opsR ju).isPop = true ∧ (asn.treeAt ju.castSucc).minKey? = some u:=by
      obtain ⟨d,hd⟩:∃ d,i.val - s.val = d:=⟨i.val - s.val,rfl⟩
      induction d generalizing s with
      | zero =>
        have hseq:s = i.castSucc:=Fin.ext (by simp; omega)
        subst hseq
        exact absurd hu_tree hu_at_i
      | succ d ih =>
        have hslt:s.val < i.val:=by omega
        let js:Fin m:=⟨s.val,lt_trans hslt i.isLt⟩
        have hjs_cs:js.castSucc = s:=Fin.ext rfl
        by_cases hu_next:u ∈ asn.treeAt js.succ
        · have hu_U_next:u ∈ asn.U js.succ:=
            (mem_projL_iff asn.Lm (asn.hBST js.succ) u).mpr ⟨hu_next,huL⟩
          exact ih js.succ (by simp [js]; omega) hu_U_next (asn.hBST js.succ) hu_next
            (by simp [js]; omega)
        · have hstep:asn.treeAt js.succ = (asn.opsR js).step (asn.treeAt js.castSucc):=
            dequeSeq_succ asn.T0 asn.opsR js
          rw [hjs_cs] at hstep
          have hval_js:(asn.opsR js).Valid (asn.treeAt s):=by
            rw [← hjs_cs]; exact asn.hValidR js
          rcases hop_js:asn.opsR js with _ | x | _ | x
          · rw [hop_js] at hval_js hstep
            obtain ⟨q,hmin⟩:=exists_minKey_of_ne_nil hval_js
            have hu_eq_q:u = q:=by
              by_contra hne
              apply hu_next
              rw [hstep]
              exact (mem_splay_pop_iff hs_bst hmin u).mpr ⟨hu_tree,hne⟩
            subst hu_eq_q
            refine ⟨js,hslt,by simp [hop_js,DequeOp.isPop],?_⟩
            rwa [hjs_cs]
          · exfalso; apply hu_next; rw [hstep,hop_js]
            exact .right hu_tree
          · exfalso
            rw [hop_js] at hval_js hstep
            obtain ⟨q,hmax⟩:=exists_maxKey_of_ne_nil hval_js
            have hq_ej:q ∈ ejectDeletedKeys asn.T0 asn.opsR:=by
              simp only [ejectDeletedKeys,List.mem_filterMap,List.mem_finRange,true_and]
              refine ⟨js,?_⟩
              have hmax':(dequeSeq asn.T0 asn.opsR js.castSucc).maxKey? = some q:=by
                change (asn.treeAt js.castSucc).maxKey? = some q
                rwa [hjs_cs]
              simp [hop_js,DequeOp.isEject,hmax']
            have hq_VR:asn.Rm ≤ q:=by
              open Classical in
              have hmem:q ∈ (ejectDeletedKeys asn.T0 asn.opsR).toFinset:=
                List.mem_toFinset.mpr hq_ej
              rw [asn.hEjectOrder.2.2] at hmem
              exact (Finset.mem_filter.mp hmem).2
            have hu_ne_q:u ≠ q:=ne_of_lt (lt_of_le_of_lt huL (lt_of_lt_of_le asn.hLmRm hq_VR))
            apply hu_next
            rw [hstep]
            exact (mem_splay_eject_iff hs_bst hmax u).mpr ⟨hu_tree,hu_ne_q⟩
          · exfalso; apply hu_next; rw [hstep,hop_js]
            exact .left hu_tree
    have hz_mem_succ:z ∈ asn.treeAt i.succ:=by
      unfold ThreeWayKeyAssignment.treeAt
      rw [dequeSeq_succ asn.T0 asn.opsR i,hop]
      exact .here
    have hz_ever:z ∈ asn.everPresentKeys:=by
      open Classical in
      exact asn.hActiveSub i.succ ((mem_keyFinset_iff _ z).mpr hz_mem_succ)
    have hz_pKeys:z ∈ popDeletedKeys asn.T0 asn.opsR:=by
      open Classical in
      rw [← List.mem_toFinset,asn.hPopOrder.2.2]
      exact Finset.mem_filter.mpr ⟨hz_ever,hzL⟩
    simp only [popDeletedKeys,List.mem_filterMap,List.mem_finRange,true_and] at hz_pKeys
    obtain ⟨jz,hjz_pop⟩:=hz_pKeys
    split_ifs at hjz_pop with hjz_isPop
    have hz_fresh:z ∉ visitedKeys asn i.val (Nat.le_of_lt i.isLt):=
      fresh_of_inject asn i z hop
    have hijz:i.val < jz.val:=by
      by_contra hle
      have hjz_le:jz.castSucc.val ≤ i.val:=by simp; omega
      have hz_tree:z ∈ asn.treeAt jz.castSucc:=mem_of_minKey hjz_pop
      apply hz_fresh
      open Classical in
      exact subset_visitedKeys asn jz.castSucc i.val (Nat.le_of_lt i.isLt) hjz_le
        ((mem_keyFinset_iff _ z).mpr hz_tree)
    obtain ⟨ju,hju_lt,hju_isPop,hju_min⟩:=hex_pop_u
    have hju_lt_jz:ju < jz:=lt_trans hju_lt hijz
    have hsublist:[ju,jz].Sublist (List.finRange m):=
      sublist_pair_of_lt (List.pairwise_lt_finRange m)
        (List.mem_finRange ju) (List.mem_finRange jz) hju_lt_jz
    let f:Fin m → Option ℝ:=fun j =>
      if (asn.opsR j).isPop then (dequeSeq asn.T0 asn.opsR j.castSucc).minKey? else none
    have hfm_sub:([ju,jz].filterMap f).Sublist ((List.finRange m).filterMap f):=
      List.Sublist.filterMap f hsublist
    have hju_min':(dequeSeq asn.T0 asn.opsR ju.castSucc).minKey? = some u:=hju_min
    have hfm_eq:[ju,jz].filterMap f = [u,z]:=by
      simp [f,hju_isPop,hju_min',hjz_isPop,hjz_pop]
    rw [hfm_eq] at hfm_sub
    have huz_pair:[u,z].Pairwise (· < ·):=asn.hPopOrder.1.sublist hfm_sub
    exact (List.pairwise_cons.mp huz_pair).1 z (List.mem_singleton_self z)
def listPos {α:Type} [DecidableEq α] (x:α):List α → ℕ
  | [] => 0
  | b :: bs => if x = b then 0 else listPos x bs + 1
theorem listPos_lt_length {α:Type} [DecidableEq α] {x:α} {xs:List α} (hx:x ∈ xs) :
    listPos x xs < xs.length:=by
  induction xs with
  | nil => cases hx
  | cons b bs ih =>
    simp only [listPos,List.length_cons]
    by_cases hxb:x = b
    · simp [hxb]
    · simp only [hxb,↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hbs
      · exact absurd rfl hxb
      · exact Nat.succ_lt_succ (ih hbs)
theorem listPos_lt_of_pairwise {α:Type} [LinearOrder α] [DecidableEq α]
    {xs:List α} (hsort:xs.Pairwise (· < ·)) {x y:α}
    (hx:x ∈ xs) (hy:y ∈ xs) (hxy:x < y) :
    listPos x xs < listPos y xs:=by
  induction xs with
  | nil => cases hx
  | cons b bs ih =>
    obtain ⟨hb_lt,hbs_sort⟩:=List.pairwise_cons.mp hsort
    simp only [listPos]
    rcases List.mem_cons.mp hx with rfl | hx_bs
    · rcases List.mem_cons.mp hy with rfl | hy_bs
      · exact absurd hxy (lt_irrefl _)
      · have hyb:y ≠ x:=ne_of_gt hxy
        simp [hyb]
    · have hxb:x ≠ b:=ne_of_gt (hb_lt x hx_bs)
      rcases List.mem_cons.mp hy with rfl | hy_bs
      · exact absurd (lt_trans (hb_lt x hx_bs) hxy) (lt_irrefl _)
      · have hyb:y ≠ b:=ne_of_gt (hb_lt y hy_bs)
        simp only [hxb,hyb,↓reduceIte]
        exact Nat.succ_lt_succ (ih hbs_sort hx_bs hy_bs)
noncomputable def rankVL {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (x:ℝ):ℕ:=
  open Classical in listPos x (popDeletedKeys asn.T0 asn.opsR) + 1
theorem mem_VL_iff_mem_pKeys {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (x:ℝ) :
    x ∈ asn.VL ↔ x ∈ popDeletedKeys asn.T0 asn.opsR:=by
  open Classical in
  unfold ThreeWayKeyAssignment.VL
  rw [← asn.hPopOrder.2.2,List.mem_toFinset]
theorem rankVL_bounds {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) {x:ℝ} (hx:x ∈ asn.VL) :
    1 ≤ rankVL asn x ∧ rankVL asn x ≤ popCount ops:=by
  open Classical in
  have hmem:x ∈ popDeletedKeys asn.T0 asn.opsR:=(mem_VL_iff_mem_pKeys asn x).mp hx
  have hlt:=listPos_lt_length hmem
  rw [asn.hPopOrder.2.1] at hlt
  unfold rankVL
  omega
theorem rankVL_lt_of_lt {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) {x y:ℝ}
    (hx:x ∈ asn.VL) (hy:y ∈ asn.VL) (hxy:x < y) :
    rankVL asn x < rankVL asn y:=by
  open Classical in
  have hx':=(mem_VL_iff_mem_pKeys asn x).mp hx
  have hy':=(mem_VL_iff_mem_pKeys asn y).mp hy
  exact Nat.succ_lt_succ (listPos_lt_of_pairwise asn.hPopOrder.1 hx' hy' hxy)
theorem mem_VL_of_mem_U {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (s:Fin (m + 1)) {u:ℝ} (hu:u ∈ asn.U s) :
    u ∈ asn.VL:=by
  open Classical in
  obtain ⟨hu_tree,huL⟩:=(mem_projL_iff asn.Lm (asn.hBST s) u).mp hu
  exact Finset.mem_filter.mpr ⟨asn.hActiveSub s ((mem_keyFinset_iff _ u).mpr hu_tree),huL⟩
theorem toKeyList_map {α β:Type} (g:α → β) (t:BinaryTree α) :
    (t.map g).toKeyList = t.toKeyList.map g:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr =>
    show (l.map g).toKeyList ++ [g k] ++ (r.map g).toKeyList = _
    rw [ihl,ihr,BinaryTree.toKeyList_node]
    simp [List.map_append]
theorem mem_map_iff {α β:Type} (g:α → β) (t:BinaryTree α) (w:β) :
    w ∈ t.map g ↔ ∃ x ∈ t,g x = w:=by
  rw [BinaryTree.mem_iff_mem_toKeyList,toKeyList_map,List.mem_map]
  simp [BinaryTree.mem_iff_mem_toKeyList]
theorem map_eq_nil_iff {α β:Type} (g:α → β) (t:BinaryTree α) :
    t.map g = .nil ↔ t = .nil:=by
  cases t with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | node _ _ _ =>
    constructor
    · intro h; cases h
    · intro h; cases h
theorem minKey_map {α β:Type} (g:α → β) (t:BinaryTree α) :
    (t.map g).minKey? = t.minKey?.map g:=by
  rw [minKey_eq_head_toKeyList,minKey_eq_head_toKeyList,toKeyList_map,List.head?_map]
theorem leftSpine_map {α β:Type} (g:α → β) (t:BinaryTree α) :
    leftSpine (t.map g) = (leftSpine t).map g:=by
  induction t with
  | nil => rfl
  | node k l r ihl _ =>
    show leftSpine (l.map g) ++ [g k] = _
    rw [ihl,leftSpine,List.map_append]
    rfl
theorem adjacentPairs_map {α β:Type} (g:α → β) :
    ∀ xs:List α,adjacentPairs (xs.map g) = (adjacentPairs xs).map (fun p => (g p.1,g p.2))
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp [adjacentPairs,adjacentPairs_map g rest]
theorem tail_map {α β:Type} (g:α → β) :
    ∀ xs:List α,(xs.map g).tail = xs.tail.map g
  | [] => rfl
  | _ :: _ => rfl
theorem popCascadePairs_map {α β:Type} (g:α → β) (t:BinaryTree α) :
    popCascadePairs (t.map g) = (popCascadePairs t).map (fun p => (g p.1,g p.2)):=by
  unfold popCascadePairs
  rw [leftSpine_map,tail_map,adjacentPairs_map]
theorem spliceMin_map {α β:Type} (g:α → β) :
    ∀ t:BinaryTree α,spliceMin (t.map g) = (spliceMin t).map g
  | .nil => rfl
  | .node _ .nil _ => rfl
  | .node k (.node lk ll lr) r => by
    show BinaryTree.node (g k) (spliceMin ((BinaryTree.node lk ll lr).map g)) (r.map g) =
      BinaryTree.node (g k) ((spliceMin (.node lk ll lr)).map g) (r.map g)
    rw [spliceMin_map g (.node lk ll lr)]
theorem isBST_map_of_strictMonoOn {α β:Type} [LinearOrder α] [LinearOrder β]
    {g:α → β} {S:Set α} (hmono:∀ x ∈ S,∀ y ∈ S,x < y → g x < g y)
    {t:BinaryTree α} (ht:t.IsBST) (hS:∀ x ∈ t,x ∈ S) :
    (t.map g).IsBST:=by
  rw [SplayTree.IsBST_iff_toKeyList_sorted,toKeyList_map]
  have hsort:=(SplayTree.IsBST_iff_toKeyList_sorted t).mp ht
  have hmem:∀ x ∈ t.toKeyList,x ∈ S:=fun x hx =>
    hS x (BinaryTree.mem_iff_mem_toKeyList.mpr hx)
  clear ht hS
  generalize t.toKeyList = kl at hsort hmem
  induction kl with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha_lt,has_sort⟩:=List.pairwise_cons.mp hsort
    simp only [List.map_cons,List.pairwise_cons,List.mem_map]
    refine ⟨?_,ih has_sort (fun x hx => hmem x (List.mem_cons_of_mem _ hx))⟩
    rintro _ ⟨b,hb,rfl⟩
    exact hmono a (hmem a List.mem_cons_self) b (hmem b (List.mem_cons_of_mem _ hb)) (ha_lt b hb)
theorem strictMonoOn_inj {α β:Type} [LinearOrder α] [LinearOrder β]
    {g:α → β} {S:Set α} (hmono:∀ x ∈ S,∀ y ∈ S,x < y → g x < g y)
    {x y:α} (hx:x ∈ S) (hy:y ∈ S) :
    (g x < g y ↔ x < y) ∧ (g x = g y ↔ x = y):=by
  have hlt:g x < g y ↔ x < y:=by
    constructor
    · intro h
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact hxy
      · exact absurd h (lt_irrefl _)
      · exact absurd (lt_trans h (hmono y hy x hx hyx)) (lt_irrefl _)
    · exact hmono x hx y hy
  refine ⟨hlt,?_⟩
  constructor
  · intro heq
    rcases lt_trichotomy x y with hxy | h | hyx
    · exact absurd (hlt.mpr hxy) (by rw [heq]; exact lt_irrefl _)
    · exact h
    · exact absurd (hmono y hy x hx hyx) (by rw [heq]; exact lt_irrefl _)
  · rintro rfl; rfl
theorem rotateRightEdge_map_of_strictMonoOn {α β:Type} [LinearOrder α] [LinearOrder β]
    {g:α → β} {S:Set α} (hmono:∀ x ∈ S,∀ y ∈ S,x < y → g x < g y) :
    ∀ {t:BinaryTree α},(∀ u ∈ t,u ∈ S) → ∀ {x p:α},x ∈ S → p ∈ S →
      rotateRightEdge (t.map g) (g x) (g p) = (rotateRightEdge t x p).map g
  | .nil,_,_,_,_,_ => rfl
  | .node k l r,hS,x,p,hx,hp => by
    have hk:k ∈ S:=hS k .here
    have hlS:∀ u ∈ l,u ∈ S:=fun u hu => hS u (.left hu)
    have hrS:∀ u ∈ r,u ∈ S:=fun u hu => hS u (.right hu)
    have hpk:=(strictMonoOn_inj hmono hp hk).1
    have hkp:=(strictMonoOn_inj hmono hk hp).1
    show rotateRightEdge (.node (g k) (l.map g) (r.map g)) (g x) (g p) = _
    simp only [rotateRightEdge,hpk,hkp]
    split_ifs with h1 h2
    · show BinaryTree.node (g k) (rotateRightEdge (l.map g) (g x) (g p)) (r.map g) =
        BinaryTree.node (g k) ((rotateRightEdge l x p).map g) (r.map g)
      rw [rotateRightEdge_map_of_strictMonoOn hmono hlS hx hp]
    · show BinaryTree.node (g k) (l.map g) (rotateRightEdge (r.map g) (g x) (g p)) =
        BinaryTree.node (g k) (l.map g) ((rotateRightEdge r x p).map g)
      rw [rotateRightEdge_map_of_strictMonoOn hmono hrS hx hp]
    · cases l with
      | nil => rfl
      | node lx a b =>
        have hlx:lx ∈ S:=hlS lx .here
        have hlx_eq:=(strictMonoOn_inj hmono hlx hx).2
        show (if g lx = g x then BinaryTree.node (g lx) (a.map g) (.node (g k) (b.map g) (r.map g))
              else .node (g k) (.node (g lx) (a.map g) (b.map g)) (r.map g)) = _
        simp only [hlx_eq]
        split_ifs <;> rfl
theorem mem_of_mem_adjacentPairs {α:Type} :
    ∀ {xs:List α} {p:α × α},p ∈ adjacentPairs xs → p.1 ∈ xs ∧ p.2 ∈ xs
  | [],_,hp => by simp [adjacentPairs] at hp
  | [_],_,hp => by simp [adjacentPairs] at hp
  | a :: b :: rest,p,hp => by
    simp only [adjacentPairs,List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨h1,h2⟩:=mem_of_mem_adjacentPairs hrest
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
             List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩
theorem popCascade_map_of_strictMonoOn {α β:Type} [LinearOrder α] [LinearOrder β]
    {g:α → β} {S:Set α} (hmono:∀ x ∈ S,∀ y ∈ S,x < y → g x < g y)
    {t:BinaryTree α} (hS:∀ u ∈ t,u ∈ S) :
    popCascade (t.map g) = (popCascade t).map g:=by
  unfold popCascade
  rw [popCascadePairs_map,spliceMin_map]
  have hspS:∀ u ∈ spliceMin t,u ∈ S:=fun u hu =>
    hS u (BinaryTree.mem_iff_mem_toKeyList.mpr
      (toKeyList_spliceMin_sub t u (BinaryTree.mem_iff_mem_toKeyList.mp hu)))
  have hpairsS:∀ p ∈ popCascadePairs t,p.1 ∈ S ∧ p.2 ∈ S:=by
    intro p hp
    obtain ⟨h1,h2⟩:=mem_of_mem_adjacentPairs hp
    exact ⟨hS _ (mem_leftSpine (List.mem_of_mem_tail h1)),
           hS _ (mem_leftSpine (List.mem_of_mem_tail h2))⟩
  generalize popCascadePairs t = pairs at hpairsS
  generalize spliceMin t = acc at hspS
  induction pairs generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨hp1,hp2⟩:=hpairsS p List.mem_cons_self
    simp only [List.map_cons,List.foldl_cons]
    rw [rotateRightEdge_map_of_strictMonoOn hmono hspS hp1 hp2]
    apply ih
    · intro q hq; exact hpairsS q (List.mem_cons_of_mem _ hq)
    · intro u hu
      rw [BinaryTree.mem_iff_mem_toKeyList,toKeyList_rotateRightEdge,
          ← BinaryTree.mem_iff_mem_toKeyList] at hu
      exact hspS u hu
theorem toKeyList_rightSpineConcat {α:Type} (A B:BinaryTree α) :
    (rightSpineConcat A B).toKeyList = A.toKeyList ++ B.toKeyList:=by
  induction A with
  | nil => rfl
  | node k l r _ ihr =>
    simp [rightSpineConcat,BinaryTree.toKeyList_node,ihr,List.append_assoc]
theorem mem_rightSpineConcat_iff {α:Type} (A B:BinaryTree α) (x:α) :
    x ∈ rightSpineConcat A B ↔ x ∈ A ∨ x ∈ B:=by
  rw [BinaryTree.mem_iff_mem_toKeyList,toKeyList_rightSpineConcat,List.mem_append,
    ← BinaryTree.mem_iff_mem_toKeyList,← BinaryTree.mem_iff_mem_toKeyList]
theorem isBST_rightSpineConcat {α:Type} [LinearOrder α] {A B:BinaryTree α}
    (hA:A.IsBST) (hB:B.IsBST) (hAB:∀ x ∈ A,∀ y ∈ B,x < y) :
    (rightSpineConcat A B).IsBST:=by
  rw [SplayTree.IsBST_iff_toKeyList_sorted,toKeyList_rightSpineConcat,List.pairwise_append]
  refine ⟨(SplayTree.IsBST_iff_toKeyList_sorted A).mp hA,
          (SplayTree.IsBST_iff_toKeyList_sorted B).mp hB,?_⟩
  intro x hx y hy
  exact hAB x (BinaryTree.mem_iff_mem_toKeyList.mpr hx)
    y (BinaryTree.mem_iff_mem_toKeyList.mpr hy)
def rightChain {α:Type}:List α → BinaryTree α
  | [] => .nil
  | z :: zs => .node z .nil (rightChain zs)
theorem toKeyList_rightChain {α:Type}:∀ zs:List α,(rightChain zs).toKeyList = zs
  | [] => rfl
  | z :: zs => by simp [rightChain,BinaryTree.toKeyList_node,toKeyList_rightChain zs]
theorem mem_rightChain_iff {α:Type} (zs:List α) (x:α) :
    x ∈ rightChain zs ↔ x ∈ zs:=by
  rw [BinaryTree.mem_iff_mem_toKeyList,toKeyList_rightChain]
theorem isBST_rightChain {α:Type} [LinearOrder α] {zs:List α} (h:zs.Pairwise (· < ·)) :
    (rightChain zs).IsBST:=by
  rw [SplayTree.IsBST_iff_toKeyList_sorted,toKeyList_rightChain]
  exact h
theorem leftSpine_rightSpineConcat_of_ne_nil {α:Type} {H:BinaryTree α} (C:BinaryTree α)
    (hne:H ≠ .nil):leftSpine (rightSpineConcat H C) = leftSpine H:=by
  cases H with
  | nil => exact absurd rfl hne
  | node k l r => rfl
theorem minKey_rightSpineConcat_of_ne_nil {α:Type} {H:BinaryTree α} (C:BinaryTree α)
    (hne:H ≠ .nil):(rightSpineConcat H C).minKey? = H.minKey?:=by
  cases H with
  | nil => exact absurd rfl hne
  | node k l r => rfl
theorem spliceMin_rightSpineConcat_of_ne_nil {α:Type} {H:BinaryTree α} (C:BinaryTree α)
    (hne:H ≠ .nil) :
    spliceMin (rightSpineConcat H C) = rightSpineConcat (spliceMin H) C:=by
  cases H with
  | nil => exact absurd rfl hne
  | node k l r =>
    cases l <;> rfl
theorem rotateRightEdge_rightSpineConcat_of_mem {α:Type} [LinearOrder α]
    {A C:BinaryTree α} (hA:A.IsBST) {x p:α} (hp:p ∈ A) :
    rotateRightEdge (rightSpineConcat A C) x p = rightSpineConcat (rotateRightEdge A x p) C:=by
  induction A with
  | nil => cases hp
  | node k l r _ ihr =>
    have hr_bst:=BinaryTree.IsBST_right_of_IsBST hA
    simp only [rightSpineConcat,rotateRightEdge]
    split_ifs with hpk hkp
    · rfl
    · rcases BinaryTree.mem_node_iff.mp hp with rfl | hpl | hpr
      · exact absurd hkp (lt_irrefl _)
      · exact absurd (lt_trans (BinaryTree.lt_of_IsBST_left l k r hA hpl) hkp) (lt_irrefl _)
      · rw [ihr hr_bst hpr]; rfl
    · cases l with
      | nil => rfl
      | node lx a b =>
        dsimp only
        split_ifs <;> rfl
theorem mem_spliceMin_of_ne_minKey {α:Type} [LinearOrder α] {t:BinaryTree α}
    (ht:t.IsBST) {q x:α} (hmin:t.minKey? = some q) (hx:x ∈ t) (hne:x ≠ q) :
    x ∈ spliceMin t:=by
  induction t with
  | nil => cases hx
  | node k l r ihl _ =>
    have hl_bst:=BinaryTree.IsBST_left_of_IsBST ht
    cases l with
    | nil =>
      simp only [BinaryTree.minKey?,Option.some.injEq] at hmin
      subst hmin
      rcases BinaryTree.mem_node_iff.mp hx with rfl | hxl | hxr
      · exact absurd rfl hne
      · cases hxl
      · exact hxr
    | node lk ll lr =>
      obtain ⟨m',hm'⟩:=exists_minKey_of_ne_nil (t:=BinaryTree.node lk ll lr) (by simp)
      have hmin_eq:(BinaryTree.node k (.node lk ll lr) r).minKey? = some m':=by
        show (match (BinaryTree.node lk ll lr).minKey? with
              | none => some k | some x => some x) = some m'
        rw [hm']
      rw [hmin_eq,Option.some.injEq] at hmin
      subst m'
      have hsp:spliceMin (.node k (.node lk ll lr) r) =
          .node k (spliceMin (.node lk ll lr)) r:=rfl
      rw [hsp]
      rcases BinaryTree.mem_node_iff.mp hx with rfl | hxl | hxr
      · exact .here
      · exact .left (ihl hl_bst hm' hxl)
      · exact .right hxr
theorem popCascade_rightSpineConcat_of_ne_nil {α:Type} [LinearOrder α]
    {H:BinaryTree α} (C:BinaryTree α) (hH:H.IsBST) (hne:H ≠ .nil) :
    popCascade (rightSpineConcat H C) = rightSpineConcat (popCascade H) C:=by
  unfold popCascade
  have hcp:popCascadePairs (rightSpineConcat H C) = popCascadePairs H:=by
    simp [popCascadePairs,leftSpine_rightSpineConcat_of_ne_nil C hne]
  rw [hcp,spliceMin_rightSpineConcat_of_ne_nil C hne]
  obtain ⟨q,hmin⟩:=exists_minKey_of_ne_nil hne
  have hls_sort:(leftSpine H).Pairwise (· < ·):=pairwise_leftSpine hH
  have hsp_bst:(spliceMin H).IsBST:=isBST_spliceMin hH
  have hpairs_in:∀ p ∈ popCascadePairs H,p.2 ∈ spliceMin H:=by
    intro p hp
    obtain ⟨_,h2⟩:=mem_of_mem_adjacentPairs hp
    cases hls:leftSpine H with
    | nil =>
      rw [hls] at h2
      simp at h2
    | cons v0 rest =>
      rw [hls] at h2 hls_sort
      simp only [List.tail_cons] at h2
      have hv0_mem:v0 ∈ H:=mem_leftSpine (by rw [hls]; exact List.mem_cons_self)
      have hq_le_v0:q ≤ v0:=minKey_le_of_mem hH hmin hv0_mem
      have hv0_lt_p2:v0 < p.2:=(List.pairwise_cons.mp hls_sort).1 p.2 h2
      have hp2_mem:p.2 ∈ H:=mem_leftSpine (by rw [hls]; exact List.mem_cons_of_mem _ h2)
      exact mem_spliceMin_of_ne_minKey hH hmin hp2_mem (ne_of_gt (lt_of_le_of_lt hq_le_v0 hv0_lt_p2))
  generalize popCascadePairs H = pairs at hpairs_in
  generalize spliceMin H = acc at hsp_bst hpairs_in
  induction pairs generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    rw [rotateRightEdge_rightSpineConcat_of_mem hsp_bst (hpairs_in p List.mem_cons_self)]
    apply ih (rotateRightEdge acc p.1 p.2) (isBST_rotateRightEdge hsp_bst p.1 p.2)
    intro p' hp'
    rw [BinaryTree.mem_iff_mem_toKeyList,toKeyList_rotateRightEdge,
        ← BinaryTree.mem_iff_mem_toKeyList]
    exact hpairs_in p' (List.mem_cons_of_mem _ hp')
theorem adjacentPairs_filter_le_and_projL {α:Type} [LinearOrder α] (L:α) :
    ∀ (xs:List α),xs.Pairwise (· < ·) → ∀ (cur:BinaryTree α),cur.IsBST →
      (open Classical in
        adjacentPairs (xs.filter (fun x => decide (x ≤ L))) =
          (adjacentPairs xs).filter (fun p => decide (p.1 ≤ L ∧ p.2 ≤ L))) ∧
      projL L ((adjacentPairs xs).foldl (fun acc p => rotateRightEdge acc p.1 p.2) cur) =
        (open Classical in
          (adjacentPairs (xs.filter (fun x => decide (x ≤ L)))).foldl
            (fun acc p => rotateRightEdge acc p.1 p.2) (projL L cur)):=by
  open Classical in
  intro xs
  induction xs using List.twoStepInduction with
  | nil =>
    intro _ cur _
    simp [adjacentPairs]
  | singleton a =>
    intro _ cur _
    by_cases ha:a ≤ L <;> simp [adjacentPairs,ha]
  | cons_cons a b rest ih _ =>
    intro hsort cur hcur
    obtain ⟨hab_rest,hrest_sort⟩:=List.pairwise_cons.mp hsort
    obtain ⟨hb_rest,hrest_sort'⟩:=List.pairwise_cons.mp hrest_sort
    have hab:a < b:=hab_rest b List.mem_cons_self
    by_cases hbL:b ≤ L
    · have haL:a ≤ L:=le_trans (le_of_lt hab) hbL
      obtain ⟨ih1,ih2⟩:=ih hrest_sort' (rotateRightEdge cur a b) (isBST_rotateRightEdge hcur a b)
      have hrot:projL L (rotateRightEdge cur a b) = rotateRightEdge (projL L cur) a b:=by
        rw [projL_rotateRightEdge L hcur hab]
        simp [hbL]
      rw [hrot] at ih2
      simp [adjacentPairs,haL,hbL,ih1,ih2]
    · have hgt:L < b:=lt_of_not_ge hbL
      have hrest_nil:rest.filter (fun x => decide (x ≤ L)) = []:=by
        rw [List.filter_eq_nil_iff]
        intro c hc
        simp [not_le.mpr (lt_trans hgt (hb_rest c hc))]
      have hadj_nil:(adjacentPairs rest).filter (fun p => decide (p.1 ≤ L ∧ p.2 ≤ L)) = []:=by
        rw [List.filter_eq_nil_iff]
        intro p hp
        obtain ⟨_,hp2⟩:=mem_of_mem_adjacentPairs hp
        simp [not_le.mpr (lt_trans hgt (hb_rest p.2 hp2))]
      have hfold_noop :
          ∀ (ps:List (α × α)) (acc:BinaryTree α),acc.IsBST →
            (∀ p ∈ ps,p.1 < p.2 ∧ L < p.2) →
            projL L (ps.foldl (fun t p => rotateRightEdge t p.1 p.2) acc) = projL L acc:=by
        intro ps
        induction ps with
        | nil => intro acc _ _; rfl
        | cons p ps' ihp =>
          intro acc hacc hps
          obtain ⟨hp12,hpL⟩:=hps p List.mem_cons_self
          simp only [List.foldl_cons]
          rw [ihp (rotateRightEdge acc p.1 p.2) (isBST_rotateRightEdge hacc p.1 p.2)
            (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
          rw [projL_rotateRightEdge L hacc hp12]
          simp [not_le.mpr hpL]
      have hpairs_gt:∀ p ∈ (a,b) :: adjacentPairs rest,p.1 < p.2 ∧ L < p.2:=by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hprest
        · exact ⟨hab,hgt⟩
        · have hpair_adj:∀ {ys:List α},ys.Pairwise (· < ·) →
              ∀ q ∈ adjacentPairs ys,q.1 < q.2 ∧ q.2 ∈ ys:=by
            intro ys
            induction ys using List.twoStepInduction with
            | nil => intro _ q hq; simp [adjacentPairs] at hq
            | singleton _ => intro _ q hq; simp [adjacentPairs] at hq
            | cons_cons u v ws ihw _ =>
              intro hys q hq
              obtain ⟨huv,hvw⟩:=List.pairwise_cons.mp hys
              rcases List.mem_cons.mp hq with rfl | hqw
              · exact ⟨huv v List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩
              · obtain ⟨h1,h2⟩:=ihw (List.pairwise_cons.mp hvw).2 q hqw
                exact ⟨h1,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩
          obtain ⟨hq12,hq2⟩:=hpair_adj hrest_sort' p hprest
          exact ⟨hq12,lt_trans hgt (hb_rest p.2 hq2)⟩
      have hb_dec:decide (b ≤ L) = false:=decide_eq_false hbL
      have hlhs_nil:adjacentPairs ((a :: b :: rest).filter (fun x => decide (x ≤ L))) = []:=by
        simp only [List.filter_cons,hb_dec,Bool.false_eq_true,↓reduceIte]
        rw [hrest_nil]
        cases decide (a ≤ L) <;> rfl
      have hrhs_nil:(adjacentPairs (a :: b :: rest)).filter (fun p => decide (p.1 ≤ L ∧ p.2 ≤ L)) = []:=by
        have hab_dec:decide ((a,b).1 ≤ L ∧ (a,b).2 ≤ L) = false:=
          decide_eq_false (fun h => hbL h.2)
        change ((a,b) :: adjacentPairs rest).filter (fun p => decide (p.1 ≤ L ∧ p.2 ≤ L)) = []
        simp only [List.filter_cons,hab_dec,Bool.false_eq_true,↓reduceIte]
        exact hadj_nil
      refine ⟨by rw [hlhs_nil,hrhs_nil],?_⟩
      rw [hlhs_nil]
      exact hfold_noop ((a,b) :: adjacentPairs rest) cur hcur hpairs_gt
noncomputable def injectVLKey? {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (i:Fin m):Option ℝ:=
  open Classical in
  match asn.opsR i with
  | .inject z => if z ≤ asn.Lm then some z else none
  | _ => none
noncomputable def tailInjectKeysR {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (k:ℕ):List ℝ:=
  ((List.finRange m).drop k).filterMap (injectVLKey? asn)
theorem drop_finRange_cons {m k:ℕ} (hk:k < m) :
    (List.finRange m).drop k = ⟨k,hk⟩ :: (List.finRange m).drop (k + 1):=by
  have hlen:k < (List.finRange m).length:=by simp [hk]
  rw [List.drop_eq_getElem_cons hlen]
  simp
theorem mem_drop_finRange {m:ℕ} :
    ∀ (k:ℕ) {j:Fin m},j ∈ (List.finRange m).drop k → k ≤ j.val:=by
  intro k
  obtain ⟨d,hd⟩:∃ d,m - k = d:=⟨m - k,rfl⟩
  induction d generalizing k with
  | zero =>
    intro j hj
    have hle:(List.finRange m).length ≤ k:=by simp; omega
    rw [List.drop_eq_nil_of_le hle] at hj
    cases hj
  | succ d ih =>
    intro j hj
    have hk:k < m:=by omega
    rw [drop_finRange_cons hk,List.mem_cons] at hj
    rcases hj with rfl | hj'
    · exact le_rfl
    · exact le_trans (Nat.le_succ k) (ih (k + 1) (by omega) hj')
theorem mem_tailInjectKeysR_props {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) {k:ℕ} {z:ℝ}
    (hz:z ∈ tailInjectKeysR asn k) :
    z ∈ asn.VL ∧ ∃ j:Fin m,k ≤ j.val ∧ asn.opsR j = .inject z ∧ z ≤ asn.Lm:=by
  open Classical in
  unfold tailInjectKeysR at hz
  rw [List.mem_filterMap] at hz
  obtain ⟨j,hj_drop,hj_eq⟩:=hz
  have hkj:k ≤ j.val:=mem_drop_finRange k hj_drop
  unfold injectVLKey? at hj_eq
  rcases hop:asn.opsR j with _ | _ | _ | z' <;> rw [hop] at hj_eq <;> simp at hj_eq
  obtain ⟨hzL,rfl⟩:=hj_eq
  have hz_mem_succ:z' ∈ asn.treeAt j.succ:=by
    unfold ThreeWayKeyAssignment.treeAt
    rw [dequeSeq_succ asn.T0 asn.opsR j,hop]
    exact .here
  have hz_VL:z' ∈ asn.VL:=
    Finset.mem_filter.mpr ⟨asn.hActiveSub j.succ ((mem_keyFinset_iff _ z').mpr hz_mem_succ),hzL⟩
  exact ⟨hz_VL,j,hkj,hop,hzL⟩
noncomputable def tailRanks {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (k:ℕ):List ℕ:=
  (tailInjectKeysR asn k).map (rankVL asn)
noncomputable def simU {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (s:Fin (m + 1)):BinaryTree ℕ:=
  (asn.U s).map (rankVL asn)
noncomputable def simTreeAt {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (s:Fin (m + 1)):BinaryTree ℕ:=
  rightSpineConcat (simU asn s) (rightChain (tailRanks asn s.val))
theorem pairwise_tailInjectKeysR {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (k:ℕ) :
    (tailInjectKeysR asn k).Pairwise (· < ·):=by
  open Classical in
  obtain ⟨d,hd⟩:∃ d,m - k = d:=⟨m - k,rfl⟩
  induction d generalizing k with
  | zero =>
    have hle:(List.finRange m).length ≤ k:=by simp; omega
    simp [tailInjectKeysR,List.drop_eq_nil_of_le hle]
  | succ d ih =>
    have hk:k < m:=by omega
    let ik:Fin m:=⟨k,hk⟩
    have hih:=ih (k + 1) (by omega)
    unfold tailInjectKeysR
    rw [drop_finRange_cons hk,List.filterMap_cons]
    cases hinj:injectVLKey? asn ik with
    | none => exact hih
    | some z =>
      simp only [List.pairwise_cons]
      refine ⟨?_,hih⟩
      intro z' hz'
      obtain ⟨_,j,hkj,hop_j,hz'L⟩:=mem_tailInjectKeysR_props asn hz'
      unfold injectVLKey? at hinj
      rcases hop_ik:asn.opsR ik with _ | _ | _ | z0 <;> rw [hop_ik] at hinj <;> simp at hinj
      obtain ⟨hzL,rfl⟩:=hinj
      have hz_succ:z0 ∈ asn.treeAt ik.succ:=by
        unfold ThreeWayKeyAssignment.treeAt
        rw [dequeSeq_succ asn.T0 asn.opsR ik,hop_ik]
        exact .here
      have hz_U:z0 ∈ asn.U ik.succ:=
        (mem_projL_iff asn.Lm (asn.hBST ik.succ) z0).mpr ⟨hz_succ,hzL⟩
      exact lt_of_mem_U_before_inject asn j z' hop_j hz'L ik.succ (by dsimp [ik]; omega) z0 hz_U
theorem simTreeAt_props {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (s:Fin (m + 1)) :
    (simU asn s).IsBST ∧
    (simTreeAt asn s).IsBST ∧
    keyFinset (simTreeAt asn s) ⊆ Finset.Icc 1 (popCount ops):=by
  have hmono:∀ x ∈ (asn.VL:Set ℝ),∀ y ∈ (asn.VL:Set ℝ),x < y → rankVL asn x < rankVL asn y:=
    fun x hx y hy hxy => rankVL_lt_of_lt asn hx hy hxy
  have hU_S:∀ x ∈ asn.U s,x ∈ (asn.VL:Set ℝ):=
    fun x hx => mem_VL_of_mem_U asn s hx
  have hsimU_bst:(simU asn s).IsBST:=
    isBST_map_of_strictMonoOn hmono (isBST_projL asn.Lm (asn.hBST s)) hU_S
  have htail_sort:(tailRanks asn s.val).Pairwise (· < ·):=by
    have hsortR:=pairwise_tailInjectKeysR asn s.val
    have hmemR:∀ z ∈ tailInjectKeysR asn s.val,z ∈ asn.VL:=
      fun z hz => (mem_tailInjectKeysR_props asn hz).1
    unfold tailRanks
    clear hU_S hsimU_bst
    generalize tailInjectKeysR asn s.val = zs at hsortR hmemR
    induction zs with
    | nil => simp
    | cons a as ih =>
      obtain ⟨ha_lt,has_sort⟩:=List.pairwise_cons.mp hsortR
      simp only [List.map_cons,List.pairwise_cons,List.mem_map]
      refine ⟨?_,ih has_sort (fun z hz => hmemR z (List.mem_cons_of_mem _ hz))⟩
      rintro _ ⟨b,hb,rfl⟩
      exact rankVL_lt_of_lt asn (hmemR a List.mem_cons_self)
        (hmemR b (List.mem_cons_of_mem _ hb)) (ha_lt b hb)
  have hchain_bst:(rightChain (tailRanks asn s.val)).IsBST:=isBST_rightChain htail_sort
  have hcross:∀ u ∈ simU asn s,∀ w ∈ rightChain (tailRanks asn s.val),u < w:=by
    intro u hu w hw
    obtain ⟨uR,huR,rfl⟩:=(mem_map_iff (rankVL asn) (asn.U s) u).mp hu
    rw [mem_rightChain_iff,tailRanks,List.mem_map] at hw
    obtain ⟨zR,hzR,rfl⟩:=hw
    obtain ⟨hz_VL,j,hsz,hop_j,hzL⟩:=mem_tailInjectKeysR_props asn hzR
    exact rankVL_lt_of_lt asn (mem_VL_of_mem_U asn s huR) hz_VL
      (lt_of_mem_U_before_inject asn j zR hop_j hzL s hsz uR huR)
  refine ⟨hsimU_bst,isBST_rightSpineConcat hsimU_bst hchain_bst hcross,?_⟩
  intro w hw
  rw [mem_keyFinset_iff,simTreeAt,mem_rightSpineConcat_iff] at hw
  rw [Finset.mem_Icc]
  rcases hw with hu | hc
  · obtain ⟨uR,huR,rfl⟩:=(mem_map_iff _ _ _).mp hu
    exact rankVL_bounds asn (mem_VL_of_mem_U asn s huR)
  · rw [mem_rightChain_iff,tailRanks,List.mem_map] at hc
    obtain ⟨zR,hzR,rfl⟩:=hc
    exact rankVL_bounds asn (mem_tailInjectKeysR_props asn hzR).1
theorem simTreeAt_last_eq_nil {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) :
    simTreeAt asn (Fin.last m) = .nil:=by
  have htail_nil:tailRanks asn (Fin.last m).val = []:=by
    unfold tailRanks tailInjectKeysR
    rw [List.drop_eq_nil_of_le (by simp)]
    rfl
  have hU_nil:asn.U (Fin.last m) = .nil:=by
    apply BinaryTree.eq_nil_of_toKeyList_eq_nil
    cases hkl:(asn.U (Fin.last m)).toKeyList with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hx_U:x ∈ asn.U (Fin.last m):=
        BinaryTree.mem_iff_mem_toKeyList.mpr (by rw [hkl]; exact List.mem_cons_self)
      obtain ⟨hx_tree,hxL⟩:=(mem_projL_iff asn.Lm (asn.hBST (Fin.last m)) x).mp hx_U
      open Classical in
      have hx_surv:x ∈ keyFinset (dequeSeq asn.T0 asn.opsR (Fin.last m)):=
        (mem_keyFinset_iff _ x).mpr hx_tree
      rw [asn.hSurviving,Finset.mem_filter] at hx_surv
      exact absurd hxL (not_le.mpr hx_surv.2.1)
  unfold simTreeAt simU
  rw [hU_nil,htail_nil]
  rfl
abbrev Ty_lem_3_2:Prop:=
  ∀ {α:Type} [LinearOrder α] (t:BinaryTree α),t.IsBST → t ≠ .nil →
    (let k:=(leftSpine t).length - 1
     let r:=k / 2
     (leftSpine t).length = k + 1 ∧
       (k = 2 * r ∨ k = 2 * r + 1) ∧
       (popCascadePairs t).length = r ∧
       popCost t = (k:ℝ) ∧
       SplayTree.pop t = popCascade t) ∧
    (let k':=(rightSpineBottomUp t).length - 1
     let r':=k' / 2
     (rightSpineBottomUp t).length = k' + 1 ∧
       (k' = 2 * r' ∨ k' = 2 * r' + 1) ∧
       (ejectCascadePairs t).length = r' ∧
       ejectCost t = (k':ℝ) ∧
       SplayTree.eject t = ejectCascade t)
def flipTree {β γ:Type} (neg:β → γ):BinaryTree β → BinaryTree γ
  | .nil => .nil
  | .node k l r => .node (neg k) (flipTree neg r) (flipTree neg l)
def flipFrame {β γ:Type} (neg:β → γ) (f:Frame β):Frame γ:=
  { dir:=f.dir.flip,key:=neg f.key,sibling:=flipTree neg f.sibling }
def flipOp {β γ:Type} (neg:β → γ):DequeOp β → DequeOp γ
  | .pop => .eject
  | .push x => .inject (neg x)
  | .eject => .pop
  | .inject x => .push (neg x)
theorem antiMono_props {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x) :
    Function.Injective neg ∧
    (∀ x y:β,neg x = neg y ↔ x = y) ∧
    (∀ x y:β,neg x ≤ neg y ↔ y ≤ x):=by
  have hinj:Function.Injective neg:=by
    intro x y hxy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact absurd ((hanti y x).mpr hlt) (by rw [hxy]; exact lt_irrefl _)
    · exact heq
    · exact absurd ((hanti x y).mpr hgt) (by rw [hxy]; exact lt_irrefl _)
  refine ⟨hinj,fun x y => hinj.eq_iff,fun x y => ?_⟩
  rw [← not_lt,hanti,not_lt]
theorem flipTree_eq_nil_iff {β γ:Type} (neg:β → γ) (t:BinaryTree β) :
    flipTree neg t = .nil ↔ t = .nil:=by
  cases t <;> simp [flipTree]
theorem num_nodes_flipTree {β γ:Type} (neg:β → γ) (t:BinaryTree β) :
    (flipTree neg t).num_nodes = t.num_nodes:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr =>
    show 1 + (flipTree neg r).num_nodes + (flipTree neg l).num_nodes = 1 + l.num_nodes + r.num_nodes
    omega
theorem toKeyList_flipTree {β γ:Type} (neg:β → γ) (t:BinaryTree β) :
    (flipTree neg t).toKeyList = (t.toKeyList.map neg).reverse:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr =>
    simp [flipTree,BinaryTree.toKeyList_node,ihl,ihr,List.map_append,
      List.reverse_append,List.append_assoc]
theorem mem_flipTree_iff {β γ:Type} (neg:β → γ) (t:BinaryTree β) (y:γ) :
    y ∈ flipTree neg t ↔ ∃ x ∈ t,neg x = y:=by
  rw [BinaryTree.mem_iff_mem_toKeyList,toKeyList_flipTree,List.mem_reverse,List.mem_map]
  simp [BinaryTree.mem_iff_mem_toKeyList]
theorem keyFinset_flipTree {β γ:Type} [DecidableEq β] [DecidableEq γ]
    (neg:β → γ) (t:BinaryTree β) :
    keyFinset (flipTree neg t) = (keyFinset t).image neg:=by
  ext y
  simp [mem_keyFinset_iff,mem_flipTree_iff]
theorem isBST_flipTree {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    {t:BinaryTree β} (ht:t.IsBST) :
    (flipTree neg t).IsBST:=by
  rw [SplayTree.IsBST_iff_toKeyList_sorted,toKeyList_flipTree,List.pairwise_reverse]
  have hsort:=(SplayTree.IsBST_iff_toKeyList_sorted t).mp ht
  clear ht
  generalize t.toKeyList = kl at hsort
  induction kl with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha_lt,has_sort⟩:=List.pairwise_cons.mp hsort
    simp only [List.map_cons,List.pairwise_cons,List.mem_map]
    refine ⟨?_,ih has_sort⟩
    rintro _ ⟨b,hb,rfl⟩
    exact (hanti b a).mpr (ha_lt b hb)
theorem minKey_flipTree {β γ:Type} (neg:β → γ) :
    ∀ t:BinaryTree β,(flipTree neg t).minKey? = t.maxKey?.map neg
  | .nil => rfl
  | .node k l r => by
    simp only [flipTree,BinaryTree.minKey?,BinaryTree.maxKey?,minKey_flipTree neg r]
    cases r.maxKey? <;> rfl
theorem maxKey_flipTree {β γ:Type} (neg:β → γ) :
    ∀ t:BinaryTree β,(flipTree neg t).maxKey? = t.minKey?.map neg
  | .nil => rfl
  | .node k l r => by
    simp only [flipTree,BinaryTree.maxKey?,BinaryTree.minKey?,maxKey_flipTree neg l]
    cases l.minKey? <;> rfl
theorem map_unit_flipTree {β γ:Type} (neg:β → γ) :
    ∀ t:BinaryTree β,(flipTree neg t).map (fun _ => ()) = (t.map (fun _ => ())).mirror
  | .nil => rfl
  | .node k l r => by
    show BinaryTree.node () ((flipTree neg r).map (fun _ => ())) ((flipTree neg l).map (fun _ => ())) =
      BinaryTree.node () ((r.map (fun _ => ())).mirror) ((l.map (fun _ => ())).mirror)
    rw [map_unit_flipTree neg r,map_unit_flipTree neg l]
theorem leftSpine_flipTree {β γ:Type} (neg:β → γ) :
    ∀ t:BinaryTree β,leftSpine (flipTree neg t) = (rightSpineBottomUp t).map neg
  | .nil => rfl
  | .node k l r => by
    unfold rightSpineBottomUp
    show leftSpine (flipTree neg r) ++ [neg k] = ((k :: rightSpine r).reverse).map neg
    rw [List.reverse_cons,List.map_append]
    change leftSpine (flipTree neg r) ++ [neg k] = (rightSpineBottomUp r).map neg ++ [neg k]
    rw [leftSpine_flipTree neg r]
theorem popCascadePairs_flipTree {β γ:Type} (neg:β → γ) (t:BinaryTree β) :
    popCascadePairs (flipTree neg t) = (ejectCascadePairs t).map (fun p => (neg p.1,neg p.2)):=by
  unfold popCascadePairs ejectCascadePairs
  rw [leftSpine_flipTree,tail_map,adjacentPairs_map]
theorem flipTree_bringUp {β γ:Type} (neg:β → γ) (d:Dir) (t:BinaryTree β) :
    flipTree neg (d.bringUp t) = d.flip.bringUp (flipTree neg t):=by
  cases d <;> rcases t with _ | ⟨k,_ | ⟨lk,ll,lr⟩,_ | ⟨rk,rl,rr⟩⟩ <;> rfl
theorem flipTree_attach {β γ:Type} (neg:β → γ) (c:BinaryTree β) (f:Frame β) :
    flipTree neg (f.attach c) = (flipFrame neg f).attach (flipTree neg c):=by
  cases f with
  | mk d k s => cases d <;> rfl
theorem flipTree_applyChild_bringUp {β γ:Type} (neg:β → γ)
    (d₁ d₂:Dir) (t:BinaryTree β) :
    flipTree neg (applyChild d₁ d₂.bringUp t) =
      applyChild d₁.flip d₂.flip.bringUp (flipTree neg t):=by
  rcases t with _ | ⟨k,l,r⟩
  · cases d₁ <;> rfl
  · cases d₁ <;> simp [applyChild,Dir.flip,flipTree,flipTree_bringUp]
theorem flipFrame_dir {β γ:Type} (neg:β → γ) (f:Frame β) :
    (flipFrame neg f).dir = f.dir.flip:=by
  cases f; rfl
theorem flipTree_splayUp {β γ:Type} (neg:β → γ) (c:BinaryTree β) (path:List (Frame β)) :
    flipTree neg (splayUp c path) = splayUp (flipTree neg c) (path.map (flipFrame neg)):=by
  induction c,path using splayUp_induction with
  | nil c => rfl
  | single c f =>
    simp [splayUp,flipTree_attach,flipTree_bringUp,flipFrame_dir]
  | step c f1 f2 rest ih =>
    have hdir:((flipFrame neg f1).dir = (flipFrame neg f2).dir) ↔ (f1.dir = f2.dir):=by
      rw [flipFrame_dir,flipFrame_dir]
      cases f1.dir <;> cases f2.dir <;> decide
    simp only [List.map_cons,splayUp,hdir]
    split_ifs with h
    · rw [ih,flipTree_bringUp,flipTree_bringUp,flipTree_attach,flipTree_attach,flipFrame_dir]
    · rw [ih,flipTree_bringUp,flipTree_applyChild_bringUp,flipTree_attach,flipTree_attach,
        flipFrame_dir,flipFrame_dir]
theorem descend_go_flipTree {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    (q:β) (t:BinaryTree β) (acc:List (Frame β)) :
    descend.go (neg q) (flipTree neg t) (acc.map (flipFrame neg)) =
      (flipTree neg (descend.go q t acc).1,(descend.go q t acc).2.map (flipFrame neg)):=by
  have heq_iff:=(antiMono_props hanti).2.1
  induction t generalizing acc with
  | nil => rfl
  | node k l r ihl ihr =>
    unfold descend.go
    simp only [flipTree,heq_iff q k,hanti q k]
    by_cases hqk:q = k
    · simp only [hqk,↓reduceIte]
      rfl
    · simp only [hqk,↓reduceIte]
      by_cases hlt:q < k
      · have hnot_gt:¬ (k < q):=not_lt.mpr (le_of_lt hlt)
        simp only [hlt,hnot_gt,↓reduceIte]
        exact ihl ({ dir:=.L,key:=k,sibling:=r } :: acc)
      · have hgt:k < q:=lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hqk)
        simp only [hlt,hgt,↓reduceIte]
        exact ihr ({ dir:=.R,key:=k,sibling:=l } :: acc)
theorem descend_flipTree {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    (t:BinaryTree β) (q:β) :
    descend (flipTree neg t) (neg q) =
      (flipTree neg (descend t q).1,(descend t q).2.map (flipFrame neg)):=
  descend_go_flipTree hanti q t []
theorem splay_flipTree {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    (t:BinaryTree β) (q:β) :
    splay (flipTree neg t) (neg q) = flipTree neg (splay t q):=by
  unfold splay
  rw [descend_flipTree hanti t q]
  rcases h:descend t q with ⟨c,path⟩
  cases c with
  | nil =>
    cases path with
    | nil => rfl
    | cons f rest =>
      simp [flipTree,flipTree_splayUp,flipTree_attach]
  | node k l r =>
    simp [flipTree,flipTree_splayUp]
theorem splay_cost_flipTree {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    (t:BinaryTree β) (q:β) :
    splay.cost (flipTree neg t) (neg q) = splay.cost t q:=by
  unfold splay.cost
  rw [descend_flipTree hanti t q]
  rcases h:descend t q with ⟨c,path⟩
  cases c with
  | nil =>
    cases path with
    | nil => rfl
    | cons f rest => simp [flipTree]
  | node k l r =>
    simp [flipTree]
theorem pop_flipTree {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    (t:BinaryTree β) :
    SplayTree.pop (flipTree neg t) = flipTree neg (SplayTree.eject t):=by
  unfold SplayTree.pop SplayTree.eject
  rw [minKey_flipTree]
  cases t.maxKey? with
  | none => rfl
  | some k =>
    dsimp only [Option.map]
    rw [splay_flipTree hanti t k]
    cases splay t k <;> rfl
theorem eject_flipTree {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    (t:BinaryTree β) :
    SplayTree.eject (flipTree neg t) = flipTree neg (SplayTree.pop t):=by
  unfold SplayTree.eject SplayTree.pop
  rw [maxKey_flipTree]
  cases t.minKey? with
  | none => rfl
  | some k =>
    dsimp only [Option.map]
    rw [splay_flipTree hanti t k]
    cases splay t k <;> rfl
theorem flipOp_step {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    (t:BinaryTree β) (op:DequeOp β) :
    (flipOp neg op).step (flipTree neg t) = flipTree neg (op.step t):=by
  cases op with
  | pop => exact eject_flipTree hanti t
  | push x => rfl
  | eject => exact pop_flipTree hanti t
  | inject x => rfl
theorem flipOp_cost {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    (t:BinaryTree β) (op:DequeOp β) :
    (flipOp neg op).cost (flipTree neg t) = op.cost t:=by
  cases op with
  | pop =>
    simp only [flipOp,DequeOp.cost,ejectCost,popCost,maxKey_flipTree]
    cases t.minKey? with
    | none => rfl
    | some k => exact splay_cost_flipTree hanti t k
  | push _ => rfl
  | eject =>
    simp only [flipOp,DequeOp.cost,popCost,ejectCost,minKey_flipTree]
    cases t.maxKey? with
    | none => rfl
    | some k => exact splay_cost_flipTree hanti t k
  | inject _ => rfl
theorem flipOp_valid {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    (t:BinaryTree β) (op:DequeOp β) :
    (flipOp neg op).Valid (flipTree neg t) ↔ op.Valid t:=by
  cases op with
  | pop => simp [flipOp,DequeOp.Valid,flipTree_eq_nil_iff]
  | push x =>
    simp only [flipOp,DequeOp.Valid,mem_flipTree_iff]
    constructor
    · intro h k hk
      exact (hanti k x).mp (h (neg k) ⟨k,hk,rfl⟩)
    · rintro h _ ⟨k,hk,rfl⟩
      exact (hanti k x).mpr (h k hk)
  | eject => simp [flipOp,DequeOp.Valid,flipTree_eq_nil_iff]
  | inject x =>
    simp only [flipOp,DequeOp.Valid,mem_flipTree_iff]
    constructor
    · intro h k hk
      exact (hanti x k).mp (h (neg k) ⟨k,hk,rfl⟩)
    · rintro h _ ⟨k,hk,rfl⟩
      exact (hanti x k).mpr (h k hk)
theorem dequeSeq_flipTree {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    {m:ℕ} (init:BinaryTree β) (ops:Fin m → DequeOp β) (s:Fin (m + 1)) :
    dequeSeq (flipTree neg init) (fun i => flipOp neg (ops i)) s =
      flipTree neg (dequeSeq init ops s):=by
  rcases s with ⟨k,hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt:k < m:=Nat.lt_of_succ_lt_succ hk
    let ik:Fin m:=⟨k,hk_lt⟩
    have hik_cs:ik.castSucc = ⟨k,Nat.lt_of_succ_lt hk⟩:=rfl
    change dequeSeq (flipTree neg init) (fun i => flipOp neg (ops i)) ik.succ =
      flipTree neg (dequeSeq init ops ik.succ)
    rw [dequeSeq_succ,dequeSeq_succ,hik_cs,ih (Nat.lt_of_succ_lt hk),flipOp_step hanti]
theorem validDequeSeq_flipTree {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    {m:ℕ} (init:BinaryTree β) (ops:Fin m → DequeOp β) :
    ValidDequeSeq (flipTree neg init) (fun i => flipOp neg (ops i)) ↔ ValidDequeSeq init ops:=by
  unfold ValidDequeSeq
  constructor <;> intro h i
  · have hi:=h i
    rwa [dequeSeq_flipTree hanti,flipOp_valid hanti] at hi
  · rw [dequeSeq_flipTree hanti,flipOp_valid hanti]
    exact h i
theorem dequeSequenceCost_flipTree {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    {m:ℕ} (init:BinaryTree β) (ops:Fin m → DequeOp β) :
    dequeSequenceCost (flipTree neg init) (fun i => flipOp neg (ops i)) =
      dequeSequenceCost init ops:=by
  unfold dequeSequenceCost
  apply Finset.sum_congr rfl
  intro i _
  rw [dequeSeq_flipTree hanti,flipOp_cost hanti]
theorem isPop_flipOp {β γ:Type} (neg:β → γ) (op:DequeOp β) :
    (flipOp neg op).isPop = op.isEject:=by
  cases op <;> rfl
theorem isEject_flipOp {β γ:Type} (neg:β → γ) (op:DequeOp β) :
    (flipOp neg op).isEject = op.isPop:=by
  cases op <;> rfl
theorem popCount_flipOp {β γ:Type} (neg:β → γ) {m:ℕ} (ops:Fin m → DequeOp β) :
    popCount (fun i => flipOp neg (ops i)) = ejectCount ops:=by
  simp [popCount,ejectCount,isPop_flipOp]
theorem ejectCount_flipOp {β γ:Type} (neg:β → γ) {m:ℕ} (ops:Fin m → DequeOp β) :
    ejectCount (fun i => flipOp neg (ops i)) = popCount ops:=by
  simp [popCount,ejectCount,isEject_flipOp]
theorem filterMap_optionMap {α β γ:Type} (f:α → Option β) (g:β → γ) :
    ∀ xs:List α,xs.filterMap (fun a => (f a).map g) = (xs.filterMap f).map g
  | [] => rfl
  | a :: xs => by
    simp only [List.filterMap_cons]
    cases f a <;> simp [filterMap_optionMap f g xs]
theorem popDeletedKeys_flipTree {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    {m:ℕ} (init:BinaryTree β) (ops:Fin m → DequeOp β) :
    popDeletedKeys (flipTree neg init) (fun i => flipOp neg (ops i)) =
      (ejectDeletedKeys init ops).map neg:=by
  unfold popDeletedKeys ejectDeletedKeys
  rw [← filterMap_optionMap]
  congr 1
  ext i
  simp only [isPop_flipOp,dequeSeq_flipTree hanti,minKey_flipTree]
  cases (ops i).isEject <;> rfl
theorem ejectDeletedKeys_flipTree {β γ:Type} [LinearOrder β] [LinearOrder γ]
    {neg:β → γ} (hanti:∀ x y:β,neg x < neg y ↔ y < x)
    {m:ℕ} (init:BinaryTree β) (ops:Fin m → DequeOp β) :
    ejectDeletedKeys (flipTree neg init) (fun i => flipOp neg (ops i)) =
      (popDeletedKeys init ops).map neg:=by
  unfold ejectDeletedKeys popDeletedKeys
  rw [← filterMap_optionMap]
  congr 1
  ext i
  simp only [isEject_flipOp,dequeSeq_flipTree hanti,maxKey_flipTree]
  cases (ops i).isPop <;> rfl
theorem list_toFinset_map {α β:Type} [DecidableEq α] [DecidableEq β] (f:α → β) (xs:List α) :
    (xs.map f).toFinset = xs.toFinset.image f:=by
  ext y; simp
theorem popCount_add_ejectCount_le {α:Type} {m:ℕ} (ops:Fin m → DequeOp α) :
    popCount ops + ejectCount ops ≤ m:=by
  unfold popCount ejectCount
  have hdisj:Disjoint
      (Finset.univ.filter (fun i:Fin m => (ops i).isPop))
      (Finset.univ.filter (fun i:Fin m => (ops i).isEject)):=by
    rw [Finset.disjoint_filter]
    intro i _ hp he
    rcases h:ops i with _ | _ | _ | _ <;> simp_all [DequeOp.isPop,DequeOp.isEject]
  rw [← Finset.card_union_of_disjoint hdisj]
  exact le_trans (Finset.card_le_univ _) (by simp)
end EmptyingSimInternal
end Solution.EmptyingMod1
end
/- BEGIN source module Splay.CompilerNative -/
section
variable {α β γ:Type _}
namespace DequeSplay
namespace Tree
def minKey:Tree → Option Nat
  | .nil => none
  | .node x .nil _ => some x
  | .node _ l@(.node ..) _ => l.minKey
def Above (lo:Nat) (t:Tree):=∀x∈t.inorder,lo≤ x
@[simp] theorem above_nil (lo:Nat):Above lo .nil:=by simp [Above,inorder]
@[simp] theorem above_node_iff {lo x:Nat} {a b:Tree} :
    Above lo (.node x a b) ↔ lo≤ x ∧ Above lo a ∧ Above lo b:=by
  simp only [Above,inorder,List.mem_append,List.mem_cons]
  constructor
  · intro f
    exact ⟨f x (Or.inr (Or.inl rfl)),fun v h=> f v (Or.inl h),fun v h=> f v (Or.inr (Or.inr h))⟩
  · rintro ⟨e,l,r⟩ v (h|h|h)
    · exact l v h
    · exact h ▸ e
    · exact r v h
theorem Above.lower {a b:Nat} {t:Tree} (h:Above b t) (lt:a≤ b):Above a t:=
  fun x m=> Nat.le_trans lt (h x m)
end Tree
inductive NativeStep:Tree → Op → Tree → Prop
  | push {x:Nat} {t:Tree} (small:∀v∈t.inorder,x< v) :
      NativeStep t (.push x) (.node x .nil t)
  | pushMax {x:Nat} {t:Tree} (big:∀v∈t.inorder,v< x) :
      NativeStep t (.pushMax x) (.node x t .nil)
  | shift (p y:Nat) (a b c:Tree) :
      NativeStep (.node p a (.node y b c)) (.shift y) (.node y (.node p a b) c)
  | pop {x:Nat} {t:Tree} (min:t.minKey=some x) :
      NativeStep t (.pop x) t.pop
inductive NativeRun:Tree → List Op → Tree → Prop
  | nil (t:Tree):NativeRun t [] t
  | cons {s t u:Tree} {a:Op} {w:List Op} :
      NativeStep s a t → NativeRun t w u → NativeRun s (a::w) u
theorem NativeRun.append {s t u:Tree} {w q:List Op}
    (h:NativeRun s w t) (g:NativeRun t q u):NativeRun s (w++q) u:=by
  induction h with
  | nil => exact g
  | cons step _ ih => exact .cons step (ih g)
namespace NativeStep
theorem singleton {a b:Tree} {op:Op} (h:NativeStep a op b) :
    NativeRun a [op] b:=.cons h (.nil _)
end NativeStep
end DequeSplay
end
/- BEGIN source module Splay.NativeInventory -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace Forest
def rename (f:Nat→ Nat):Forest→ Forest
  | .nil => .nil
  | .cons x C r => .cons (f x) (C.rename f) (r.rename f)
@[simp] theorem rename_append (f:Nat→ Nat) (a b:Forest) :
    (a++b).rename f = a.rename f ++ b.rename f:=by
  induction a <;> simp_all [rename]
@[simp] theorem rename_one (f:Nat→ Nat) (x:Nat) (C:Forest) :
    (one x C).rename f = one (f x) (C.rename f):=rfl
@[simp] theorem rename_labels (f:Nat→ Nat) (s:Forest) :
    (s.rename f).labels=s.labels.map f:=by
  induction s <;> simp_all [labels,rename]
@[simp] theorem rename_roots (f:Nat→ Nat) (s:Forest) :
    (s.rename f).roots=s.roots.map f:=by
  induction s <;> simp_all [roots,rename]
@[simp] theorem rename_pairs (f:Nat→ Nat) (s:Forest) :
    (s.rename f).pairOff=s.pairOff.rename f:=by
  induction s using pairOff.induct <;> simp_all [pairOff,rename,one]
@[simp] theorem rename_links (f:Nat→ Nat) (s:Forest) :
    (s.rename f).links=s.links.map (fun p=>(f p.1,f p.2)):=by
  induction s using pairOff.induct <;> simp_all [links,rename]
theorem rename_congr {f g:Nat→ Nat} (s:Forest) (eq:∀x∈s.labels,f x=g x) :
    s.rename f=s.rename g:=by
  induction s with
  | nil => rfl
  | cons x C rest ih jh =>
    have atX:=eq x (by simp [labels])
    have hC:=ih (fun y m=> eq y (by simp [labels,m]))
    have hr:=jh (fun y m=> eq y (by simp [labels,m]))
    simp only [rename,atX,hC,hr]
end Forest
namespace Tree
theorem inorder_of_node_ne (x:Nat) (l r:Tree):(node x l r).inorder≠[]:=by simp [inorder]
theorem minKey_inorder (t:Tree):t.minKey=t.inorder.head?:=by
  induction t with
  | nil => simp [minKey,inorder]
  | node x l r ih _ =>
    cases l with
    | nil => simp [minKey,inorder]
    | node a A B =>
      rw [minKey,inorder]
      change (node a A B).minKey = ((node a A B).inorder ++ x::r.inorder).head?
      rw [ih]; cases eq:(node a A B).inorder with
      | nil => exact (inorder_of_node_ne a A B eq).elim
      | cons => rfl
theorem min_pop_inorder {t:Tree} {x:Nat} (m:t.minKey=some x) :
    t.inorder=x::t.pop.inorder:=by
  have forestLaw:∀s:Forest,s.labels.head?=some x →
      s.labels=x::s.pop.labels:=by
    intro s h
    cases s with
    | nil => simp [labels] at h
    | cons k C rest =>
      simp only [labels,List.head?_cons,Option.some.injEq] at h
      subst k
      simp [labels,pop]
  rw [minKey_inorder,←encode_labels] at m
  have law:=forestLaw (encode t) m
  rw [←tree_inorder (encode t).pop,tree_pop,tree_encode,encode_labels] at law
  exact law
def Ordered (t:Tree):=t.inorder.Pairwise (·<·)
def applyOp (t:Tree):Op → Tree
  | .push x => .node x .nil t
  | .pushMax x => .node x t .nil
  | .shift _ => t.shift
  | .pop _ => t.pop
end Tree
namespace NativeStep
theorem eval {s t:Tree} {op:Op} (h:NativeStep s op t):s.applyOp op=t:=by cases h <;> rfl
theorem ordered {s t:Tree} {op:Op} (h:NativeStep s op t) (ord:s.Ordered):t.Ordered:=by
  cases h with
  | push small => exact List.pairwise_cons.mpr ⟨small,ord⟩
  | pushMax big =>
    change (_++[_]).Pairwise _
    exact List.pairwise_append.mpr ⟨ord,by simp,fun a ma b mb=> by simpa using (List.mem_singleton.mp mb) ▸ big a ma⟩
  | shift => simpa only [Tree.Ordered,Tree.inorder,List.append_assoc,List.cons_append] using ord
  | pop m =>
    have d:=Tree.min_pop_inorder m
    unfold Tree.Ordered at ord
    rw [d] at ord
    exact (List.pairwise_cons.mp ord).2
end NativeStep
def Op.rename (f:Nat → Nat):Op→ Op
  | .push x => .push (f x)
  | .pushMax x => .pushMax (f x)
  | .shift x => .shift (f x)
  | .pop x => .pop (f x)
end DequeSplay
end
/- BEGIN source module Splay.RootPreparation -/
section
variable {α β γ:Type _}
namespace DequeSplay
namespace RootPreparation
open Tree
def rightDepth:Tree → Nat
  | .nil => 0
  | .node _ _ r => r |> rightDepth |> Nat.succ
theorem depth_le (t:Tree):rightDepth t≤ t.inorder.length:=by
  induction t with
  | nil => exact Nat.le_refl _
  | node x a b _ ih => simp [rightDepth,Tree.inorder];omega
def births:List Op → List Nat
  | [] => []
  | .push x :: w | .pushMax x :: w => x::births w
  | _::w => births w
@[simp] theorem births_append (w q:List Op):births (w++q)=births w++births q:=by
  induction w with
  | nil => rfl
  | cons op w ih => cases op <;> simp_all [births]
def Setup:Op → Prop
  | .push _ | .shift _ => True
  | _ => False
def Preparation (t:Tree) (w:List Op):=
  NativeRun .nil w t ∧ (∀op∈w,Setup op) ∧ births w=t.inorder.reverse ∧
  w.length+rightDepth t=2*t.inorder.length
theorem exists_run (t:Tree) (ord:t.inorder.Pairwise (·<·)) :
    ∃w,Preparation t w:=by
  match t with
  | .nil => exact ⟨[],.nil _,by simp,rfl,rfl⟩
  | .node x .nil r =>
    have sorted:(x::r.inorder).Pairwise (·<·):=by simpa [inorder] using ord
    obtain ⟨lo,ro⟩:=List.pairwise_cons.mp sorted
    obtain ⟨w,run,all,keys,len⟩:=exists_run r ro
    refine ⟨w++[.push x],run.append (NativeStep.push lo).singleton,?_,?_,?_⟩
    · intro op m
      rcases List.mem_append.mp m with old|new
      · exact all op old
      · simp [List.mem_singleton.mp new,Setup]
    · simp [births,keys,inorder]
    · simp [rightDepth,inorder];omega
  | .node x (.node a A B) C =>
    let prev:=Tree.node a A (.node x B C)
    have same:prev.inorder=(Tree.node x (.node a A B) C).inorder:=by
      simp [prev,inorder,List.append_assoc]
    obtain ⟨w,run,all,keys,len⟩:=exists_run prev (same.symm ▸ ord)
    refine ⟨w++[.shift x],run.append (NativeStep.shift a x A B C).singleton,?_,?_,?_⟩
    · intro op m
      rcases List.mem_append.mp m with old|new
      · exact all op old
      · simp [List.mem_singleton.mp new,Setup]
    · simp [keys,births,same]
    · rw [same] at len
      simp [prev,rightDepth] at len ⊢
      omega
termination_by 2*t.inorder.length-rightDepth t
decreasing_by
  · have _:=depth_le r
    simp [inorder,rightDepth]
    omega
  · have _:=depth_le C
    simp [inorder,rightDepth]
    omega
end RootPreparation
end DequeSplay
end
/- BEGIN source module Splay.RightCompiler -/
section
variable {α β γ:Type _}
namespace DequeSplay.RightCompiler
open Tree
inductive Matching where
  | done (tail:Tree)
  | single (v:Nat) (left:Tree) (rest:Matching)
  | pair (v:Nat) (leftV:Tree) (z:Nat) (leftZ:Tree) (rest:Matching)
  deriving Repr
namespace Matching
def before:Matching → Tree
  | .done t => t
  | .single v l s => .node v l s.before
  | .pair v l z h s => .node v l (.node z h s.before)
def after:Matching → Tree
  | .done t => t
  | .single v l s => .node v l s.after
  | .pair v l z h s => .node z (.node v l h) s.after
def volume:Matching → Nat
  | .done _ => 0
  | .single _ _ s => s.volume+1
  | .pair _ _ _ _ s => s.volume+2
def compile:Matching → Nat → Nat → List Op
  | .done _,_,_ => []
  | .single v _ s,base,a =>
    let d:=base+s.volume
    [.push d,.shift a,.shift v]++s.compile base v++[.pop d]
  | .pair v _ z _ s,base,a =>
    let e:=base+s.volume
    let d:=e+1
    [.push d,.shift a,.push e,.shift a,.shift v,.shift z,.pop e]++s.compile base z++[.pop d]
private theorem skip_begin (base a b:Nat) (A B R:Tree)
    (fresh:Above (base+1) (.node a A (.node b B R))) :
    NativeRun (.node a A (.node b B R)) [.push base,.shift a,.shift b]
      (.node b (.node a (.node base .nil A) B) R):=
  .cons (.push fresh) (.cons (.shift ..) (.cons (.shift ..) (.nil _)))
private theorem pop2 (d a b:Nat) (A B R:Tree) :
    NativeStep (.node b (.node a (.node d .nil A) B) R) (.pop d) (.node a A (.node b B R)):=by
  have h:=NativeStep.pop (x:=d) (t:=.node b (.node a (.node d .nil A) B) R) (by simp [Tree.minKey])
  simpa [Tree.pop,Tree.descend,Tree.reassemble] using h
private theorem pop3 (d a b z:Nat) (A B C R:Tree) :
    NativeStep (.node z (.node b (.node a (.node d .nil A) B) C) R) (.pop d)
      (.node z (.node a A (.node b B C)) R):=by
  have h:=NativeStep.pop (x:=d) (t:=.node z (.node b (.node a (.node d .nil A) B) C) R) (by simp [Tree.minKey])
  simpa [Tree.pop,Tree.descend,Tree.reassemble] using h
private theorem pair_begin (e a v z:Nat) (A B C R:Tree)
    (fresh:Above (e+2) (.node a A (.node v B (.node z C R)))) :
    NativeRun (.node a A (.node v B (.node z C R)))
      [.push (e+1),.shift a,.push e,.shift a,.shift v,.shift z,.pop e]
      (.node z (.node a (.node (e+1) .nil A) (.node v B C)) R):=by
  have lo:Above (e+1) (.node a (.node (e+1) .nil A) (.node v B (.node z C R))):=by
    obtain ⟨ax,la,tail⟩:=above_node_iff.mp fresh
    exact above_node_iff.mpr ⟨by omega,above_node_iff.mpr ⟨Nat.le_refl _,above_nil _,la.lower (by omega)⟩,
      tail.lower (by omega)⟩
  exact .cons (.push fresh) (.cons (.shift ..) (.cons (.push lo) (.cons (.shift ..)
    (.cons (.shift ..) (.cons (.shift ..) ((pop3 ..).singleton))))))
theorem compiled (s:Matching) (base a:Nat) (A:Tree)
    (fresh:Above (base+s.volume) (.node a A s.before)) :
    NativeRun (.node a A s.before) (s.compile base a) (.node a A s.after):=by
  induction s generalizing a A with
  | done R => exact .nil _
  | single v B s ih =>
    let d:=base+s.volume
    change Above (d+1) (.node a A (.node v B s.before)) at fresh
    have begin:=skip_begin d a v A B s.before fresh
    obtain ⟨_,_,tail⟩:=above_node_iff.mp fresh
    obtain ⟨vok,Bok,Rok⟩:=above_node_iff.mp tail
    obtain ⟨aok,Aok,_⟩:=above_node_iff.mp fresh
    have below:Above d (.node v (.node a (.node d .nil A) B) s.before):=by
      exact above_node_iff.mpr ⟨by omega,above_node_iff.mpr ⟨by omega,
        above_node_iff.mpr ⟨Nat.le_refl _,above_nil _,Aok.lower (by omega)⟩,Bok.lower (by omega)⟩,Rok.lower (by omega)⟩
    exact (begin.append (ih v _ below)).append (pop2 d a v A B s.after).singleton
  | pair v B z C s ih =>
    let e:=base+s.volume
    let d:=e+1
    change Above (e+2) (.node a A (.node v B (.node z C s.before))) at fresh
    have begin:=pair_begin e a v z A B C s.before fresh
    obtain ⟨ax,aa,t⟩:=above_node_iff.mp fresh
    obtain ⟨vx,vb,t'⟩:=above_node_iff.mp t
    obtain ⟨zx,zc,tr⟩:=above_node_iff.mp t'
    have below:Above e (.node z (.node a (.node d .nil A) (.node v B C)) s.before):=by
      exact above_node_iff.mpr ⟨by omega,above_node_iff.mpr ⟨by omega,
        above_node_iff.mpr ⟨by dsimp [d];omega,above_nil _,aa.lower (by omega)⟩,
        above_node_iff.mpr ⟨by omega,vb.lower (by omega),zc.lower (by omega)⟩⟩,tr.lower (by omega)⟩
    exact (begin.append (ih z _ below)).append (pop2 d a z A (.node v B C) s.after).singleton
theorem length_compile (s:Matching) (base a:Nat) :
    (s.compile base a).length=4*s.volume:=by
  induction s generalizing a with
  | done => rfl
  | single v B s ih => simp [compile,volume,ih,Nat.mul_add]
  | pair v B z C s ih => simp [compile,volume,ih,Nat.mul_add]
theorem root_pair (s:Matching) (base a b:Nat) (A B:Tree)
    (fresh:Above (base+s.volume) (.node a A (.node b B s.before))) :
    NativeRun (.node a A (.node b B s.before)) (.shift b::s.compile base b)
      (.node b (.node a A B) s.after):=by
  obtain ⟨ax,aa,t⟩:=above_node_iff.mp fresh
  obtain ⟨bx,bb,rr⟩:=above_node_iff.mp t
  exact .cons (.shift ..) (s.compiled base b _ (above_node_iff.mpr ⟨bx,above_node_iff.mpr ⟨ax,aa,bb⟩,rr⟩))
end Matching
namespace Sheltered
def chain:List (Nat×Tree) → Tree → Tree
  | [],t => t
  | (v,B)::xs,t => .node v B (chain xs t)
def compile:List (Nat×Tree) → Nat → Nat → Nat → List Op
  | [],_,_,z => [.shift z]
  | (b,_)::xs,base,a,z =>
    let d:=base+xs.length
    [.push d,.shift a,.shift b]++compile xs base b z++[.pop d]
theorem compiled (xs:List (Nat×Tree)) (base a z:Nat) (A Z R:Tree)
    (fresh:Above (base+xs.length) (.node a A (chain xs (.node z Z R)))) :
    NativeRun (.node a A (chain xs (.node z Z R))) (compile xs base a z)
      (.node z (.node a A (chain xs Z)) R):=by
  induction xs generalizing a A with
  | nil => exact (NativeStep.shift ..).singleton
  | cons bB xs ih =>
    obtain ⟨b,B⟩:=bB
    let d:=base+xs.length
    change Above (d+1) (.node a A (.node b B (chain xs (.node z Z R)))) at fresh
    have begin:=Matching.skip_begin d a b A B (chain xs (.node z Z R)) fresh
    obtain ⟨ax,aa,t⟩:=above_node_iff.mp fresh
    obtain ⟨bx,bb,rr⟩:=above_node_iff.mp t
    have cap:Above d (.node b (.node a (.node d .nil A) B) (chain xs (.node z Z R))):=by
      exact above_node_iff.mpr ⟨by omega,above_node_iff.mpr ⟨by omega,
        above_node_iff.mpr ⟨Nat.le_refl _,above_nil _,aa.lower (by omega)⟩,bb.lower (by omega)⟩,rr.lower (by omega)⟩
    exact (begin.append (ih b _ cap)).append (Matching.pop3 d a b z A B (chain xs Z) R).singleton
theorem length_compile (xs:List (Nat×Tree)) (base a z:Nat) :
    (compile xs base a z).length=4*xs.length+1:=by
  induction xs generalizing a with
  | nil => rfl
  | cons head xs ih => obtain ⟨v,B⟩:=head;simp [compile,ih,Nat.mul_succ]
end Sheltered
end DequeSplay.RightCompiler
end
/- BEGIN source module Splay.CompilerCost -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Tree
def Op.nativePairs (t:Tree) (op:Op):=
  match op,Forest.encode t with
  | .pop _,.cons _ _ rest => rest.links.length
  | _,_ => 0
def nativeCost (t:Tree):List Op → Nat
  | [] => 0
  | op::w => op.nativePairs t + nativeCost (t.applyOp op) w
theorem NativeRun.cost_append {t u:Tree} {w:List Op}
    (h:NativeRun t w u) (q:List Op) :
    nativeCost t (w++q)=nativeCost t w+nativeCost u q:=by
  induction h with
  | nil => simp [nativeCost]
  | cons step _ ih => simp [nativeCost,step.eval,ih,Nat.add_assoc]
namespace RightCompiler
open RootPreparation
private theorem descend_acc (t:Tree) (q:List (Nat×Tree)):
    t.descend q=((t.descend []).1,(t.descend []).2++q):=by
  induction t generalizing q with
  | nil => simp [Tree.descend]
  | node x l r ih _ =>
    cases l with
    | nil => simp [Tree.descend]
    | node a A B =>
      simp only [Tree.descend]
      rw [ih ((x,r)::q),ih [(x,r)]]
      simp
private theorem reassemble_depth (c:Tree) (q:List (Nat×Tree)) (x:Nat) (r:Tree) :
    rightDepth (c.reassemble (q++[(x,r)]))≤ rightDepth r+2:=by
  match q with
  | [] => simp [Tree.reassemble,rightDepth]
  | [(a,A)] => simp [Tree.reassemble,rightDepth]
  | (a,A)::(b,B)::rest =>
    simpa [Tree.reassemble] using reassemble_depth (.node a c (.node b A B)) rest x r
theorem pop_depth (t:Tree):rightDepth t.pop≤ rightDepth t+1:=by
  cases t with
  | nil => simp [Tree.pop,Tree.descend,Tree.reassemble,rightDepth]
  | node x l r =>
    cases l with
    | nil => simp [Tree.pop,Tree.descend,Tree.reassemble,rightDepth];omega
    | node a A B =>
      simp only [Tree.pop,Tree.descend,rightDepth]
      rw [descend_acc]
      exact reassemble_depth _ _ _ _
namespace Matching
def pairs:Matching → Nat
  | .done _ => 0
  | .single _ _ m => m.pairs
  | .pair _ _ _ _ m => m.pairs+1
theorem drops (m:Matching):rightDepth m.after + m.pairs=rightDepth m.before:=by
  induction m with
  | done => simp [before,after,pairs]
  | single v B m ih => simp [before,after,pairs,rightDepth];omega
  | pair v B z C m ih => simp [before,after,pairs,rightDepth];omega
end Matching
namespace Sheltered
theorem depth_chain (s:List (Nat×Tree)) (t:Tree) :
    rightDepth (chain s t)=s.length+rightDepth t:=by
  induction s with
  | nil => simp [chain]
  | cons b s ih => obtain ⟨v,B⟩:=b;simp [chain,rightDepth,ih];omega
theorem drops (xs:List (Nat×Tree)) (a z:Nat) (A Z R:Tree) :
    rightDepth (.node z (.node a A (chain xs Z)) R)+(xs.length+1)=
      rightDepth (.node a A (chain xs (.node z Z R))):=by
  simp [rightDepth,depth_chain];omega
end Sheltered
end RightCompiler
end DequeSplay
end
/- BEGIN source module Splay.CompilerLift -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest Tree
namespace RightCompiler
def raised (pad:Nat):Tree→ Tree
  | .nil => .nil
  | .node v l r => .node (pad+v) (raised pad l) (raised pad r)
@[simp] theorem inorder_raised (p:Nat) (t:Tree) :
    (raised p t).inorder=t.inorder.map (p+·):=by
  induction t <;> simp_all [raised,inorder]
@[simp] theorem encode_raised (p:Nat) (t:Tree) :
    Forest.encode (raised p t)=(Forest.encode t).rename (p+·):=by
  induction t <;> simp_all [raised,encode,Forest.rename,one]
theorem above_raised (pad:Nat) (t:Tree):Tree.Above pad (raised pad t):=by
  intro x m
  obtain ⟨y,_,rfl⟩:=List.mem_map.mp ((inorder_raised pad t) ▸ m)
  omega
@[simp] theorem min_raised (p:Nat) (t:Tree):(raised p t).minKey=(t.minKey).map (p+·):=by
  simp [Tree.minKey_inorder,List.head?_map]
theorem pop_raised (p:Nat) (t:Tree):(raised p t).pop=raised p t.pop:=by
  have eqpop (s:Forest):(s.rename (p+·)).pop=s.pop.rename (p+·):=by
    cases s <;> simp [Forest.pop,Forest.rename]
  have recover (s:Tree):(Forest.encode s).pop=Forest.encode s.pop:=by
    simpa using congrArg Forest.encode (tree_pop (Forest.encode s))
  have h:Forest.encode (raised p t).pop = Forest.encode (raised p t.pop):=by
    rw [←recover,encode_raised,eqpop,recover,encode_raised]
  simpa only [tree_encode] using congrArg Forest.tree h
theorem same_pop_pairs (pad:Nat) (t:Tree) (x:Nat) :
    Op.nativePairs (raised pad t) (.pop (pad+x))=Op.nativePairs t (.pop x):=by
  simp only [Op.nativePairs,encode_raised]
  cases Forest.encode t <;> simp [Forest.rename]
namespace Matching
def raise (p:Nat):Matching→ Matching
  | .done t => .done (raised p t)
  | .single v l m => .single (p+v) (raised p l) (m.raise p)
  | .pair v l z b m => .pair (p+v) (raised p l) (p+z) (raised p b) (m.raise p)
@[simp] theorem before_raise (p:Nat) (m:Matching):(m.raise p).before=raised p m.before:=by
  induction m <;> simp_all [raise,before,raised]
@[simp] theorem after_raise (p:Nat) (m:Matching):(m.raise p).after=raised p m.after:=by
  induction m <;> simp_all [raise,after,raised]
@[simp] theorem volume_raise (p:Nat) (m:Matching):(m.raise p).volume=m.volume:=by
  induction m <;> simp_all [raise,volume]
end Matching
namespace Sheltered
def raiseFrame (p:Nat) (x:Nat×Tree):Nat×Tree:=(p+x.1,raised p x.2)
@[simp] theorem chain_raise (p:Nat) (s:List (Nat×Tree)) (t:Tree) :
    chain (s.map (raiseFrame p)) (raised p t)=raised p (chain s t):=by
  induction s with
  | nil => rfl
  | cons x s ih => obtain ⟨v,l⟩:=x; simp [chain,raiseFrame,raised,ih]
end Sheltered
end RightCompiler
end DequeSplay
end
/- BEGIN source module Splay.CompilerHistory -/
section
variable {α β γ:Type _}
namespace DequeSplay.RightCompiler
open Tree RootPreparation
inductive Row:Tree → Tree → Nat → Nat → Nat → Nat → Prop
  | quiet (t:Tree):Row t t 0 0 0 0
  | push {x:Nat} {t:Tree} (small:∀y∈t.inorder,x< y) :
      Row t (.node x .nil t) 1 0 0 0
  | pop {x:Nat} {t:Tree} (min:t.minKey=some x) :
      Row t t.pop 0 1 0 (Op.nativePairs t (.pop x))
  | matchTail (a:Nat) (A:Tree) (m:Matching) (short:m.volume≤3*m.pairs) :
      Row (.node a A m.before) (.node a A m.after) 0 0 m.pairs 0
  | matchRoot (a b:Nat) (A B:Tree) (m:Matching) (short:m.volume≤3*(m.pairs+1)) :
      Row (.node a A (.node b B m.before)) (.node b (.node a A B) m.after) 0 0 (m.pairs+1) 0
  | sheltered (a z:Nat) (A Z R:Tree) (xs:List (Nat×Tree)) :
      Row (.node a A (Sheltered.chain xs (.node z Z R))) (.node z (.node a A (Sheltered.chain xs Z)) R)
        0 0 (xs.length+1) 0
namespace Matching
theorem after_keys (m:Matching):m.after.inorder=m.before.inorder:=by
  induction m <;> simp_all [before,after,inorder,List.append_assoc]
end Matching
namespace Sheltered
theorem keys_chain (xs:List (Nat×Tree)) (t:Tree) :
    (chain xs t).inorder=(chain xs .nil).inorder++t.inorder:=by
  induction xs with
  | nil => simp [chain,inorder]
  | cons head xs ih => obtain ⟨b,B⟩:=head; simp [chain,inorder,ih,List.append_assoc]
end Sheltered
theorem Row.inventory {t s i j k fee} (h:Row t s i j k fee) :
    s.inorder.length+j=t.inorder.length+i:=by
  cases h with
  | quiet => rfl
  | push => simp [inorder]
  | pop min => rw [Tree.min_pop_inorder min];simp
  | matchTail _ _ m _ => simp [inorder,m.after_keys]
  | matchRoot _ _ _ _ m _ => simp [inorder,m.after_keys]
  | sheltered a z A Z R xs =>
    simp only [inorder,List.length_append,List.length_cons]
    rw [Sheltered.keys_chain xs Z,Sheltered.keys_chain xs (.node z Z R)]
    simp [inorder];omega
theorem Row.ledger {t s i j k fee} (h:Row t s i j k fee) :
    rightDepth s+k≤ rightDepth t+i+j:=by
  cases h with
  | quiet => simp
  | push => simp [rightDepth]
  | pop => simpa using pop_depth _
  | matchTail _ _ m _ => have:=m.drops;simp [rightDepth];omega
  | matchRoot _ _ _ _ m _ => have:=m.drops;simp [rightDepth];omega
  | sheltered a z A Z R xs => simpa using Nat.le_of_eq (Sheltered.drops xs a z A Z R)
private theorem Matching.only_mins (m:Matching) (base a x:Nat) :
    Op.pushMax x∉m.compile base a:=by
  induction m generalizing a <;> simp_all [Matching.compile]
private theorem Sheltered.only_mins (xs:List (Nat×Tree)) (base a z x:Nat) :
    Op.pushMax x∉Sheltered.compile xs base a z:=by
  induction xs generalizing a with
  | nil => simp [Sheltered.compile]
  | cons head xs ih => obtain ⟨b,B⟩:=head;simp [Sheltered.compile,ih]
theorem Row.compile {t s i j k fee} (h:Row t s i j k fee) (p:Nat) (cap:3*k≤ p) :
    ∃w,NativeRun (raised p t) w (raised p s) ∧ w.length≤ i+j+13*k ∧
      fee≤ nativeCost (raised p t) w ∧ (∀x,Op.pushMax x ∉ w):=by
  cases h with
  | quiet t => exact ⟨[],.nil _,by decide,Nat.zero_le _,by simp⟩
  | @push x t sm =>
    have lo:∀v∈(raised p t).inorder,p+x< v:=by
      intro v mv
      rw [inorder_raised] at mv
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp mv
      have:=sm y hy;omega
    exact ⟨[.push (p+x)],(NativeStep.push lo).singleton,by simp,Nat.zero_le _,by simp⟩
  | @pop x t min =>
    have min':(raised p t).minKey=some (p+x):=by simp [min]
    refine ⟨[.pop (p+x)],?_,by simp,?_,by simp⟩
    · rw [←pop_raised]
      exact (NativeStep.pop min').singleton
    · simp [nativeCost,same_pop_pairs]
  | matchTail a A m sm =>
    let m':=m.raise p
    have fresh:=(above_raised p (.node a A m.before)).lower (show m.volume≤ p by omega)
    have run:=m'.compiled 0 (p+a) (raised p A) (by simpa [m',raised] using fresh)
    refine ⟨m'.compile 0 (p+a),?_,?_,Nat.zero_le _,m'.only_mins 0 (p+a)⟩
    · simpa [m',raised] using run
    · simp [m',Matching.length_compile];omega
  | matchRoot a b A B m sm =>
    let m':=m.raise p
    have fresh:=(above_raised p (.node a A (.node b B m.before))).lower (show m.volume≤ p by omega)
    have run:=m'.root_pair 0 (p+a) (p+b) (raised p A) (raised p B) (by simpa [m',raised] using fresh)
    refine ⟨.shift (p+b)::m'.compile 0 (p+b),?_,?_,Nat.zero_le _,by simp [Matching.only_mins]⟩
    · simpa [m',raised] using run
    · simp [m',Matching.length_compile];omega
  | sheltered a z A Z R xs =>
    let ys:=xs.map (Sheltered.raiseFrame p)
    have fresh:=(above_raised p (.node a A (Sheltered.chain xs (.node z Z R)))).lower (show xs.length≤ p by omega)
    have cc:Sheltered.chain ys (.node (p+z) (raised p Z) (raised p R)) =
        raised p (Sheltered.chain xs (.node z Z R)):=by simpa only [ys,raised] using Sheltered.chain_raise p xs (.node z Z R)
    have run:=Sheltered.compiled ys 0 (p+a) (p+z) (raised p A) (raised p Z) (raised p R)
      (by simpa [ys,cc,raised] using fresh)
    refine ⟨Sheltered.compile ys 0 (p+a) (p+z),?_,?_,Nat.zero_le _,Sheltered.only_mins ys 0 (p+a) (p+z)⟩
    · simpa only [cc,Sheltered.chain_raise,ys,raised] using run
    · simp [ys,Sheltered.length_compile];omega
inductive History:Tree → Tree → Nat → Nat → Nat → Nat → Prop
  | nil (t:Tree):History t t 0 0 0 0
  | cons {s t u i j k f i' j' k' f'} :
    Row s t i j k f → History t u i' j' k' f' → History s u (i+i') (j+j') (k+k') (f+f')
theorem History.inventory {s t i j k f} (h:History s t i j k f) :
    t.inorder.length+j=s.inorder.length+i:=by
  induction h with
  | nil => simp
  | cons row _ ih => have:=row.inventory;omega
theorem History.ledger {s t i j k f} (h:History s t i j k f) :
    rightDepth t+k≤ rightDepth s+i+j:=by
  induction h with
  | nil => simp
  | cons row _ ih => have:=row.ledger;omega
theorem History.compile {s t i j k fee} (h:History s t i j k fee) (p:Nat) (capacity:3*k≤ p) :
    ∃w,NativeRun (raised p s) w (raised p t) ∧ w.length≤ i+j+13*k ∧
      fee≤ nativeCost (raised p s) w ∧ (∀x,Op.pushMax x ∉ w):=by
  induction h with
  | nil t => exact ⟨[],.nil _,by decide,Nat.zero_le _,by simp⟩
  | cons row _ ih =>
    obtain ⟨w,wRun,wSize,wCost,wPure⟩:=row.compile p (by omega)
    obtain ⟨v,vRun,vSize,vCost,vPure⟩:=ih (by omega)
    refine ⟨w++v,wRun.append vRun,?_,?_,by simp [wPure,vPure]⟩
    · rw [List.length_append];omega
    · rw [wRun.cost_append];omega
theorem compile_emptying {s i j k fee} (ord:s.Ordered) (h:History s .nil i j k fee) :
    ∃w,NativeRun .nil w .nil ∧ w.length≤29*j ∧ fee≤ nativeCost .nil w ∧ (∀x,Op.pushMax x ∉ w):=by
  let p:=3*k
  obtain ⟨w,run,short,pays,minW⟩:=h.compile p (Nat.le_refl _)
  have sorted:(raised p s).Ordered:=by
    change (raised p s).inorder.Pairwise (·<·)
    rw [inorder_raised,List.pairwise_map]
    exact ord.imp (by intro a b hab;omega)
  obtain ⟨q,prep,allQ,_,sizePrep⟩:=RootPreparation.exists_run (raised p s) sorted
  refine ⟨q++w,prep.append run,?_,?_,?_⟩
  · have keys:=h.inventory
    have ledger:=h.ledger
    have depth:=depth_le s
    simp [Tree.inorder,rightDepth] at keys ledger
    rw [inorder_raised,List.length_map] at sizePrep
    rw [List.length_append];omega
  · rw [prep.cost_append];omega
  · intro x mem
    rcases List.mem_append.mp mem with qh|wh
    · exact allQ (.pushMax x) qh
    · exact minW x wh
end DequeSplay.RightCompiler
end
/- BEGIN source module Splay.CompilerPinnedEject -/
section
variable {α β γ:Type _}
/- The published Google/MWYZ EJECT on a paired right spine.
The input stores the possibly-unmatched root separately. Blocks contain the
remaining consecutive pairs and the actual maximum, which is removed. -/
namespace DequeSplay.RightCompiler.Pinned
open SplayTree
open Solution.EmptyingMod1.EmptyingSimInternal
inductive Blocks (α:Type) where
  | last (q:α) (l:BinaryTree α)
  | pair (a:α) (A:BinaryTree α) (b:α) (B:BinaryTree α) (s:Blocks α)
namespace Blocks
variable {α:Type}
def before:Blocks α→ BinaryTree α
  | .last q l => .node q l .nil
  | .pair a A b B s => .node a A (.node b B s.before)
def after:Blocks α→ BinaryTree α
  | .last _ l => l
  | .pair a A b B s => .node b (.node a A B) s.after
def finalKey:Blocks α→α
  | .last q _ => q
  | .pair _ _ _ _ s => s.finalKey
def edges:Blocks α→ List (α×α)
  | .last .. => []
  | .pair a _ b _ s => s.edges++[(b,a)]
def flatten (ps:List (α×α)):=ps.flatMap (fun p=>[p.1,p.2])
theorem adjacent (es:List (α×α)) (l:List α) :
    adjacentPairs (flatten es++l)=es++adjacentPairs l:=by
  induction es with
  | nil => simp [flatten]
  | cons p es ih => obtain ⟨u,v⟩:=p;simp [flatten,adjacentPairs] at ih ⊢;exact ih
theorem bottom (s:Blocks α) :
    rightSpineBottomUp s.before=s.finalKey::flatten s.edges:=by
  induction s with
  | last => simp [rightSpineBottomUp,before,rightSpine,finalKey,flatten,edges]
  | pair a A b B s ih =>
    simp only [rightSpineBottomUp] at ih ⊢
    simp [before,rightSpine,List.reverse_cons,ih,finalKey,edges,flatten,List.flatMap_append,List.append_assoc]
theorem before_ne (s:Blocks α):s.before≠.nil:=by cases s <;> simp [before]
theorem parent_mem {u v:α} (s:Blocks α) (h:(u,v)∈s.edges):v∈s.before:=by
  induction s with
  | last => simp [edges] at h
  | pair a A b B s ih =>
    rcases List.mem_append.mp h with old|new
    · exact .right (.right (ih old))
    · have vv:v=a:=congrArg Prod.snd (List.mem_singleton.mp new)
      subst v
      exact .here
private def sweeps [LinearOrder α] (t:BinaryTree α) (ps:List (α×α)):=
  ps.foldl (fun t e => rotateLeftEdge t e.1 e.2) t
private theorem under [LinearOrder α] (a:α) (A:BinaryTree α) (ps:List (α×α))
    (all:∀e∈ps,a< e.2) (t:BinaryTree α) :
    sweeps (.node a A t) ps=.node a A (sweeps t ps):=by
  induction ps generalizing t with
  | nil => rfl
  | cons e ps ih =>
    have lt:=all e (by simp)
    have oth:¬e.2< a:=not_lt.mpr (le_of_lt lt)
    simp only [sweeps,List.foldl_cons,rotateLeftEdge,oth,lt,ite_false,ite_true]
    exact ih (fun f mem=> all f (List.mem_cons_of_mem _ mem)) _
private theorem splice_outer (a:α) (A t:BinaryTree α) (h:t≠.nil) :
    spliceMax (.node a A t)=.node a A (spliceMax t):=by cases t <;> simp_all [spliceMax]
private theorem eval [LinearOrder α] (s:Blocks α) (bst:s.before.IsBST) :
    sweeps (spliceMax s.before) s.edges=s.after:=by
  induction s with
  | last => simp [before,after,edges,sweeps,spliceMax]
  | pair a A b B s ih =>
    change (BinaryTree.node a A (.node b B s.before)).IsBST at bst
    have hb:=BinaryTree.IsBST_right_of_IsBST bst
    have ha:∀e∈s.edges,a< e.2:=by
      intro e m
      exact BinaryTree.gt_of_IsBST_right _ _ _ bst (.right (s.parent_mem (u:=e.1) (v:=e.2) m))
    have hbb:∀e∈s.edges,b< e.2:=by
      intro e m
      exact BinaryTree.gt_of_IsBST_right _ _ _ hb (s.parent_mem (u:=e.1) (v:=e.2) m)
    simp only [before,after,edges]
    rw [splice_outer _ _ _ (by simp),splice_outer _ _ _ s.before_ne]
    simp only [sweeps,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change rotateLeftEdge (sweeps (.node a A (.node b B (spliceMax s.before))) s.edges) b a=_
    rw [under _ _ _ ha,under _ _ _ hbb,ih (BinaryTree.IsBST_right_of_IsBST hb)]
    simp [rotateLeftEdge]
theorem eject [LinearOrder α] (s:Blocks α) (bst:s.before.IsBST) :
    ejectCascade s.before=s.after:=by
  have pairs:adjacentPairs (flatten s.edges)=s.edges:=by simpa [adjacentPairs] using adjacent s.edges []
  simpa [ejectCascade,ejectCascadePairs,s.bottom,pairs,sweeps] using eval s bst
theorem eject_one [LinearOrder α] (a:α) (A:BinaryTree α) (s:Blocks α) (bst:(BinaryTree.node a A s.before).IsBST) :
    ejectCascade (.node a A s.before)=.node a A s.after:=by
  have ha:∀e∈s.edges,a< e.2:=by
    intro e m
    exact BinaryTree.gt_of_IsBST_right _ _ _ bst (s.parent_mem (u:=e.1) (v:=e.2) m)
  unfold ejectCascade ejectCascadePairs
  have rev:rightSpineBottomUp (.node a A s.before)=s.finalKey::(flatten s.edges++[a]):=by
    have bot:=s.bottom
    simp only [rightSpineBottomUp] at bot ⊢
    simp [rightSpine,bot]
  rw [rev,List.tail_cons,adjacent]
  simp only [adjacentPairs,List.append_nil]
  rw [splice_outer _ _ _ s.before_ne]
  exact (under _ _ _ ha _).trans (congrArg (BinaryTree.node a A) (eval s (BinaryTree.IsBST_right_of_IsBST bst)))
theorem max_before (s:Blocks α):s.before.maxKey?=some s.finalKey:=by
  induction s with
  | last => simp [before,finalKey,BinaryTree.maxKey?]
  | pair a A b B s ih => simp [before,finalKey,BinaryTree.maxKey?,ih]
theorem cover (t:BinaryTree α) (hne:t≠.nil) :
    (∃s:Blocks α,t=s.before) ∨ (∃ (a:α) (A:BinaryTree α) (s:Blocks α),t=.node a A s.before):=by
  induction t with
  | nil => contradiction
  | node a A r _ ih =>
    by_cases empty:r=.nil
    · subst r;exact .inl ⟨.last a A,rfl⟩
    · rcases ih empty with ⟨s,rfl⟩|⟨b,B,s,rfl⟩
      · exact .inr ⟨a,A,s,rfl⟩
      · exact .inl ⟨.pair a A b B s,rfl⟩
end Blocks
end DequeSplay.RightCompiler.Pinned
end
/- BEGIN source module Splay.PinnedShape -/
section
variable {α β γ:Type _}
namespace DequeSplay.RightCompiler.Pinned
def tree:BinaryTree Nat → DequeSplay.Tree
  | .nil => .nil
  | .node v a b => .node v (tree a) (tree b)
end DequeSplay.RightCompiler.Pinned
end
/- BEGIN source module Splay.CompilerPinnedProject -/
section
variable {α β γ:Type _}
namespace DequeSplay.RightCompiler.Pinned
open SplayTree Solution.EmptyingMod1.EmptyingSimInternal
noncomputable def view {α:Type} [LinearOrder α] (L:α) (f:α→ Nat) (C:BinaryTree Nat)
    (t:BinaryTree α):DequeSplay.Tree:=tree (rightSpineConcat ((projL L t).map f) C)
theorem view_le {α:Type} [LinearOrder α] (L:α) (f:α→ Nat) (C:BinaryTree Nat)
    {k:α} {a b:BinaryTree α} (h:(BinaryTree.node k a b).IsBST) (lo:k≤ L) :
    view L f C (.node k a b)=.node (f k) (tree (a.map f)) (view L f C b):=by
  unfold view
  rw [projL_node_le L k a b h lo]
  rfl
theorem view_gt {α:Type} [LinearOrder α] (L:α) (f:α→ Nat) (C:BinaryTree Nat)
    {k:α} {a b:BinaryTree α} (h:(BinaryTree.node k a b).IsBST) (hi:L< k) :
    view L f C (.node k a b)=view L f C a:=by
  unfold view
  rw [projL_node_gt L k a b h hi]
namespace Blocks
variable {α:Type} [LinearOrder α]
theorem project (s:Blocks α) (L:α) (f:α→ Nat) (C:BinaryTree Nat)
    (input:s.before.IsBST) (output:s.after.IsBST) (high:L< s.finalKey) :
    ∃m:Matching,m.before=view L f C s.before ∧ m.after=view L f C s.after ∧
      m.volume=2*m.pairs:=by
  induction s with
  | last q A =>
    change (BinaryTree.node q A .nil).IsBST at input
    refine ⟨.done (view L f C A),?_,rfl,rfl⟩
    exact (view_gt L f C input high).symm
  | pair a A b B s ih =>
    change (BinaryTree.node a A (.node b B s.before)).IsBST at input
    change (BinaryTree.node b (.node a A B) s.after).IsBST at output
    have ab:a< b:=BinaryTree.gt_of_IsBST_right _ _ _ input BinaryTree.Mem.here
    have bi:=BinaryTree.IsBST_right_of_IsBST input
    have aa:=BinaryTree.IsBST_left_of_IsBST output
    by_cases lo:b≤ L
    · have al:=le_trans (le_of_lt ab) lo
      obtain ⟨m,hb,ha,qty⟩:=ih (BinaryTree.IsBST_right_of_IsBST bi) (BinaryTree.IsBST_right_of_IsBST output) high
      refine ⟨.pair (f a) (tree (A.map f)) (f b) (tree (B.map f)) m,?_,?_,?_⟩
      · change _=view L f C (.node a A (.node b B s.before))
        rw [view_le L f C input al,view_le L f C bi lo,←hb];rfl
      · change _=view L f C (.node b (.node a A B) s.after)
        rw [view_le L f C output lo,←ha];rfl
      · simp [Matching.volume,Matching.pairs,qty,Nat.mul_add]
    · have bh:=lt_of_not_ge lo
      have eq:view L f C (.node a A (.node b B s.before))=view L f C (.node b (.node a A B) s.after):=by
        rw [view_gt L f C output bh]
        by_cases al:a≤ L
        · rw [view_le L f C input al,view_le L f C aa al,view_gt L f C bi bh]
        · rw [view_gt L f C input (lt_of_not_ge al),view_gt L f C aa (lt_of_not_ge al)]
      exact ⟨.done (view L f C (.node a A (.node b B s.before))),rfl,eq,rfl⟩
end Blocks
theorem volume_ge (m:Matching):2*m.pairs ≤ m.volume:=by
  induction m <;> simp_all [Matching.pairs,Matching.volume] <;> omega
private theorem even_row (m:Matching) (h:m.volume=2*m.pairs) :
    ∃k,Row m.before m.after 0 0 k 0:=by
  cases m with
  | done t => exact ⟨0,.quiet t⟩
  | single v a m => have:=volume_ge m;simp [Matching.volume,Matching.pairs] at h;omega
  | pair a A b B m =>
    have short:m.volume≤3*(m.pairs+1):=by simp [Matching.volume,Matching.pairs] at h;omega
    exact ⟨_,.matchRoot _ _ _ _ m short⟩
theorem eject_row {α:Type} [LinearOrder α] (L:α) (f:α→ Nat) (C:BinaryTree Nat)
    (t:BinaryTree α) (h:t.IsBST) (h':(ejectCascade t).IsBST)
    (q:α) (max:t.maxKey?=some q) (high:L< q) :
    ∃k,Row (view L f C t) (view L f C (ejectCascade t)) 0 0 k 0:=by
  have non:t≠.nil:=by rintro rfl;simp [BinaryTree.maxKey?] at max
  rcases Blocks.cover t non with ⟨s,rfl⟩|⟨a,A,s,rfl⟩
  · rw [s.eject h] at h' ⊢
    have last:s.finalKey=q:=Option.some.inj (s.max_before.symm.trans max)
    obtain ⟨m,b,d,len⟩:=s.project L f C h h' (last ▸ high)
    rw [←b,←d]
    exact even_row m len
  · rw [s.eject_one a A h] at h' ⊢
    have last:s.finalKey=q:=by
      simpa [BinaryTree.maxKey?,s.max_before] using max
    by_cases al:a≤ L
    · obtain ⟨m,b,d,len⟩:=s.project L f C (BinaryTree.IsBST_right_of_IsBST h)
        (BinaryTree.IsBST_right_of_IsBST h') (last ▸ high)
      rw [view_le L f C h al,view_le L f C h' al,←b,←d]
      exact ⟨_,.matchTail _ _ m (by omega)⟩
    · rw [view_gt L f C h (lt_of_not_ge al),view_gt L f C h' (lt_of_not_ge al)]
      exact ⟨0,.quiet _⟩
end DequeSplay.RightCompiler.Pinned
end
/- BEGIN source module Splay.CompilerPinnedShelter -/
section
variable {α β γ:Type _}
namespace DequeSplay.RightCompiler.Pinned
open SplayTree
def frames:BinaryTree Nat→ List (Nat×DequeSplay.Tree)
  | .nil => []
  | .node x A B => (x,tree A)::frames B
theorem concat_frames (u v:BinaryTree Nat) :
    tree (rightSpineConcat u v)=Sheltered.chain (frames u) (tree v):=by
  induction u with
  | nil => rfl
  | node x A B _ ih => simp only [rightSpineConcat,tree,Sheltered.chain,frames,ih]
theorem sheltered_row (u:BinaryTree Nat) (z:Nat) (C:BinaryTree Nat) :
    ∃k,Row (tree (rightSpineConcat u (.node z .nil C))) (tree (.node z u C)) 0 0 k 0:=by
  cases u with
  | nil => exact ⟨0,.quiet _⟩
  | node a A B =>
    have old:=concat_frames B (.node z .nil C)
    have empty:=concat_frames B .nil
    have con_nil (u:BinaryTree Nat):rightSpineConcat u .nil=u:=by
      induction u <;> simp_all [rightSpineConcat]
    rw [con_nil] at empty
    change ∃k,Row (.node a (tree A) (tree (rightSpineConcat B (.node z .nil C))))
      (.node z (.node a (tree A) (tree B)) (tree C)) 0 0 k 0
    rw [old,empty]
    exact ⟨_,.sheltered a z (tree A) .nil (tree C) (frames B)⟩
end DequeSplay.RightCompiler.Pinned
end
/- BEGIN source module Solution.BSTProjections -/
section
variable {α β γ:Type _}
namespace Solution.BSTProjections
open SplayTree
section Helpers
open BinaryTree
private lemma isBSTAux_of_mem_bounds {α:Type} [LinearOrder α] {t:BinaryTree α}
    (h:t.IsBST) (lb ub:Option α)
    (hlo:∀ x ∈ t,lb.elim True (· < x))
    (hhi:∀ x ∈ t,ub.elim True (x < ·)) :
    t.IsBSTAux lb ub:=by
  induction t generalizing lb ub with
  | nil => exact .nil lb ub
  | node k l r ihl ihr =>
    refine .node (hlo k .here) (hhi k .here) ?_ ?_
    · exact ihl (IsBST_left_of_IsBST h) lb (some k)
        (fun x hx => hlo x (.left hx))
        (fun _ hx => lt_of_IsBST_left l k r h hx)
    · exact ihr (IsBST_right_of_IsBST h) (some k) ub
        (fun _ hx => gt_of_IsBST_right l k r h hx)
        (fun x hx => hhi x (.right hx))
private lemma isBSTNil {α:Type} [LinearOrder α]:(BinaryTree.nil:BinaryTree α).IsBST:=
  .nil none none
private lemma isBST_node_iff {α:Type} [LinearOrder α] (k:α) (l r:BinaryTree α) :
    (BinaryTree.node k l r).IsBST ↔
      (∀ x ∈ l,x < k) ∧ (∀ x ∈ r,k < x) ∧ l.IsBST ∧ r.IsBST:=by
  constructor
  · intro h
    exact ⟨fun _ hx => lt_of_IsBST_left l k r h hx,
      fun _ hx => gt_of_IsBST_right l k r h hx,
      IsBST_left_of_IsBST h,IsBST_right_of_IsBST h⟩
  · rintro ⟨hlt,hgt,hl,hr⟩
    refine IsBSTAux.node trivial trivial ?_ ?_
    · exact isBSTAux_of_mem_bounds hl none (some k) (by simp) hlt
    · exact isBSTAux_of_mem_bounds hr (some k) none hgt (by simp)
private def revMap {α β:Type} (f:α → β):BinaryTree α → BinaryTree β
  | .nil => .nil
  | .node k l r => .node (f k) (revMap f r) (revMap f l)
private def dualTree {α:Type} (t:BinaryTree α):BinaryTree αᵒᵈ:=
  revMap OrderDual.toDual t
private def undualTree {α:Type} (t:BinaryTree αᵒᵈ):BinaryTree α:=
  revMap OrderDual.ofDual t
@[simp] private lemma dualTree_nil {α:Type}:dualTree (.nil:BinaryTree α) = .nil:=rfl
@[simp] private lemma dualTree_node {α:Type} (k:α) (l r:BinaryTree α) :
    dualTree (.node k l r) = .node (OrderDual.toDual k) (dualTree r) (dualTree l):=rfl
@[simp] private lemma undualTree_nil {α:Type}:undualTree (.nil:BinaryTree αᵒᵈ) = .nil:=rfl
@[simp] private lemma undualTree_node {α:Type} (k:αᵒᵈ) (l r:BinaryTree αᵒᵈ) :
    undualTree (.node k l r) = .node (OrderDual.ofDual k) (undualTree r) (undualTree l):=rfl
@[simp] private lemma undualTree_dualTree {α:Type} (t:BinaryTree α) :
    undualTree (dualTree t) = t:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr => simp [ihl,ihr]
@[simp] private lemma dualTree_undualTree {α:Type} (t:BinaryTree αᵒᵈ) :
    dualTree (undualTree t) = t:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr => simp [ihl,ihr]
@[simp] private lemma dualTree_eq_nil_iff {α:Type} (t:BinaryTree α) :
    dualTree t = .nil ↔ t = .nil:=by
  cases t <;> simp
@[simp] private lemma mem_dualTree_iff {α:Type} (t:BinaryTree α) (v:α) :
    OrderDual.toDual v ∈ dualTree t ↔ v ∈ t:=by
  induction t with
  | nil => simp
  | node k l r ihl ihr =>
    simp only [dualTree_node,mem_node_iff,OrderDual.toDual.injective.eq_iff,ihl,ihr]
    tauto
@[simp] private lemma mem_undualTree_iff {α:Type} (u:BinaryTree αᵒᵈ) (w:α) :
    w ∈ undualTree u ↔ OrderDual.toDual w ∈ u:=by
  rw [← mem_dualTree_iff (undualTree u) w,dualTree_undualTree]
private lemma dualTree_isBST {α:Type} [LinearOrder α] {t:BinaryTree α} (ht:t.IsBST) :
    (dualTree t).IsBST:=by
  induction t with
  | nil => exact isBSTNil
  | node k l r ihl ihr =>
    obtain ⟨hlt,hgt,hl,hr⟩:=(isBST_node_iff k l r).mp ht
    rw [dualTree_node,isBST_node_iff]
    refine ⟨?_,?_,ihr hr,ihl hl⟩
    · intro x hx
      have hxr:OrderDual.ofDual x ∈ r:=(mem_dualTree_iff r (OrderDual.ofDual x)).mp hx
      exact hgt (OrderDual.ofDual x) hxr
    · intro x hx
      have hxl:OrderDual.ofDual x ∈ l:=(mem_dualTree_iff l (OrderDual.ofDual x)).mp hx
      exact hlt (OrderDual.ofDual x) hxl
private lemma undualTree_isBST {α:Type} [LinearOrder α] {u:BinaryTree αᵒᵈ} (hu:u.IsBST) :
    (undualTree u).IsBST:=by
  induction u with
  | nil => exact isBSTNil
  | node k l r ihl ihr =>
    obtain ⟨hlt,hgt,hl,hr⟩:=(isBST_node_iff k l r).mp hu
    rw [undualTree_node,isBST_node_iff]
    refine ⟨?_,?_,ihr hr,ihl hl⟩
    · intro w hw
      exact hgt (OrderDual.toDual w) ((mem_undualTree_iff r w).mp hw)
    · intro w hw
      exact hlt (OrderDual.toDual w) ((mem_undualTree_iff l w).mp hw)
private lemma lcaBST_dualTree {α:Type} [LinearOrder α] (t:BinaryTree α) (x y:α) :
    lcaBST (dualTree t) (OrderDual.toDual x) (OrderDual.toDual y) =
      (lcaBST t x y).map OrderDual.toDual:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr =>
    simp only [dualTree_node,lcaBST,OrderDual.toDual_lt_toDual]
    by_cases h1:x < k ∧ y < k
    · have h2:¬(k < x ∧ k < y):=fun h => lt_asymm h1.1 h.1
      simp [h1,h2,ihl]
    · by_cases h2:k < x ∧ k < y
      · simp [h1,h2,ihr]
      · simp [h1,h2]
private lemma isLCAClosed_dualTree_iff {α:Type} [LinearOrder α] (t:BinaryTree α) (S:Set α) :
    IsLCAClosed (dualTree t) (OrderDual.ofDual ⁻¹' S) ↔ IsLCAClosed t S:=by
  constructor
  · intro hd x hx y hy hxS hyS z hz
    have hdx:OrderDual.toDual x ∈ dualTree t:=(mem_dualTree_iff t x).mpr hx
    have hdy:OrderDual.toDual y ∈ dualTree t:=(mem_dualTree_iff t y).mpr hy
    have hdz:lcaBST (dualTree t) (OrderDual.toDual x) (OrderDual.toDual y) =
        some (OrderDual.toDual z):=by
      rw [lcaBST_dualTree,hz]; rfl
    exact hd _ hdx _ hdy hxS hyS _ hdz
  · intro h x hx y hy hxS hyS z hz
    have hx':OrderDual.ofDual x ∈ t:=(mem_dualTree_iff t (OrderDual.ofDual x)).mp hx
    have hy':OrderDual.ofDual y ∈ t:=(mem_dualTree_iff t (OrderDual.ofDual y)).mp hy
    have hz':=lcaBST_dualTree t (OrderDual.ofDual x) (OrderDual.ofDual y)
    simp only [OrderDual.toDual_ofDual] at hz'
    rw [hz] at hz'
    cases h_lca:lcaBST t (OrderDual.ofDual x) (OrderDual.ofDual y) with
    | none => simp [h_lca] at hz'
    | some w =>
      simp only [h_lca,Option.map_some,Option.some.injEq] at hz'
      have hwS:w ∈ S:=h _ hx' _ hy' hxS hyS w h_lca
      subst hz'
      exact hwS
@[simp] private lemma restrictTree_nil {α:Type} (S:Set α) :
    restrictTree (.nil:BinaryTree α) S = .nil:=rfl
private lemma restrictTree_node_mem {α:Type} {u:α} {A B:BinaryTree α} {S:Set α}
    (hu:u ∈ S) :
    restrictTree (.node u A B) S = .node u (restrictTree A S) (restrictTree B S):=by
  conv_lhs => unfold restrictTree
  simp [hu]
private lemma restrictTree_node_not_mem_right {α:Type} {u:α} {A B:BinaryTree α} {S:Set α}
    (hu:u ∉ S) (hB:∃ b ∈ B,b ∈ S) :
    restrictTree (.node u A B) S = restrictTree B S:=by
  conv_lhs => unfold restrictTree
  simp [hu,hB]
private lemma restrictTree_node_not_mem_not_right {α:Type} {u:α} {A B:BinaryTree α}
    {S:Set α} (hu:u ∉ S) (hB:¬∃ b ∈ B,b ∈ S) :
    restrictTree (.node u A B) S = restrictTree A S:=by
  conv_lhs => unfold restrictTree
  simp [hu,hB]
private lemma restrictTree_eq_nil_of_disjoint {α:Type} (t:BinaryTree α) (S:Set α)
    (h:∀ x ∈ t,x ∉ S):restrictTree t S = .nil:=by
  induction t with
  | nil => rfl
  | node u A B ihA _ =>
    have hu:u ∉ S:=h u .here
    have hB:¬∃ b ∈ B,b ∈ S:=by
      rintro ⟨b,hb,hbS⟩
      exact h b (.right hb) hbS
    rw [restrictTree_node_not_mem_not_right hu hB]
    exact ihA (fun a ha => h a (.left ha))
private lemma restrictTree_node_not_mem_right_disjoint {α:Type} {u:α} {A B:BinaryTree α}
    {S:Set α} (hu:u ∉ S) (hB:∀ b ∈ B,b ∉ S) :
    restrictTree (.node u A B) S = restrictTree A S:=by
  apply restrictTree_node_not_mem_not_right hu
  rintro ⟨b,hb,hbS⟩
  exact hB b hb hbS
private lemma restrictTree_node_not_mem_left_disjoint {α:Type} {u:α} {A B:BinaryTree α}
    {S:Set α} (hu:u ∉ S) (hA:∀ a ∈ A,a ∉ S) :
    restrictTree (.node u A B) S = restrictTree B S:=by
  by_cases hB:∃ b ∈ B,b ∈ S
  · exact restrictTree_node_not_mem_right hu hB
  · rw [restrictTree_node_not_mem_not_right hu hB,
      restrictTree_eq_nil_of_disjoint A S hA,
      restrictTree_eq_nil_of_disjoint B S (fun b hb hbS => hB ⟨b,hb,hbS⟩)]
private lemma isLCAClosed_left {α:Type} [LinearOrder α] {u:α} {A B:BinaryTree α} {S:Set α}
    (ht:(BinaryTree.node u A B).IsBST) (hLCA:IsLCAClosed (.node u A B) S) :
    IsLCAClosed A S:=by
  obtain ⟨hlt,_,_,_⟩:=(isBST_node_iff u A B).mp ht
  intro x hx y hy hxS hyS z hz
  have hxy:x < u ∧ y < u:=⟨hlt x hx,hlt y hy⟩
  have hz':lcaBST (.node u A B) x y = some z:=by simp [lcaBST,hxy,hz]
  exact hLCA x (.left hx) y (.left hy) hxS hyS z hz'
private lemma isLCAClosed_right {α:Type} [LinearOrder α] {u:α} {A B:BinaryTree α} {S:Set α}
    (ht:(BinaryTree.node u A B).IsBST) (hLCA:IsLCAClosed (.node u A B) S) :
    IsLCAClosed B S:=by
  obtain ⟨_,hgt,_,_⟩:=(isBST_node_iff u A B).mp ht
  intro x hx y hy hxS hyS z hz
  have hxy:u < x ∧ u < y:=⟨hgt x hx,hgt y hy⟩
  have hnot:¬(x < u ∧ y < u):=fun h => lt_asymm h.1 hxy.1
  have hz':lcaBST (.node u A B) x y = some z:=by simp [lcaBST,hnot,hxy,hz]
  exact hLCA x (.right hx) y (.right hy) hxS hyS z hz'
private lemma isLCAClosed_not_both_sides {α:Type} [LinearOrder α] {u:α} {A B:BinaryTree α}
    {S:Set α} (ht:(BinaryTree.node u A B).IsBST) (hLCA:IsLCAClosed (.node u A B) S)
    (hu:u ∉ S) {a b:α} (ha:a ∈ A) (haS:a ∈ S) (hb:b ∈ B) (hbS:b ∈ S):False:=by
  obtain ⟨hlt,hgt,_,_⟩:=(isBST_node_iff u A B).mp ht
  have hau:a < u:=hlt a ha
  have hub:u < b:=hgt b hb
  have h1:¬(a < u ∧ b < u):=fun h => lt_asymm hub h.2
  have h2:¬(u < a ∧ u < b):=fun h => lt_asymm hau h.1
  have hlca:lcaBST (.node u A B) a b = some u:=by simp [lcaBST,h1,h2]
  exact hu (hLCA a (.left ha) b (.right hb) haS hbS u hlca)
private lemma mem_restrictTree_iff {α:Type} [LinearOrder α] (t:BinaryTree α) (S:Set α)
    (ht:t.IsBST) (hLCA:IsLCAClosed t S) (v:α) :
    v ∈ restrictTree t S ↔ v ∈ t ∧ v ∈ S:=by
  induction t with
  | nil => simp
  | node u A B ihA ihB =>
    obtain ⟨_,_,hA,hB⟩:=(isBST_node_iff u A B).mp ht
    have hLCAA:=isLCAClosed_left ht hLCA
    have hLCAB:=isLCAClosed_right ht hLCA
    by_cases hu:u ∈ S
    · rw [restrictTree_node_mem hu,mem_node_iff,mem_node_iff,ihA hA hLCAA,ihB hB hLCAB]
      constructor
      · rintro (rfl | ⟨hv,hvS⟩ | ⟨hv,hvS⟩)
        · exact ⟨Or.inl rfl,hu⟩
        · exact ⟨Or.inr (Or.inl hv),hvS⟩
        · exact ⟨Or.inr (Or.inr hv),hvS⟩
      · rintro ⟨rfl | hv | hv,hvS⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hv,hvS⟩)
        · exact Or.inr (Or.inr ⟨hv,hvS⟩)
    · by_cases hBS:∃ b ∈ B,b ∈ S
      · rw [restrictTree_node_not_mem_right hu hBS,ihB hB hLCAB,mem_node_iff]
        rcases hBS with ⟨b,hb,hbS⟩
        constructor
        · rintro ⟨hv,hvS⟩
          exact ⟨Or.inr (Or.inr hv),hvS⟩
        · rintro ⟨rfl | hv | hv,hvS⟩
          · exact absurd hvS hu
          · exact absurd (isLCAClosed_not_both_sides ht hLCA hu hv hvS hb hbS) id
          · exact ⟨hv,hvS⟩
      · rw [restrictTree_node_not_mem_not_right hu hBS,ihA hA hLCAA,mem_node_iff]
        constructor
        · rintro ⟨hv,hvS⟩
          exact ⟨Or.inr (Or.inl hv),hvS⟩
        · rintro ⟨rfl | hv | hv,hvS⟩
          · exact absurd hvS hu
          · exact ⟨hv,hvS⟩
          · exact absurd ⟨v,hv,hvS⟩ hBS
private lemma restrictTree_isBST {α:Type} [LinearOrder α] (t:BinaryTree α) (S:Set α)
    (ht:t.IsBST) (hLCA:IsLCAClosed t S) :
    (restrictTree t S).IsBST:=by
  induction t with
  | nil => exact isBSTNil
  | node u A B ihA ihB =>
    obtain ⟨hlt,hgt,hA,hB⟩:=(isBST_node_iff u A B).mp ht
    have hLCAA:=isLCAClosed_left ht hLCA
    have hLCAB:=isLCAClosed_right ht hLCA
    by_cases hu:u ∈ S
    · rw [restrictTree_node_mem hu,isBST_node_iff]
      refine ⟨?_,?_,ihA hA hLCAA,ihB hB hLCAB⟩
      · intro x hx
        exact hlt x ((mem_restrictTree_iff A S hA hLCAA x).mp hx).1
      · intro x hx
        exact hgt x ((mem_restrictTree_iff B S hB hLCAB x).mp hx).1
    · by_cases hBS:∃ b ∈ B,b ∈ S
      · rw [restrictTree_node_not_mem_right hu hBS]
        exact ihB hB hLCAB
      · rw [restrictTree_node_not_mem_not_right hu hBS]
        exact ihA hA hLCAA
private lemma dualTree_restrictTree {α:Type} [LinearOrder α] (t:BinaryTree α) (S:Set α)
    (ht:t.IsBST) (hLCA:IsLCAClosed t S) :
    restrictTree (dualTree t) (OrderDual.ofDual ⁻¹' S) = dualTree (restrictTree t S):=by
  induction t with
  | nil => rfl
  | node u A B ihA ihB =>
    obtain ⟨_,_,hA,hB⟩:=(isBST_node_iff u A B).mp ht
    have hLCAA:=isLCAClosed_left ht hLCA
    have hLCAB:=isLCAClosed_right ht hLCA
    let Sod:Set αᵒᵈ:=OrderDual.ofDual ⁻¹' S
    by_cases hu:u ∈ S
    · have hud:OrderDual.toDual u ∈ Sod:=hu
      rw [dualTree_node,restrictTree_node_mem hud,restrictTree_node_mem hu,dualTree_node,
        ihA hA hLCAA,ihB hB hLCAB]
    · have hud:OrderDual.toDual u ∉ Sod:=hu
      by_cases hBS:∃ b ∈ B,b ∈ S
      · rcases hBS with ⟨b,hb,hbS⟩
        have hA_disj:∀ a ∈ dualTree A,a ∉ Sod:=by
          intro a ha haS
          have ha':OrderDual.ofDual a ∈ A:=(mem_dualTree_iff A (OrderDual.ofDual a)).mp ha
          exact isLCAClosed_not_both_sides ht hLCA hu ha' haS hb hbS
        rw [restrictTree_node_not_mem_right hu ⟨b,hb,hbS⟩,dualTree_node,
          restrictTree_node_not_mem_right_disjoint hud hA_disj]
        exact ihB hB hLCAB
      · have hB_disj:∀ b ∈ dualTree B,b ∉ Sod:=by
          intro b hb hbS
          have hb':OrderDual.ofDual b ∈ B:=(mem_dualTree_iff B (OrderDual.ofDual b)).mp hb
          exact hBS ⟨OrderDual.ofDual b,hb',hbS⟩
        rw [restrictTree_node_not_mem_not_right hu hBS,dualTree_node,
          restrictTree_node_not_mem_left_disjoint hud hB_disj]
        exact ihA hA hLCAA
private lemma mem_of_subtreeAtKey_node {α:Type} [LinearOrder α] {t L R:BinaryTree α} {p q:α}
    (h:subtreeAtKey t p = .node q L R):p ∈ t ∧ q = p:=by
  induction t with
  | nil => simp [subtreeAtKey] at h
  | node k l r ihl ihr =>
    simp only [subtreeAtKey] at h
    split_ifs at h with h1 h2
    · obtain ⟨hp,hq⟩:=ihl h
      exact ⟨.left hp,hq⟩
    · obtain ⟨hp,hq⟩:=ihr h
      exact ⟨.right hp,hq⟩
    · injection h with hqk _ _
      have hpk:p = k:=le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      exact ⟨hpk ▸ .here,hqk.symm.trans hpk.symm⟩
private lemma isRightRotEdge_iff {α:Type} [LinearOrder α] (t:BinaryTree α) (x p:α) :
    IsRightRotEdge t x p ↔ ∃ A B C,subtreeAtKey t p = .node p (.node x A B) C:=by
  constructor
  · rintro ⟨A,B,C,_,h⟩; exact ⟨A,B,C,h⟩
  · rintro ⟨A,B,C,h⟩; exact ⟨A,B,C,(mem_of_subtreeAtKey_node h).1,h⟩
private lemma isLeftRotEdge_iff {α:Type} [LinearOrder α] (t:BinaryTree α) (x p:α) :
    IsLeftRotEdge t x p ↔ ∃ A B C,subtreeAtKey t p = .node p A (.node x B C):=by
  constructor
  · rintro ⟨A,B,C,_,h⟩; exact ⟨A,B,C,h⟩
  · rintro ⟨A,B,C,h⟩; exact ⟨A,B,C,(mem_of_subtreeAtKey_node h).1,h⟩
private lemma subtreeAtKey_dualTree {α:Type} [LinearOrder α] (t:BinaryTree α) (v:α) :
    subtreeAtKey (dualTree t) (OrderDual.toDual v) = dualTree (subtreeAtKey t v):=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr =>
    simp only [dualTree_node,subtreeAtKey,OrderDual.toDual_lt_toDual]
    by_cases h1:v < k
    · have h2:¬(k < v):=lt_asymm h1
      simp [h1,h2,ihl]
    · by_cases h2:k < v
      · simp [h1,h2,ihr]
      · simp [h1,h2]
private lemma isLeftRotEdge_iff_dual {α:Type} [LinearOrder α] (t:BinaryTree α) (x p:α) :
    IsLeftRotEdge t x p ↔ IsRightRotEdge (dualTree t) (OrderDual.toDual x) (OrderDual.toDual p):=by
  rw [isLeftRotEdge_iff,isRightRotEdge_iff]
  constructor
  · rintro ⟨A,B,C,h⟩
    refine ⟨dualTree C,dualTree B,dualTree A,?_⟩
    rw [subtreeAtKey_dualTree,h]
    rfl
  · rintro ⟨A',B',C',h⟩
    refine ⟨undualTree C',undualTree B',undualTree A',?_⟩
    have h':=congrArg undualTree h
    rw [subtreeAtKey_dualTree,undualTree_dualTree] at h'
    exact h'
private lemma mem_rotateRightEdge_iff {α:Type} [LinearOrder α] (t:BinaryTree α) (x p w:α) :
    w ∈ rotateRightEdge t x p ↔ w ∈ t:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr =>
    simp only [rotateRightEdge]
    split_ifs with h1 h2
    · simp [mem_node_iff,ihl]
    · simp [mem_node_iff,ihr]
    · rcases l with _ | ⟨lx,a,b⟩
      · rfl
      · dsimp only
        split_ifs with hlx
        · simp only [mem_node_iff]
          tauto
        · rfl
private lemma rotateRightEdge_isBST {α:Type} [LinearOrder α] {t:BinaryTree α}
    (ht:t.IsBST) (x p:α):(rotateRightEdge t x p).IsBST:=by
  induction t with
  | nil => exact isBSTNil
  | node k l r ihl ihr =>
    obtain ⟨hlt,hgt,hl,hr⟩:=(isBST_node_iff k l r).mp ht
    simp only [rotateRightEdge]
    split_ifs with h1 h2
    · rw [isBST_node_iff]
      exact ⟨fun w hw => hlt w ((mem_rotateRightEdge_iff l x p w).mp hw),hgt,ihl hl,hr⟩
    · rw [isBST_node_iff]
      exact ⟨hlt,fun w hw => hgt w ((mem_rotateRightEdge_iff r x p w).mp hw),hl,ihr hr⟩
    · rcases l with _ | ⟨lx,a,b⟩
      · exact ht
      · dsimp only
        split_ifs with hlx
        · obtain ⟨ha_lt,hb_gt,ha_bst,hb_bst⟩:=(isBST_node_iff lx a b).mp hl
          have hlx_lt_k:lx < k:=hlt lx .here
          have hb_lt_k:∀ w ∈ b,w < k:=fun w hw => hlt w (.right hw)
          have hkbr_bst:(BinaryTree.node k b r).IsBST:=
            (isBST_node_iff k b r).mpr ⟨hb_lt_k,hgt,hb_bst,hr⟩
          rw [isBST_node_iff]
          refine ⟨ha_lt,?_,ha_bst,hkbr_bst⟩
          intro w hw
          rcases mem_node_iff.mp hw with rfl | hwb | hwr
          · exact hlx_lt_k
          · exact hb_gt w hwb
          · exact lt_trans hlx_lt_k (hgt w hwr)
        · exact ht
private lemma dualTree_rotateLeftEdge {α:Type} [LinearOrder α] (t:BinaryTree α) (x p:α) :
    dualTree (rotateLeftEdge t x p) =
      rotateRightEdge (dualTree t) (OrderDual.toDual x) (OrderDual.toDual p):=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr =>
    simp only [rotateLeftEdge,dualTree_node,rotateRightEdge,OrderDual.toDual_lt_toDual]
    by_cases h1:p < k
    · have h2:¬(k < p):=lt_asymm h1
      simp [h1,h2,ihl]
    · by_cases h2:k < p
      · simp [h1,h2,ihr]
      · simp only [h1,h2,↓reduceIte]
        rcases r with _ | ⟨rx,b,c⟩
        · rfl
        · simp only [dualTree_node,OrderDual.toDual.injective.eq_iff]
          split_ifs <;> rfl
private lemma rotateLeftEdge_isBST {α:Type} [LinearOrder α] {t:BinaryTree α}
    (ht:t.IsBST) (x p:α):(rotateLeftEdge t x p).IsBST:=by
  have hd:(dualTree (rotateLeftEdge t x p)).IsBST:=by
    rw [dualTree_rotateLeftEdge]
    exact rotateRightEdge_isBST (dualTree_isBST ht) _ _
  simpa using undualTree_isBST hd
private lemma lem_3_1_right {α:Type} [LinearOrder α]
    (t:BinaryTree α) (S:Set α) (ht:t.IsBST) (hLCA:IsLCAClosed t S)
    (x y:α) (hEdge:IsRightRotEdge t x y)
    (hLCA':IsLCAClosed (rotateRightEdge t x y) S) :
    (x ∈ S ∧ y ∈ S →
      IsRightRotEdge (restrictTree t S) x y ∧
        restrictTree (rotateRightEdge t x y) S = rotateRightEdge (restrictTree t S) x y) ∧
    (¬(x ∈ S ∧ y ∈ S) →
      restrictTree (rotateRightEdge t x y) S = restrictTree t S):=by
  induction t with
  | nil =>
    rw [isRightRotEdge_iff] at hEdge
    rcases hEdge with ⟨_,_,_,h⟩
    simp [subtreeAtKey] at h
  | node k l r ihl ihr =>
    obtain ⟨_,_,hl,hr⟩:=(isBST_node_iff k l r).mp ht
    have hLCAl:=isLCAClosed_left ht hLCA
    have hLCAr:=isLCAClosed_right ht hLCA
    by_cases hyk:y < k
    · have hEdgel:IsRightRotEdge l x y:=by
        rw [isRightRotEdge_iff] at hEdge ⊢
        simpa [subtreeAtKey,hyk] using hEdge
      have hrot:rotateRightEdge (.node k l r) x y = .node k (rotateRightEdge l x y) r:=by
        simp [rotateRightEdge,hyk]
      rw [hrot] at hLCA' ⊢
      have ht'_bst:(BinaryTree.node k (rotateRightEdge l x y) r).IsBST:=by
        rw [← hrot]; exact rotateRightEdge_isBST ht x y
      have hLCAl':IsLCAClosed (rotateRightEdge l x y) S:=isLCAClosed_left ht'_bst hLCA'
      obtain ⟨ih1,ih2⟩:=ihl hl hLCAl hEdgel hLCAl'
      have hyl:y ∈ l:=hEdgel.choose_spec.choose_spec.choose_spec.1
      constructor
      · rintro ⟨hxS,hyS⟩
        obtain ⟨hEdge_lS,hEq_lS⟩:=ih1 ⟨hxS,hyS⟩
        by_cases hkS:k ∈ S
        · rw [restrictTree_node_mem hkS,restrictTree_node_mem hkS,hEq_lS]
          refine ⟨?_,?_⟩
          · rw [isRightRotEdge_iff] at hEdge_lS ⊢
            simpa [subtreeAtKey,hyk] using hEdge_lS
          · simp [rotateRightEdge,hyk]
        · have hr_disj:∀ b ∈ r,b ∉ S:=
            fun b hb hbS => isLCAClosed_not_both_sides ht hLCA hkS hyl hyS hb hbS
          rw [restrictTree_node_not_mem_right_disjoint hkS hr_disj,
            restrictTree_node_not_mem_right_disjoint hkS hr_disj]
          exact ⟨hEdge_lS,hEq_lS⟩
      · intro hnot
        have hEq_lS:=ih2 hnot
        by_cases hkS:k ∈ S
        · rw [restrictTree_node_mem hkS,restrictTree_node_mem hkS,hEq_lS]
        · by_cases hrS:∃ b ∈ r,b ∈ S
          · rw [restrictTree_node_not_mem_right hkS hrS,
              restrictTree_node_not_mem_right hkS hrS]
          · rw [restrictTree_node_not_mem_not_right hkS hrS,
              restrictTree_node_not_mem_not_right hkS hrS,hEq_lS]
    · by_cases hky:k < y
      · have hnot_yk:¬(y < k):=lt_asymm hky
        have hEdger:IsRightRotEdge r x y:=by
          rw [isRightRotEdge_iff] at hEdge ⊢
          simpa [subtreeAtKey,hnot_yk,hky] using hEdge
        have hrot:rotateRightEdge (.node k l r) x y = .node k l (rotateRightEdge r x y):=by
          simp [rotateRightEdge,hnot_yk,hky]
        rw [hrot] at hLCA' ⊢
        have ht'_bst:(BinaryTree.node k l (rotateRightEdge r x y)).IsBST:=by
          rw [← hrot]; exact rotateRightEdge_isBST ht x y
        have hLCAr':IsLCAClosed (rotateRightEdge r x y) S:=isLCAClosed_right ht'_bst hLCA'
        obtain ⟨ih1,ih2⟩:=ihr hr hLCAr hEdger hLCAr'
        have hyr:y ∈ r:=hEdger.choose_spec.choose_spec.choose_spec.1
        constructor
        · rintro ⟨hxS,hyS⟩
          obtain ⟨hEdge_rS,hEq_rS⟩:=ih1 ⟨hxS,hyS⟩
          by_cases hkS:k ∈ S
          · rw [restrictTree_node_mem hkS,restrictTree_node_mem hkS,hEq_rS]
            refine ⟨?_,?_⟩
            · rw [isRightRotEdge_iff] at hEdge_rS ⊢
              simpa [subtreeAtKey,hnot_yk,hky] using hEdge_rS
            · simp [rotateRightEdge,hnot_yk,hky]
          · have hrS:∃ b ∈ r,b ∈ S:=⟨y,hyr,hyS⟩
            have hr'S:∃ b ∈ rotateRightEdge r x y,b ∈ S:=
              ⟨y,(mem_rotateRightEdge_iff r x y y).mpr hyr,hyS⟩
            rw [restrictTree_node_not_mem_right hkS hrS,
              restrictTree_node_not_mem_right hkS hr'S]
            exact ⟨hEdge_rS,hEq_rS⟩
        · intro hnot
          have hEq_rS:=ih2 hnot
          by_cases hkS:k ∈ S
          · rw [restrictTree_node_mem hkS,restrictTree_node_mem hkS,hEq_rS]
          · have hr'_iff:(∃ b ∈ rotateRightEdge r x y,b ∈ S) ↔ (∃ b ∈ r,b ∈ S):=by
              constructor
              · rintro ⟨b,hb,hbS⟩; exact ⟨b,(mem_rotateRightEdge_iff r x y b).mp hb,hbS⟩
              · rintro ⟨b,hb,hbS⟩; exact ⟨b,(mem_rotateRightEdge_iff r x y b).mpr hb,hbS⟩
            by_cases hrS:∃ b ∈ r,b ∈ S
            · rw [restrictTree_node_not_mem_right hkS hrS,
                restrictTree_node_not_mem_right hkS (hr'_iff.mpr hrS),hEq_rS]
            · rw [restrictTree_node_not_mem_not_right hkS hrS,
                restrictTree_node_not_mem_not_right hkS (mt hr'_iff.mp hrS)]
      ·
        have hy_eq:y = k:=le_antisymm (not_lt.mp hky) (not_lt.mp hyk)
        subst hy_eq
        rw [isRightRotEdge_iff] at hEdge
        rcases hEdge with ⟨A,B,C,hsub⟩
        simp only [subtreeAtKey,lt_irrefl,↓reduceIte] at hsub
        injection hsub with _ hl_eq hr_eq
        subst l r
        have hrot:rotateRightEdge (.node y (.node x A B) C) x y = .node x A (.node y B C):=by
          simp [rotateRightEdge]
        rw [hrot] at hLCA' ⊢
        have ht'_bst:(BinaryTree.node x A (.node y B C)).IsBST:=by
          rw [← hrot]; exact rotateRightEdge_isBST ht x y
        constructor
        · rintro ⟨hxS,hyS⟩
          rw [restrictTree_node_mem hyS,restrictTree_node_mem hxS,
            restrictTree_node_mem hxS,restrictTree_node_mem hyS]
          refine ⟨?_,?_⟩
          · rw [isRightRotEdge_iff]
            exact ⟨restrictTree A S,restrictTree B S,restrictTree C S,by simp [subtreeAtKey]⟩
          · simp [rotateRightEdge]
        · intro hnot
          by_cases hxS:x ∈ S
          · have hyS:y ∉ S:=fun hyS => hnot ⟨hxS,hyS⟩
            have hC_disj:∀ c ∈ C,c ∉ S:=
              fun c hc hcS => isLCAClosed_not_both_sides ht hLCA hyS .here hxS hc hcS
            rw [restrictTree_node_mem hxS,
              restrictTree_node_not_mem_right_disjoint hyS hC_disj,
              restrictTree_node_not_mem_right_disjoint hyS hC_disj,
              restrictTree_node_mem hxS]
          · by_cases hyS:y ∈ S
            · have hA_disj:∀ a ∈ A,a ∉ S:=
                fun a ha haS => isLCAClosed_not_both_sides ht'_bst hLCA' hxS ha haS .here hyS
              rw [restrictTree_node_not_mem_left_disjoint hxS hA_disj,
                restrictTree_node_mem hyS,
                restrictTree_node_mem hyS,
                restrictTree_node_not_mem_left_disjoint hxS hA_disj]
            · by_cases hCS:∃ c ∈ C,c ∈ S
              · rcases hCS with ⟨c,hc,hcS⟩
                have hA_disj:∀ a ∈ A,a ∉ S:=
                  fun a ha haS => isLCAClosed_not_both_sides ht hLCA hyS (.left ha) haS hc hcS
                have hB_disj:∀ b ∈ B,b ∉ S:=
                  fun b hb hbS => isLCAClosed_not_both_sides ht hLCA hyS (.right hb) hbS hc hcS
                rw [restrictTree_node_not_mem_left_disjoint hxS hA_disj,
                  restrictTree_node_not_mem_left_disjoint hyS hB_disj,
                  restrictTree_node_not_mem_right hyS ⟨c,hc,hcS⟩]
              · have hC_disj:∀ c ∈ C,c ∉ S:=fun c hc hcS => hCS ⟨c,hc,hcS⟩
                have hyBC_eq:restrictTree (.node y B C) S = restrictTree B S:=
                  restrictTree_node_not_mem_right_disjoint hyS hC_disj
                rw [restrictTree_node_not_mem_right_disjoint hyS hC_disj]
                by_cases hBS:∃ b ∈ B,b ∈ S
                · rcases hBS with ⟨b,hb,hbS⟩
                  rw [restrictTree_node_not_mem_right hxS ⟨b,.left hb,hbS⟩,hyBC_eq,
                    restrictTree_node_not_mem_right hxS ⟨b,hb,hbS⟩]
                · have hyBC_not:¬∃ d ∈ BinaryTree.node y B C,d ∈ S:=by
                    rintro ⟨d,hd,hdS⟩
                    rcases mem_node_iff.mp hd with rfl | hdb | hdc
                    · exact hyS hdS
                    · exact hBS ⟨d,hdb,hdS⟩
                    · exact hC_disj d hdc hdS
                  rw [restrictTree_node_not_mem_not_right hxS hyBC_not,
                    restrictTree_node_not_mem_not_right hxS hBS]
private lemma minKey?_eq_none_iff {α:Type} (t:BinaryTree α) :
    t.minKey? = none ↔ t = .nil:=by
  cases t with
  | nil => simp [minKey?]
  | node k l r =>
    simp only [minKey?,reduceCtorEq,iff_false]
    cases l.minKey? <;> simp
private lemma mem_of_minKey? {α:Type} {t:BinaryTree α} {m:α} (h:t.minKey? = some m) :
    m ∈ t:=by
  induction t generalizing m with
  | nil => simp [minKey?] at h
  | node k l r ihl _ =>
    simp only [minKey?] at h
    cases hl:l.minKey? with
    | none =>
      rw [hl] at h
      injection h with hEq
      exact hEq ▸ .here
    | some m' =>
      rw [hl] at h
      injection h with hEq
      exact .left (ihl (hEq ▸ hl))
private lemma mem_spliceMin_sub {α:Type} {t:BinaryTree α} {v:α} (hv:v ∈ spliceMin t) :
    v ∈ t:=by
  induction t with
  | nil => simp [spliceMin] at hv
  | node k l r ihl _ =>
    rcases l with _ | ⟨lk,ll,lr⟩
    · simp only [spliceMin] at hv
      exact .right hv
    · change v ∈ BinaryTree.node k (spliceMin (.node lk ll lr)) r at hv
      rw [mem_node_iff] at hv
      rcases hv with rfl | hvl | hvr
      · exact .here
      · exact .left (ihl hvl)
      · exact .right hvr
private lemma spliceMin_isBST {α:Type} [LinearOrder α] {t:BinaryTree α} (ht:t.IsBST) :
    (spliceMin t).IsBST:=by
  induction t with
  | nil => exact isBSTNil
  | node k l r ihl _ =>
    obtain ⟨hlt,hgt,hl,hr⟩:=(isBST_node_iff k l r).mp ht
    rcases l with _ | ⟨lk,ll,lr⟩
    · exact hr
    · simp only [spliceMin,isBST_node_iff]
      exact ⟨fun v hv => hlt v (mem_spliceMin_sub hv),hgt,ihl hl,hr⟩
private lemma lcaBST_spliceMin {α:Type} [LinearOrder α] {t:BinaryTree α} (ht:t.IsBST)
    {x y:α} (hx:x ∈ spliceMin t) (hy:y ∈ spliceMin t) :
    lcaBST (spliceMin t) x y = lcaBST t x y:=by
  induction t with
  | nil => simp [spliceMin] at hx
  | node k l r ihl _ =>
    obtain ⟨_,hgt,hl,_⟩:=(isBST_node_iff k l r).mp ht
    rcases l with _ | ⟨lk,ll,lr⟩
    · simp only [spliceMin] at hx hy ⊢
      have hkx:k < x:=hgt x hx
      have hky:k < y:=hgt y hy
      have hnot:¬(x < k ∧ y < k):=fun h => lt_asymm hkx h.1
      simp [lcaBST,hnot,hkx,hky]
    · have hst:(BinaryTree.node k (spliceMin (.node lk ll lr)) r).IsBST:=by
        simpa [spliceMin] using spliceMin_isBST ht
      obtain ⟨_,hgt',_,_⟩:=(isBST_node_iff k (spliceMin (.node lk ll lr)) r).mp hst
      simp only [spliceMin] at hx hy ⊢
      conv_lhs => unfold lcaBST
      conv_rhs => unfold lcaBST
      split_ifs with h1 h2
      · have hxl:x ∈ spliceMin (.node lk ll lr):=by
          rcases mem_node_iff.mp hx with rfl | hxl | hxr
          · exact absurd h1.1 (lt_irrefl _)
          · exact hxl
          · exact absurd h1.1 (not_lt.mpr (hgt' x hxr).le)
        have hyl:y ∈ spliceMin (.node lk ll lr):=by
          rcases mem_node_iff.mp hy with rfl | hyl | hyr
          · exact absurd h1.2 (lt_irrefl _)
          · exact hyl
          · exact absurd h1.2 (not_lt.mpr (hgt' y hyr).le)
        exact ihl hl hxl hyl
      · rfl
      · rfl
private lemma isLCAClosed_spliceMin {α:Type} [LinearOrder α] {t:BinaryTree α} (S:Set α)
    (ht:t.IsBST) (hLCA:IsLCAClosed t S) :
    IsLCAClosed (spliceMin t) S:=by
  intro x hx y hy hxS hyS z hz
  rw [lcaBST_spliceMin ht hx hy] at hz
  exact hLCA x (mem_spliceMin_sub hx) y (mem_spliceMin_sub hy) hxS hyS z hz
private lemma lem_3_1_spliceMin_aux {α:Type} [LinearOrder α]
    (t:BinaryTree α) (S:Set α) (ht:t.IsBST) (hLCA:IsLCAClosed t S)
    (xMin:α) (hMin:t.minKey? = some xMin) :
    (xMin ∈ S →
      (restrictTree t S).minKey? = some xMin ∧
        restrictTree (spliceMin t) S = spliceMin (restrictTree t S)) ∧
    (xMin ∉ S → restrictTree (spliceMin t) S = restrictTree t S):=by
  induction t with
  | nil => simp [minKey?] at hMin
  | node k l r ihl _ =>
    obtain ⟨_,_,hl,_⟩:=(isBST_node_iff k l r).mp ht
    have hLCAl:=isLCAClosed_left ht hLCA
    rcases l with _ | ⟨lk,ll,lr⟩
    · simp only [minKey?] at hMin
      injection hMin with hk
      subst hk
      simp only [spliceMin]
      constructor
      · intro hxS
        rw [restrictTree_node_mem hxS]
        simp [minKey?,spliceMin]
      · intro hxS
        rw [restrictTree_node_not_mem_left_disjoint hxS (by simp)]
    · have hl_ne:BinaryTree.node lk ll lr ≠ .nil:=by simp
      have hl_min:(BinaryTree.node lk ll lr).minKey? = some xMin:=by
        cases hlm:(BinaryTree.node lk ll lr).minKey? with
        | none => exact absurd ((minKey?_eq_none_iff _).mp hlm) hl_ne
        | some m =>
          have h1:(BinaryTree.node k (.node lk ll lr) r).minKey? = some m:=by
            change (match (BinaryTree.node lk ll lr).minKey? with
              | none => some k | some m => some m) = some m
            rw [hlm]
          rw [h1] at hMin
          exact hMin
      obtain ⟨ih1,ih2⟩:=ihl hl hLCAl hl_min
      have hxl:xMin ∈ BinaryTree.node lk ll lr:=mem_of_minKey? hl_min
      simp only [spliceMin]
      constructor
      · intro hxS
        obtain ⟨hmin_lS,hEq_lS⟩:=ih1 hxS
        have hlS_ne:restrictTree (.node lk ll lr) S ≠ .nil:=by
          intro hnil; simp [hnil,minKey?] at hmin_lS
        by_cases hkS:k ∈ S
        · rw [restrictTree_node_mem hkS,restrictTree_node_mem hkS,hEq_lS]
          rcases hrl:restrictTree (.node lk ll lr) S with _ | ⟨qk,ql,qr⟩
          · exact absurd hrl hlS_ne
          · rw [hrl] at hmin_lS
            refine ⟨?_,rfl⟩
            change (match (BinaryTree.node qk ql qr).minKey? with
              | none => some k | some m => some m) = some xMin
            rw [hmin_lS]
        · have hr_disj:∀ b ∈ r,b ∉ S:=
            fun b hb hbS => isLCAClosed_not_both_sides ht hLCA hkS hxl hxS hb hbS
          rw [restrictTree_node_not_mem_right_disjoint hkS hr_disj,
            restrictTree_node_not_mem_right_disjoint hkS hr_disj]
          exact ⟨hmin_lS,hEq_lS⟩
      · intro hxS
        have hEq_lS:=ih2 hxS
        by_cases hkS:k ∈ S
        · rw [restrictTree_node_mem hkS,restrictTree_node_mem hkS,hEq_lS]
        · by_cases hrS:∃ b ∈ r,b ∈ S
          · rw [restrictTree_node_not_mem_right hkS hrS,
              restrictTree_node_not_mem_right hkS hrS]
          · rw [restrictTree_node_not_mem_not_right hkS hrS,
              restrictTree_node_not_mem_not_right hkS hrS,hEq_lS]
private lemma minKey?_dualTree {α:Type} (t:BinaryTree α) :
    (dualTree t).minKey? = t.maxKey?.map OrderDual.toDual:=by
  induction t with
  | nil => rfl
  | node k l r _ ihr =>
    simp only [dualTree_node,minKey?,maxKey?,ihr]
    cases r.maxKey? <;> rfl
private lemma dualTree_spliceMax {α:Type} (t:BinaryTree α) :
    dualTree (spliceMax t) = spliceMin (dualTree t):=by
  induction t with
  | nil => rfl
  | node k l r _ ihr =>
    rcases r with _ | ⟨rk,rl,rr⟩
    · rfl
    · simp [spliceMax,spliceMin,ihr]
private lemma spliceMax_isBST {α:Type} [LinearOrder α] {t:BinaryTree α} (ht:t.IsBST) :
    (spliceMax t).IsBST:=by
  have hd:(dualTree (spliceMax t)).IsBST:=by
    rw [dualTree_spliceMax]
    exact spliceMin_isBST (dualTree_isBST ht)
  simpa using undualTree_isBST hd
private def descendLeft {α:Type}:BinaryTree α → List (α × BinaryTree α) →
    BinaryTree α × List (α × BinaryTree α)
  | .nil,acc => (.nil,acc)
  | .node _ .nil r,acc => (r,acc)
  | .node k l@(.node _ _ _) r,acc => descendLeft l ((k,r) :: acc)
private def attachLeft {α:Type}:BinaryTree α → List (α × BinaryTree α) → BinaryTree α
  | c,[] => c
  | c,(k,r) :: rest => attachLeft (.node k c r) rest
private def splayLeft {α:Type}:BinaryTree α → List (α × BinaryTree α) → BinaryTree α
  | c,[] => c
  | c,[(k1,r1)] => .node k1 c r1
  | c,(k1,r1) :: (k2,r2) :: rest => splayLeft (.node k1 c (.node k2 r1 r2)) rest
private def toFrameL {α:Type} (p:α × BinaryTree α):Frame α:=
  { dir:=.L,key:=p.1,sibling:=p.2 }
private lemma descendLeft_attach {α:Type} (t:BinaryTree α) (k:α)
    (acc:List (α × BinaryTree α)) (hmin:t.minKey? = some k) :
    attachLeft (.node k .nil (descendLeft t acc).1) (descendLeft t acc).2 =
      attachLeft t acc:=by
  induction t generalizing acc k with
  | nil => simp [minKey?] at hmin
  | node key l r ihl _ =>
    rcases l with _ | ⟨lk,ll,lr⟩
    · simp only [minKey?] at hmin
      injection hmin with hEq
      subst hEq
      simp [descendLeft]
    · have hl_ne:BinaryTree.node lk ll lr ≠ .nil:=by simp
      cases hl:(BinaryTree.node lk ll lr).minKey? with
      | none => exact absurd ((minKey?_eq_none_iff _).mp hl) hl_ne
      | some m =>
        have h1:(BinaryTree.node key (.node lk ll lr) r).minKey? = some m:=by
          change (match (BinaryTree.node lk ll lr).minKey? with
            | none => some key | some m => some m) = some m
          rw [hl]
        rw [h1] at hmin
        injection hmin with hEq
        subst hEq
        simpa [descendLeft,attachLeft] using ihl m ((key,r) :: acc) hl
private lemma leftSpine_attachLeft {α:Type} (c:BinaryTree α) (path:List (α × BinaryTree α)) :
    leftSpine (attachLeft c path) = leftSpine c ++ path.map Prod.fst:=by
  induction path generalizing c with
  | nil => simp [attachLeft]
  | cons hd rest ih =>
    rcases hd with ⟨v,R⟩
    simp [attachLeft,ih,leftSpine,List.append_assoc]
private lemma spliceMin_attachLeft {α:Type} (c:BinaryTree α) (path:List (α × BinaryTree α))
    (hc:c ≠ .nil) :
    spliceMin (attachLeft c path) = attachLeft (spliceMin c) path:=by
  induction path generalizing c with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨v,R⟩
    simp only [attachLeft]
    rw [ih (.node v c R) (by simp)]
    rcases c with _ | ⟨ck,cl,cr⟩
    · exact absurd rfl hc
    · rfl
private lemma isBST_attachLeft_head {α:Type} [LinearOrder α] (c:BinaryTree α)
    (path:List (α × BinaryTree α)) (h:(attachLeft c path).IsBST):c.IsBST:=by
  induction path generalizing c with
  | nil => exact h
  | cons hd rest ih =>
    exact IsBST_left_of_IsBST (ih (.node hd.1 c hd.2) h)
private lemma rotateRightEdge_attachLeft {α:Type} [LinearOrder α] (c:BinaryTree α)
    (path:List (α × BinaryTree α)) (x p:α)
    (hbst:(attachLeft c path).IsBST) (hp:p ∈ c) :
    rotateRightEdge (attachLeft c path) x p = attachLeft (rotateRightEdge c x p) path:=by
  induction path generalizing c with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨v,R⟩
    simp only [attachLeft]
    have hnode_bst:(BinaryTree.node v c R).IsBST:=isBST_attachLeft_head (.node v c R) rest hbst
    have hpv:p < v:=lt_of_IsBST_left c v R hnode_bst hp
    rw [ih (.node v c R) hbst (.left hp)]
    simp [rotateRightEdge,hpv]
private lemma splayLeft_eq_foldl_cascade {α:Type} [LinearOrder α] (c:BinaryTree α)
    (path:List (α × BinaryTree α)) (hbst:(attachLeft c path).IsBST) :
    splayLeft c path =
      (adjacentPairs (path.map Prod.fst)).foldl
        (fun acc p => rotateRightEdge acc p.1 p.2) (attachLeft c path):=by
  suffices ∀ (n:ℕ) (c:BinaryTree α) (path:List (α × BinaryTree α)),
      path.length ≤ n → (attachLeft c path).IsBST →
      splayLeft c path =
        (adjacentPairs (path.map Prod.fst)).foldl
          (fun acc p => rotateRightEdge acc p.1 p.2) (attachLeft c path) from
    this path.length c path le_rfl hbst
  intro n
  induction n with
  | zero =>
    intro c path hlen _
    rcases path with _ | _
    · rfl
    · simp at hlen
  | succ n ih =>
    intro c path hlen hbst
    rcases path with _ | ⟨⟨v1,R1⟩,_ | ⟨⟨v2,R2⟩,rest⟩⟩
    · rfl
    · rfl
    · have hrest:rest.length ≤ n:=by simp at hlen; omega
      simp only [splayLeft,List.map_cons,adjacentPairs,List.foldl_cons,attachLeft]
      have hrot_eq :
          rotateRightEdge (attachLeft (.node v2 (.node v1 c R1) R2) rest) v1 v2 =
            attachLeft (.node v1 c (.node v2 R1 R2)) rest:=by
        rw [rotateRightEdge_attachLeft (.node v2 (.node v1 c R1) R2) rest v1 v2 hbst .here]
        simp [rotateRightEdge]
      have hbst':(attachLeft (.node v1 c (.node v2 R1 R2)) rest).IsBST:=by
        rw [← hrot_eq]
        exact rotateRightEdge_isBST hbst v1 v2
      rw [hrot_eq]
      exact ih (.node v1 c (.node v2 R1 R2)) rest hrest hbst'
private lemma descend_go_minKey {α:Type} [LinearOrder α] (t:BinaryTree α) (k:α)
    (acc:List (α × BinaryTree α)) (ht:t.IsBST) (hmin:t.minKey? = some k) :
    descend.go k t (acc.map toFrameL) =
      (.node k .nil (descendLeft t acc).1,(descendLeft t acc).2.map toFrameL):=by
  induction t generalizing acc with
  | nil => simp [minKey?] at hmin
  | node key l r ihl _ =>
    obtain ⟨hlt,_,hl,_⟩:=(isBST_node_iff key l r).mp ht
    rcases l with _ | ⟨lk,ll,lr⟩
    · simp only [minKey?] at hmin
      injection hmin with hEq
      subst hEq
      simp [descend.go,descendLeft]
    · have hl_ne:BinaryTree.node lk ll lr ≠ .nil:=by simp
      cases hlm:(BinaryTree.node lk ll lr).minKey? with
      | none => exact absurd ((minKey?_eq_none_iff _).mp hlm) hl_ne
      | some m =>
        have h1:(BinaryTree.node key (.node lk ll lr) r).minKey? = some m:=by
          change (match (BinaryTree.node lk ll lr).minKey? with
            | none => some key | some m => some m) = some m
          rw [hlm]
        rw [h1] at hmin
        injection hmin with hEq
        subst hEq
        have hm_lt:m < key:=hlt m (mem_of_minKey? hlm)
        have hm_ne:m ≠ key:=ne_of_lt hm_lt
        simp only [descend.go,hm_ne,hm_lt,↓reduceIte,descendLeft]
        exact ihl ((key,r) :: acc) hl hlm
private lemma splayUp_toFrameL {α:Type} (k:α) (c:BinaryTree α)
    (path:List (α × BinaryTree α)) :
    splayUp (.node k .nil c) (path.map toFrameL) = .node k .nil (splayLeft c path):=by
  suffices ∀ (n:ℕ) (c:BinaryTree α) (path:List (α × BinaryTree α)),
      path.length ≤ n →
      splayUp (.node k .nil c) (path.map toFrameL) = .node k .nil (splayLeft c path) from
    this path.length c path le_rfl
  intro n
  induction n with
  | zero =>
    intro c path hlen
    rcases path with _ | _
    · rfl
    · simp at hlen
  | succ n ih =>
    intro c path hlen
    rcases path with _ | ⟨⟨v1,R1⟩,_ | ⟨⟨v2,R2⟩,rest⟩⟩
    · rfl
    · rfl
    · have hrest:rest.length ≤ n:=by simp at hlen; omega
      simpa [splayUp,toFrameL,Frame.attach,Dir.bringUp,rotateRight,splayLeft] using
        ih (.node v1 c (.node v2 R1 R2)) rest hrest
private lemma adjacentPairs_length {α:Type} (xs:List α) :
    (adjacentPairs xs).length = xs.length / 2:=by
  suffices ∀ (n:ℕ) (xs:List α),xs.length ≤ n → (adjacentPairs xs).length = xs.length / 2 from
    this xs.length xs le_rfl
  intro n
  induction n with
  | zero =>
    intro xs hlen
    rcases xs with _ | _
    · simp [adjacentPairs]
    · simp at hlen
  | succ n ih =>
    intro xs hlen
    rcases xs with _ | ⟨a,_ | ⟨b,rest⟩⟩
    · simp [adjacentPairs]
    · simp [adjacentPairs]
    · have hrest:rest.length ≤ n:=by simp at hlen; omega
      simp only [adjacentPairs,List.length_cons]
      rw [ih rest hrest]
      omega
private lemma adjacentPairs_map {α β:Type} (f:α → β) (xs:List α) :
    adjacentPairs (xs.map f) = (adjacentPairs xs).map (Prod.map f f):=by
  suffices ∀ (n:ℕ) (xs:List α),xs.length ≤ n →
      adjacentPairs (xs.map f) = (adjacentPairs xs).map (Prod.map f f) from
    this xs.length xs le_rfl
  intro n
  induction n with
  | zero =>
    intro xs hlen
    rcases xs with _ | _
    · rfl
    · simp at hlen
  | succ n ih =>
    intro xs hlen
    rcases xs with _ | ⟨a,_ | ⟨b,rest⟩⟩
    · rfl
    · rfl
    · have hrest:rest.length ≤ n:=by simp at hlen; omega
      simp [adjacentPairs,ih rest hrest]
private lemma leftSpine_dualTree {α:Type} (t:BinaryTree α) :
    leftSpine (dualTree t) = (rightSpineBottomUp t).map OrderDual.toDual:=by
  induction t with
  | nil => rfl
  | node k l r _ ihr =>
    simp [leftSpine,rightSpineBottomUp,rightSpine,ihr]
private lemma popCascadePairs_dualTree {α:Type} (t:BinaryTree α) :
    popCascadePairs (dualTree t) =
      (ejectCascadePairs t).map (Prod.map OrderDual.toDual OrderDual.toDual):=by
  simp [popCascadePairs,ejectCascadePairs,leftSpine_dualTree,← List.map_tail,adjacentPairs_map]
private lemma dualTree_ejectCascade {α:Type} [LinearOrder α] (t:BinaryTree α) :
    dualTree (ejectCascade t) = popCascade (dualTree t):=by
  unfold ejectCascade popCascade
  rw [popCascadePairs_dualTree,← dualTree_spliceMax]
  generalize spliceMax t = init
  generalize ejectCascadePairs t = ps
  induction ps generalizing init with
  | nil => rfl
  | cons p rest ih =>
    simp [List.foldl_cons,ih,dualTree_rotateLeftEdge]
private def dualFrame {α:Type} (f:Frame α):Frame αᵒᵈ:=
  { dir:=f.dir.flip,key:=OrderDual.toDual f.key,sibling:=dualTree f.sibling }
private lemma descend_go_dualTree {α:Type} [LinearOrder α] (u:BinaryTree α) (q:α)
    (acc:List (Frame α)) :
    descend.go (OrderDual.toDual q) (dualTree u) (acc.map dualFrame) =
      (dualTree (descend.go q u acc).1,(descend.go q u acc).2.map dualFrame):=by
  induction u generalizing acc with
  | nil => rfl
  | node key l r ihl ihr =>
    simp only [dualTree_node,descend.go,OrderDual.toDual.injective.eq_iff,
      OrderDual.toDual_lt_toDual]
    by_cases hqk:q = key
    · subst hqk; simp
    · by_cases hqlt:q < key
      · have hnot:¬(key < q):=lt_asymm hqlt
        simp only [hqk,hqlt,hnot,↓reduceIte]
        exact ihl ({ dir:=.L,key:=key,sibling:=r } :: acc)
      · have hklt:key < q:=lt_of_le_of_ne (not_lt.mp hqlt) (Ne.symm hqk)
        simp only [hqk,hqlt,hklt,↓reduceIte]
        exact ihr ({ dir:=.R,key:=key,sibling:=l } :: acc)
private lemma dualTree_bringUp {α:Type} (d:Dir) (u:BinaryTree α) :
    dualTree (d.bringUp u) = d.flip.bringUp (dualTree u):=by
  rcases d with _ | _
  · rcases u with _ | ⟨y,_ | ⟨x,a,b⟩,c⟩ <;> rfl
  · rcases u with _ | ⟨x,a,_ | ⟨y,b,c⟩⟩ <;> rfl
private lemma dualTree_attach {α:Type} (c:BinaryTree α) (f:Frame α) :
    dualTree (f.attach c) = (dualFrame f).attach (dualTree c):=by
  rcases f with ⟨_ | _,k,sib⟩ <;> rfl
private lemma dualTree_applyChild_bringUp {α:Type} (d1 d2:Dir) (u:BinaryTree α) :
    dualTree (applyChild d2 d1.bringUp u) =
      applyChild d2.flip d1.flip.bringUp (dualTree u):=by
  rcases d2 with _ | _ <;> rcases u with _ | ⟨k,l,r⟩ <;>
    simp [applyChild,dualTree_bringUp,Dir.flip]
private lemma dualTree_splayUp {α:Type} (c:BinaryTree α) (path:List (Frame α)) :
    dualTree (splayUp c path) = splayUp (dualTree c) (path.map dualFrame):=by
  suffices ∀ (n:ℕ) (c:BinaryTree α) (path:List (Frame α)),
      path.length ≤ n →
      dualTree (splayUp c path) = splayUp (dualTree c) (path.map dualFrame) from
    this path.length c path le_rfl
  intro n
  induction n with
  | zero =>
    intro c path hlen
    rcases path with _ | _
    · rfl
    · simp at hlen
  | succ n ih =>
    intro c path hlen
    rcases path with _ | ⟨f1,_ | ⟨f2,rest⟩⟩
    · rfl
    · simp [splayUp,dualTree_bringUp,dualTree_attach,dualFrame]
    · have hrest:rest.length ≤ n:=by simp at hlen; omega
      have hdir_eq:(dualFrame f1).dir = f1.dir.flip:=rfl
      have hdir2_eq:(dualFrame f2).dir = f2.dir.flip:=rfl
      have hdir_iff:f1.dir.flip = f2.dir.flip ↔ f1.dir = f2.dir:=by
        cases f1.dir <;> cases f2.dir <;> decide
      simp only [List.map_cons,splayUp,hdir_eq,hdir2_eq]
      by_cases hd:f1.dir = f2.dir
      · simp only [hd,↓reduceIte]
        rw [ih _ rest hrest,dualTree_bringUp,dualTree_bringUp,dualTree_attach,dualTree_attach]
      · have hd':¬(f1.dir.flip = f2.dir.flip):=mt hdir_iff.mp hd
        simp only [hd,hd',↓reduceIte]
        rw [ih _ rest hrest,dualTree_bringUp,dualTree_applyChild_bringUp,
          dualTree_attach,dualTree_attach]
private lemma dualTree_splay {α:Type} [LinearOrder α] (t:BinaryTree α) (k:α) :
    dualTree (splay t k) = splay (dualTree t) (OrderDual.toDual k):=by
  unfold splay descend
  have hd:=descend_go_dualTree t k []
  simp only [List.map_nil] at hd
  rw [hd]
  rcases descend.go k t [] with ⟨_ | ⟨ck,cl,cr⟩,_ | ⟨f,rest⟩⟩
  · rfl
  · simp only [dualTree_nil,List.map_cons]
    rw [dualTree_splayUp,dualTree_attach,dualTree_nil]
  · rfl
  · simp only [List.map_cons]
    exact dualTree_splayUp (.node ck cl cr) (f :: rest)
private lemma splay_cost_dualTree {α:Type} [LinearOrder α] (t:BinaryTree α) (k:α) :
    splay.cost (dualTree t) (OrderDual.toDual k) = splay.cost t k:=by
  unfold splay.cost descend
  have hd:=descend_go_dualTree t k []
  simp only [List.map_nil] at hd
  rw [hd]
  rcases descend.go k t [] with ⟨_ | _,_ | _⟩ <;> simp
private lemma dualTree_eject {α:Type} [LinearOrder α] (t:BinaryTree α) :
    dualTree (SplayTree.eject t) = SplayTree.pop (dualTree t):=by
  unfold SplayTree.eject SplayTree.pop
  rw [minKey?_dualTree]
  cases t.maxKey? with
  | none => rfl
  | some k =>
    simp only [Option.map_some]
    rw [← dualTree_splay]
    rcases splay t k with _ | ⟨sk,sl,sr⟩ <;> rfl
private lemma ejectCost_eq_popCost_dualTree {α:Type} [LinearOrder α] (t:BinaryTree α) :
    ejectCost t = popCost (dualTree t):=by
  unfold ejectCost popCost
  rw [minKey?_dualTree]
  cases t.maxKey? with
  | none => rfl
  | some k =>
    simp only [Option.map_some]
    exact (splay_cost_dualTree t k).symm
private lemma lem_3_2_pop {α:Type} [LinearOrder α]
    (t:BinaryTree α) (ht:t.IsBST) (hne:t ≠ .nil) :
    let k:=(leftSpine t).length - 1
    let r:=k / 2
    (leftSpine t).length = k + 1 ∧
      (k = 2 * r ∨ k = 2 * r + 1) ∧
      (popCascadePairs t).length = r ∧
      popCost t = (k:ℝ) ∧
      SplayTree.pop t = popCascade t:=by
  intro k r
  cases hmin:t.minKey? with
  | none => exact absurd ((minKey?_eq_none_iff t).mp hmin) hne
  | some v0 =>
    have hd:=descend_go_minKey t v0 [] ht hmin
    simp only [List.map_nil] at hd
    set R0:=(descendLeft t []).1
    set path:=(descendLeft t []).2
    have hatt:attachLeft (.node v0 .nil R0) path = t:=by
      simpa [attachLeft] using descendLeft_attach t v0 [] hmin
    have hls:leftSpine t = v0 :: path.map Prod.fst:=by
      rw [← hatt,leftSpine_attachLeft]
      simp [leftSpine]
    have hlen:(leftSpine t).length = path.length + 1:=by
      simp [hls]
    have hk_eq:k = path.length:=by
      dsimp [k]; omega
    refine ⟨by omega,by dsimp [r]; omega,?_,?_,?_⟩
    · simp [popCascadePairs,hls,adjacentPairs_length,r,hk_eq]
    · unfold popCost splay.cost descend
      rw [hmin]
      dsimp only
      rw [hd]
      simp [hk_eq]
    · have hpop:SplayTree.pop t = splayLeft R0 path:=by
        unfold SplayTree.pop splay descend
        rw [hmin]
        dsimp only
        rw [hd]
        change (splayUp (.node v0 .nil R0) (path.map toFrameL)).right = splayLeft R0 path
        rw [splayUp_toFrameL]
        rfl
      have hsplice:spliceMin t = attachLeft R0 path:=by
        rw [← hatt,spliceMin_attachLeft (.node v0 .nil R0) path (by simp)]
        rfl
      have hbst_R0:(attachLeft R0 path).IsBST:=by
        rw [← hsplice]
        exact spliceMin_isBST ht
      rw [hpop,splayLeft_eq_foldl_cascade R0 path hbst_R0]
      unfold popCascade popCascadePairs
      rw [hls,hsplice]
      rfl
end Helpers
theorem lem_3_1_bst_projection {α:Type} [LinearOrder α]
    (t:BinaryTree α) (S:Set α) (ht:t.IsBST) (hLCA:IsLCAClosed t S) :
    ((restrictTree t S).IsBST ∧ ∀ v:α,v ∈ restrictTree t S ↔ v ∈ t ∧ v ∈ S) ∧
    (∀ x y:α,IsSingleRotEdge t x y →
      let t':=rotateEdge t x y
      IsLCAClosed t' S →
        (x ∈ S ∧ y ∈ S →
          IsSingleRotEdge (restrictTree t S) x y ∧
            restrictTree t' S = rotateEdge (restrictTree t S) x y) ∧
        (¬ (x ∈ S ∧ y ∈ S) → restrictTree t' S = restrictTree t S)) ∧
    (t ≠ .nil →
      (let tMin:=spliceMin t
       IsLCAClosed tMin S ∧
         ∀ xMin:α,t.minKey? = some xMin →
           (xMin ∈ S →
             (restrictTree t S).minKey? = some xMin ∧
               restrictTree tMin S = spliceMin (restrictTree t S)) ∧
           (xMin ∉ S → restrictTree tMin S = restrictTree t S)) ∧
      (let tMax:=spliceMax t
       IsLCAClosed tMax S ∧
         ∀ xMax:α,t.maxKey? = some xMax →
           (xMax ∈ S →
             (restrictTree t S).maxKey? = some xMax ∧
               restrictTree tMax S = spliceMax (restrictTree t S)) ∧
           (xMax ∉ S → restrictTree tMax S = restrictTree t S))):=by
  refine ⟨⟨restrictTree_isBST t S ht hLCA,mem_restrictTree_iff t S ht hLCA⟩,?_,?_⟩
  · intro x y hEdge t' hLCA'
    rcases hEdge with ⟨hxy,hRight⟩ | ⟨hyx,hLeft⟩
    · have ht'_eq:t' = rotateRightEdge t x y:=by simp [t',rotateEdge,hxy]
      rw [ht'_eq] at hLCA' ⊢
      obtain ⟨h1,h2⟩:=lem_3_1_right t S ht hLCA x y hRight hLCA'
      refine ⟨fun hS => ?_,h2⟩
      obtain ⟨hEdgeS,hEqS⟩:=h1 hS
      exact ⟨Or.inl ⟨hxy,hEdgeS⟩,by simpa [rotateEdge,hxy] using hEqS⟩
    · have hnot_xy:¬(x < y):=lt_asymm hyx
      have ht'_eq:t' = rotateLeftEdge t x y:=by simp [t',rotateEdge,hnot_xy,hyx]
      rw [ht'_eq] at hLCA' ⊢
      let Sod:Set αᵒᵈ:=OrderDual.ofDual ⁻¹' S
      have htd_bst:(dualTree t).IsBST:=dualTree_isBST ht
      have htd_LCA:IsLCAClosed (dualTree t) Sod:=(isLCAClosed_dualTree_iff t S).mpr hLCA
      have hRight_d:IsRightRotEdge (dualTree t) (OrderDual.toDual x) (OrderDual.toDual y):=
        (isLeftRotEdge_iff_dual t x y).mp hLeft
      have htd'_LCA :
          IsLCAClosed (rotateRightEdge (dualTree t) (OrderDual.toDual x) (OrderDual.toDual y)) Sod:=by
        rw [← dualTree_rotateLeftEdge]
        exact (isLCAClosed_dualTree_iff _ S).mpr hLCA'
      obtain ⟨h1,h2⟩:=lem_3_1_right (dualTree t) Sod htd_bst htd_LCA
        (OrderDual.toDual x) (OrderDual.toDual y) hRight_d htd'_LCA
      have ht'_bst:(rotateLeftEdge t x y).IsBST:=rotateLeftEdge_isBST ht x y
      constructor
      · intro hS
        obtain ⟨hEdge_dS,hEq_dS⟩:=h1 hS
        rw [dualTree_restrictTree t S ht hLCA] at hEdge_dS hEq_dS
        rw [← dualTree_rotateLeftEdge,
          dualTree_restrictTree (rotateLeftEdge t x y) S ht'_bst hLCA',
          ← dualTree_rotateLeftEdge] at hEq_dS
        have hLeft_S:IsLeftRotEdge (restrictTree t S) x y:=
          (isLeftRotEdge_iff_dual (restrictTree t S) x y).mpr hEdge_dS
        have hEq_S:restrictTree (rotateLeftEdge t x y) S = rotateLeftEdge (restrictTree t S) x y:=by
          have h:=congrArg undualTree hEq_dS
          simpa using h
        exact ⟨Or.inr ⟨hyx,hLeft_S⟩,by simpa [rotateEdge,hnot_xy,hyx] using hEq_S⟩
      · intro hnotS
        have hEq_dS:=h2 hnotS
        rw [dualTree_restrictTree t S ht hLCA,
          ← dualTree_rotateLeftEdge,
          dualTree_restrictTree (rotateLeftEdge t x y) S ht'_bst hLCA'] at hEq_dS
        have h:=congrArg undualTree hEq_dS
        simpa using h
  · intro hne
    constructor
    · refine ⟨isLCAClosed_spliceMin S ht hLCA,?_⟩
      intro xMin hMin
      exact lem_3_1_spliceMin_aux t S ht hLCA xMin hMin
    · let Sod:Set αᵒᵈ:=OrderDual.ofDual ⁻¹' S
      have htd_bst:(dualTree t).IsBST:=dualTree_isBST ht
      have htd_LCA:IsLCAClosed (dualTree t) Sod:=(isLCAClosed_dualTree_iff t S).mpr hLCA
      have hLCA_max:IsLCAClosed (spliceMax t) S:=by
        rw [← isLCAClosed_dualTree_iff,dualTree_spliceMax]
        exact isLCAClosed_spliceMin Sod htd_bst htd_LCA
      have htMax_bst:(spliceMax t).IsBST:=spliceMax_isBST ht
      refine ⟨hLCA_max,?_⟩
      intro xMax hMax
      have hMin_d:(dualTree t).minKey? = some (OrderDual.toDual xMax):=by
        rw [minKey?_dualTree,hMax]; rfl
      obtain ⟨h1,h2⟩:=
        lem_3_1_spliceMin_aux (dualTree t) Sod htd_bst htd_LCA (OrderDual.toDual xMax) hMin_d
      constructor
      · intro hxS
        obtain ⟨hmin_dS,hEq_dS⟩:=h1 hxS
        rw [dualTree_restrictTree t S ht hLCA,minKey?_dualTree] at hmin_dS
        have hmax_S:(restrictTree t S).maxKey? = some xMax:=by
          cases hm:(restrictTree t S).maxKey? with
          | none => simp [hm] at hmin_dS
          | some w =>
            simp only [hm,Option.map_some,Option.some.injEq,
              OrderDual.toDual.injective.eq_iff] at hmin_dS
            exact congrArg some hmin_dS
        rw [dualTree_restrictTree t S ht hLCA,
          ← dualTree_spliceMax,
          ← dualTree_spliceMax,
          dualTree_restrictTree (spliceMax t) S htMax_bst hLCA_max] at hEq_dS
        have hEq_S:=congrArg undualTree hEq_dS
        simp only [undualTree_dualTree] at hEq_S
        exact ⟨hmax_S,hEq_S⟩
      · intro hxS
        have hEq_dS:=h2 hxS
        rw [dualTree_restrictTree t S ht hLCA,
          ← dualTree_spliceMax,
          dualTree_restrictTree (spliceMax t) S htMax_bst hLCA_max] at hEq_dS
        have hEq_S:=congrArg undualTree hEq_dS
        simpa using hEq_S
theorem lem_3_2_cascade_equiv {α:Type} [LinearOrder α]
    (t:BinaryTree α) (ht:t.IsBST) (hne:t ≠ .nil) :
    (let k:=(leftSpine t).length - 1
     let r:=k / 2
     (leftSpine t).length = k + 1 ∧
       (k = 2 * r ∨ k = 2 * r + 1) ∧
       (popCascadePairs t).length = r ∧
       popCost t = (k:ℝ) ∧
       SplayTree.pop t = popCascade t) ∧
    (let k':=(rightSpineBottomUp t).length - 1
     let r':=k' / 2
     (rightSpineBottomUp t).length = k' + 1 ∧
       (k' = 2 * r' ∨ k' = 2 * r' + 1) ∧
       (ejectCascadePairs t).length = r' ∧
       ejectCost t = (k':ℝ) ∧
       SplayTree.eject t = ejectCascade t):=by
  refine ⟨lem_3_2_pop t ht hne,?_⟩
  have htd_bst:(dualTree t).IsBST:=dualTree_isBST ht
  have htd_ne:dualTree t ≠ .nil:=mt (dualTree_eq_nil_iff t).mp hne
  obtain ⟨h1,h2,h3,h4,h5⟩:=lem_3_2_pop (dualTree t) htd_bst htd_ne
  have hls_len:(leftSpine (dualTree t)).length = (rightSpineBottomUp t).length:=by
    simp [leftSpine_dualTree]
  have hpairs_len:(popCascadePairs (dualTree t)).length = (ejectCascadePairs t).length:=by
    simp [popCascadePairs_dualTree]
  rw [hls_len] at h1 h2 h3 h4
  rw [hpairs_len] at h3
  rw [← ejectCost_eq_popCost_dualTree] at h4
  rw [← dualTree_eject,← dualTree_ejectCascade] at h5
  have h5':SplayTree.eject t = ejectCascade t:=by
    have h:=congrArg undualTree h5
    simpa using h
  exact ⟨h1,h2,h3,h4,h5'⟩
end Solution.BSTProjections
end
/- BEGIN source module Splay.CompilerPinnedPopAux -/
section
variable {α β γ:Type _}
namespace DequeSplay.PinnedSpine
open BinaryTree SplayTree Solution.BSTProjections
def descend:BinaryTree Nat → List (Nat×BinaryTree Nat) →
    BinaryTree Nat × List (Nat×BinaryTree Nat)
  | .nil,acc => (.nil,acc)
  | .node _ .nil r,acc => (r,acc)
  | .node x l@(.node ..) r,acc => descend l ((x,r)::acc)
def reassemble:BinaryTree Nat → List (Nat×BinaryTree Nat) → BinaryTree Nat
  | c,[] => c
  | c,[(x,X)] => .node x c X
  | c,(x,X)::(y,Y)::rest => reassemble (.node x c (.node y X Y)) rest
theorem min_nil (t:BinaryTree Nat):t.minKey?=none ↔ t=.nil:=
  minKey?_eq_none_iff t
private theorem desc (t:BinaryTree Nat) (l:List (Nat×BinaryTree Nat)) :
    descend t l=descendLeft t l:=by
  induction t generalizing l with
  | nil => simp [descend,descendLeft]
  | node x a b ih _ =>
    cases a with
    | nil => simp [descend,descendLeft]
    | node y L R => simpa [descend,descendLeft] using ih ((x,b)::l)
private theorem reasm (t:BinaryTree Nat) (l:List (Nat×BinaryTree Nat)) :
    reassemble t l = splayLeft t l:=by
  match l with
  | [] => rfl
  | [(x,X)] => rfl
  | (x,X)::(y,Y)::rest => exact reasm (.node x t (.node y X Y)) rest
theorem pop (t:BinaryTree Nat) (valid:t.IsBST) :
    popCascade t=reassemble (descend t []).1 (descend t []).2:=by
  rw [desc,reasm]
  cases hm:t.minKey? with
  | none =>
    have eq:=(min_nil _).mp hm
    subst t
    simp [descendLeft,splayLeft,popCascade,popCascadePairs,adjacentPairs,leftSpine,spliceMin]
  | some k =>
    let core:=(descendLeft t []).1
    let path:=(descendLeft t []).2
    have attach:attachLeft (.node k .nil core) path=t:=by
      simpa [attachLeft,core,path] using descendLeft_attach t k [] hm
    have spine:leftSpine t=k::path.map Prod.fst:=by
      rw [←attach,leftSpine_attachLeft]
      simp [leftSpine]
    have splice:spliceMin t=attachLeft core path:=by
      rw [←attach,spliceMin_attachLeft (.node k .nil core) path (by simp)]
      rfl
    have bst:(attachLeft core path).IsBST:=splice ▸ spliceMin_isBST valid
    change popCascade t=splayLeft core path
    rw [splayLeft_eq_foldl_cascade core path bst,popCascade,popCascadePairs,spine,splice]
    rfl
end DequeSplay.PinnedSpine
end
/- BEGIN source module Splay.CompilerPinnedTree -/
section
variable {α β γ:Type _}
namespace DequeSplay.RightCompiler.Pinned
open SplayTree BinaryTree
open DequeSplay
theorem tree_inorder (t:BinaryTree Nat):(tree t).inorder=t.toKeyList:=by
  induction t <;> simp_all [tree,Tree.inorder,BinaryTree.toKeyList,List.append_assoc]
theorem tree_min (t:BinaryTree Nat):(tree t).minKey=t.minKey?:=by
  induction t with
  | nil => simp [tree,Tree.minKey,BinaryTree.minKey?]
  | node x l r ih _ =>
    cases l with
    | nil => simp [tree,Tree.minKey,BinaryTree.minKey?]
    | node y a b =>
      simp only [tree,Tree.minKey] at ih ⊢
      rw [ih]
      cases h:(BinaryTree.node y a b).minKey? with
      | none => exact False.elim (by simpa using (PinnedSpine.min_nil _).mp h)
      | some m => rw [BinaryTree.minKey?,h]
private theorem tree_roots (t:BinaryTree Nat):(Forest.encode (tree t)).roots=leftSpine t:=by
  induction t <;> simp_all [tree,Forest.encode,Forest.one,Forest.roots,leftSpine]
private theorem links (s:Forest):s.links=adjacentPairs s.roots:=by
  induction s using Forest.pairOff.induct <;> simp_all [Forest.links,Forest.roots,adjacentPairs]
theorem pairs (t:BinaryTree Nat) (x:Nat) :
    (popCascadePairs t).length=Op.nativePairs (tree t) (.pop x):=by
  rw [popCascadePairs,←tree_roots]
  unfold Op.nativePairs
  cases Forest.encode (tree t) with
  | nil => rfl
  | cons z kids rest => simp [Forest.roots,links]
private def frame (p:Nat × BinaryTree Nat):Nat × DequeSplay.Tree:=(p.1,tree p.2)
private theorem tree_descend (t:BinaryTree Nat) (l:List (Nat×BinaryTree Nat)) :
    (tree t).descend (l.map frame) =
    (tree (PinnedSpine.descend t l).1,(PinnedSpine.descend t l).2.map frame):=by
  induction t generalizing l with
  | nil => simp [tree,Tree.descend,PinnedSpine.descend]
  | node x a b ih _ =>
    cases a with
    | nil => simp [tree,Tree.descend,PinnedSpine.descend]
    | node y L R => simpa [tree,Tree.descend,PinnedSpine.descend,frame] using ih ((x,b)::l)
private theorem tree_reassemble (t:BinaryTree Nat) (l:List (Nat×BinaryTree Nat)) :
    tree (PinnedSpine.reassemble t l)=(tree t).reassemble (l.map frame):=by
  match l with
  | [] => rfl
  | [(x,X)] => rfl
  | (x,X)::(y,Y)::rest => exact tree_reassemble (.node x t (.node y X Y)) rest
theorem tree_pop (t:BinaryTree Nat) (valid:t.IsBST) :
    tree (popCascade t)=(tree t).pop:=by
  rw [PinnedSpine.pop t valid,tree_reassemble]
  unfold Tree.pop
  simpa using congrArg (fun a:DequeSplay.Tree×List (Nat×DequeSplay.Tree) =>
    a.1.reassemble a.2) (tree_descend t []).symm
end DequeSplay.RightCompiler.Pinned
end
/- BEGIN source module Splay.CompilerPinnedRows -/
section
variable {α β γ:Type _}
/- This module strengthens the per-row statement of `sim_single_step` in
Google/MWYZ's Solution/EmptyingMod1.lean (Apache-2.0, pinned Dec 5 2026).
The PUSH and POP projection calculations below adapt that source proof.
The opposite-end cases return concrete native matchings and sheltered
promotions, which our finite root-only compiler handles. -/
namespace DequeSplay.RightCompiler.Pinned
open SplayTree Solution.EmptyingMod1.EmptyingSimInternal
private theorem exact_pop {a b:BinaryTree Nat} {P x fee:Nat} (bst:a.IsBST)
    (valid:ValidOneSidedOps P a [.pop x]) (next:[OneSidedOp.pop x].foldl OneSidedOp.step a=b)
    (quantity:oneSidedCascadeCost a [.pop x]=fee) :
    ∃i k,Row (tree a) (tree b) i 1 k fee:=by
  have min:a.minKey?=some x:=valid.1.2
  have e:tree b=(tree a).pop:=next ▸ (tree_pop a bst)
  have cost:fee=Op.nativePairs (tree a) (.pop x):=
    (by simpa [oneSidedCascadeCost,OneSidedOp.cascadeRots] using quantity.symm:fee=(popCascadePairs a).length) |>.trans (pairs a x)
  rw [e,cost]
  exact ⟨0,0,.pop ((tree_min a).trans min)⟩
private theorem exact_push {a b:BinaryTree Nat} {P x fee:Nat}
    (valid:ValidOneSidedOps P a [.push x]) (next:[OneSidedOp.push x].foldl OneSidedOp.step a=b)
    (quantity:oneSidedCascadeCost a [.push x]=fee) :
    ∃i k,Row (tree a) (tree b) i 0 k fee:=by
  have e:tree b=.node x .nil (tree a):=by rw [←next];rfl
  have z:0=fee:=quantity
  rw [e,←z]
  refine ⟨1,0,.push ?_⟩
  intro v mem
  rw [tree_inorder] at mem
  exact valid.1.2.2 v (BinaryTree.mem_iff_mem_toKeyList.mpr mem)
private theorem exact_quiet {a b:BinaryTree Nat} {fee:Nat}
    (next:([]:List OneSidedOp).foldl OneSidedOp.step a=b) (quantity:oneSidedCascadeCost a []=fee) :
    ∃i k,Row (tree a) (tree b) i 0 k fee:=by
  change a=b at next
  change 0=fee at quantity
  rw [←next,←quantity];exact ⟨0,0,.quiet _⟩
theorem source_row (h_3_2:Ty_lem_3_2)
    {α:Type} [LinearOrder α] {m:Nat} {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (i:Fin m) :
    ∃j k,Row (tree (simTreeAt asn i.castSucc)) (tree (simTreeAt asn i.succ)) j
      (if (asn.opsR i).isPop then 1 else 0) k
      (open Classical in if (asn.opsR i).isPop then
        ((popCascadePairs (asn.treeAt i.castSucc)).filter (fun p => p.1∈asn.VL ∧ p.2∈asn.VL)).length else 0):=by
  have htree_step:asn.treeAt i.succ = (asn.opsR i).step (asn.treeAt i.castSucc):=
    dequeSeq_succ asn.T0 asn.opsR i
  have hT_bst:(asn.treeAt i.castSucc).IsBST:=asn.hBST i.castSucc
  have hT'_bst:(asn.treeAt i.succ).IsBST:=asn.hBST i.succ
  have hvalR:(asn.opsR i).Valid (asn.treeAt i.castSucc):=asn.hValidR i
  have htail_step :
      tailInjectKeysR asn i.val =
        match injectVLKey? asn i with
        | some z => z :: tailInjectKeysR asn (i.val + 1)
        | none => tailInjectKeysR asn (i.val + 1):=by
    unfold tailInjectKeysR
    rw [drop_finRange_cons i.isLt,List.filterMap_cons]
    simp only [Fin.eta]
    cases injectVLKey? asn i <;> rfl
  rcases hop:asn.opsR i with _ | y | _ | z
  ·
    rw [hop] at hvalR htree_step
    have hinj_none:injectVLKey? asn i = none:=by simp [injectVLKey?,hop]
    have htail_eq:tailRanks asn i.val = tailRanks asn i.succ.val:=by
      unfold tailRanks
      rw [htail_step,hinj_none]
      rfl
    let C:=rightChain (tailRanks asn i.val)
    obtain ⟨q,hmin⟩:=exists_minKey_of_ne_nil hvalR
    have hmin':(dequeSeq asn.T0 asn.opsR i.castSucc).minKey? = some q:=hmin
    have hq_pKeys:q ∈ popDeletedKeys asn.T0 asn.opsR:=by
      simp only [popDeletedKeys,List.mem_filterMap,List.mem_finRange,true_and]
      exact ⟨i,by simp [hop,DequeOp.isPop,hmin']⟩
    have hq_VL:q ∈ asn.VL:=(mem_VL_iff_mem_pKeys asn q).mpr hq_pKeys
    have hqL:q ≤ asn.Lm:=by
      unfold ThreeWayKeyAssignment.VL at hq_VL
      exact (Finset.mem_filter.mp hq_VL).2
    have hq_memU:q ∈ asn.U i.castSucc:=
      (mem_projL_iff asn.Lm hT_bst q).mpr ⟨mem_of_minKey hmin,hqL⟩
    have hU_ne:asn.U i.castSucc ≠ .nil:=BinaryTree.ne_nil_of_mem q hq_memU
    have hsimU_ne:simU asn i.castSucc ≠ .nil:=mt (map_eq_nil_iff _ _).mp hU_ne
    have hU_min:(asn.U i.castSucc).minKey? = some q:=by
      obtain ⟨mU,hmU⟩:=exists_minKey_of_ne_nil hU_ne
      have hmU_mem:mU ∈ asn.U i.castSucc:=mem_of_minKey hmU
      have hmU_T:mU ∈ asn.treeAt i.castSucc:=(mem_projL_iff asn.Lm hT_bst mU).mp hmU_mem |>.1
      have hq_le_mU:q ≤ mU:=minKey_le_of_mem hT_bst hmin hmU_T
      have hmU_le_q:mU ≤ q:=minKey_le_of_mem (isBST_projL asn.Lm hT_bst) hmU hq_memU
      rw [le_antisymm hmU_le_q hq_le_mU] at hmU
      exact hmU
    have hsim_min:(simTreeAt asn i.castSucc).minKey? = some (rankVL asn q):=by
      unfold simTreeAt
      simp only [Fin.val_castSucc]
      rw [minKey_rightSpineConcat_of_ne_nil C hsimU_ne,simU,minKey_map,hU_min]
      rfl
    have hsim_ne:simTreeAt asn i.castSucc ≠ .nil:=by
      intro hnil
      rw [hnil] at hsim_min
      simp [BinaryTree.minKey?] at hsim_min
    have hpop_eq:SplayTree.pop (asn.treeAt i.castSucc) = popCascade (asn.treeAt i.castSucc):=
      (h_3_2 (asn.treeAt i.castSucc) hT_bst hvalR).1.2.2.2.2
    have hls_T_sort:((leftSpine (asn.treeAt i.castSucc)).tail).Pairwise (· < ·):=
      (pairwise_leftSpine hT_bst).tail
    have hls_U_tail :
        (open Classical in
          ((leftSpine (asn.treeAt i.castSucc)).tail).filter (fun x => decide (x ≤ asn.Lm))) =
        (leftSpine (asn.U i.castSucc)).tail:=by
      open Classical in
      unfold ThreeWayKeyAssignment.U
      rw [leftSpine_projL asn.Lm hT_bst]
      cases hlsT:leftSpine (asn.treeAt i.castSucc) with
      | nil => simp
      | cons v0 rest =>
        have hv0_mem:v0 ∈ asn.treeAt i.castSucc:=
          mem_leftSpine (by rw [hlsT]; exact List.mem_cons_self)
        have hls_sort_full:=pairwise_leftSpine hT_bst
        rw [hlsT] at hls_sort_full
        have hv0_le_q:v0 ≤ q:=by
          have hhead_ls:∀ t:BinaryTree ℝ,(leftSpine t).head? = t.minKey?:=by
            intro t
            induction t with
            | nil => rfl
            | node k l r ihl _ =>
              simp only [leftSpine,BinaryTree.minKey?]
              cases hll:leftSpine l with
              | nil =>
                rw [hll] at ihl
                simp only [List.head?_nil] at ihl
                rw [← ihl]; rfl
              | cons a as =>
                rw [hll] at ihl
                simp only [List.head?_cons] at ihl
                rw [← ihl]; rfl
          have hv0_eq:=hhead_ls (asn.treeAt i.castSucc)
          rw [hlsT,hmin] at hv0_eq
          simp only [List.head?_cons,Option.some.injEq] at hv0_eq
          exact le_of_eq hv0_eq
        have hv0L:v0 ≤ asn.Lm:=le_trans hv0_le_q hqL
        simp [hv0L]
    obtain ⟨hadj_eq,hproj_fold⟩:=
      adjacentPairs_filter_le_and_projL asn.Lm ((leftSpine (asn.treeAt i.castSucc)).tail)
        hls_T_sort (spliceMin (asn.treeAt i.castSucc)) (isBST_spliceMin hT_bst)
    have hU_succ:asn.U i.succ = popCascade (asn.U i.castSucc):=by
      unfold ThreeWayKeyAssignment.U
      rw [htree_step,DequeOp.step,hpop_eq]
      unfold popCascade popCascadePairs
      change projL asn.Lm _ = _
      rw [hproj_fold,hls_U_tail,projL_spliceMin asn.Lm hT_bst hmin hqL]
      rfl
    have hmono:∀ a ∈ (asn.VL:Set ℝ),∀ b ∈ (asn.VL:Set ℝ),a < b → rankVL asn a < rankVL asn b:=
      fun a ha b hb hab => rankVL_lt_of_lt asn ha hb hab
    have hU_S:∀ u ∈ asn.U i.castSucc,u ∈ (asn.VL:Set ℝ):=
      fun u hu => mem_VL_of_mem_U asn i.castSucc hu
    have hsimU_bst:=(simTreeAt_props asn i.castSucc).1
    apply exact_pop (P:=popCount ops) (x:=rankVL asn q) (simTreeAt_props asn i.castSucc).2.1
    · exact ⟨⟨hsim_ne,hsim_min⟩,trivial⟩
    · simp only [List.foldl_cons,List.foldl_nil,OneSidedOp.step]
      unfold simTreeAt
      simp only [Fin.val_castSucc]
      rw [popCascade_rightSpineConcat_of_ne_nil C hsimU_bst hsimU_ne]
      unfold simU
      dsimp only [C]
      rw [popCascade_map_of_strictMonoOn hmono hU_S,← hU_succ,htail_eq]
    · simp only [oneSidedCascadeCost,OneSidedOp.cascadeRots,Nat.add_zero,DequeOp.isPop,↓reduceIte]
      have hcp_concat:popCascadePairs (simTreeAt asn i.castSucc) = popCascadePairs (simU asn i.castSucc):=by
        unfold simTreeAt popCascadePairs
        simp only [Fin.val_castSucc]
        rw [leftSpine_rightSpineConcat_of_ne_nil C hsimU_ne]
      rw [hcp_concat,simU,popCascadePairs_map,List.length_map]
      open Classical in
      have hcp_U:popCascadePairs (asn.U i.castSucc) =
          (popCascadePairs (asn.treeAt i.castSucc)).filter (fun p => decide (p.1 ≤ asn.Lm ∧ p.2 ≤ asn.Lm)):=by
        unfold popCascadePairs
        rw [← hls_U_tail]
        exact hadj_eq
      rw [hcp_U]
      congr 1
      apply List.filter_congr
      intro p hp
      obtain ⟨hp1,hp2⟩:=mem_of_mem_adjacentPairs hp
      have hp1_ever:p.1 ∈ asn.everPresentKeys:=
        asn.hActiveSub i.castSucc ((mem_keyFinset_iff _ p.1).mpr (mem_leftSpine (List.mem_of_mem_tail hp1)))
      have hp2_ever:p.2 ∈ asn.everPresentKeys:=
        asn.hActiveSub i.castSucc ((mem_keyFinset_iff _ p.2).mpr (mem_leftSpine (List.mem_of_mem_tail hp2)))
      simp [ThreeWayKeyAssignment.VL,Finset.mem_filter,hp1_ever,hp2_ever]
  ·
    rw [hop] at hvalR htree_step
    have hinj_none:injectVLKey? asn i = none:=by simp [injectVLKey?,hop]
    have htail_eq:tailRanks asn i.val = tailRanks asn i.succ.val:=by
      unfold tailRanks
      rw [htail_step,hinj_none]
      rfl
    by_cases hyL:y ≤ asn.Lm
    · have hy_succ:y ∈ asn.treeAt i.succ:=by
        rw [htree_step]; exact .here
      have hy_VL:y ∈ asn.VL:=by
        open Classical in
        exact Finset.mem_filter.mpr
          ⟨asn.hActiveSub i.succ ((mem_keyFinset_iff _ y).mpr hy_succ),hyL⟩
      obtain ⟨hy1,hy2⟩:=rankVL_bounds asn hy_VL
      have hbst_push:(BinaryTree.node y .nil (asn.treeAt i.castSucc)).IsBST:=by
        have h:=htree_step ▸ hT'_bst
        simpa [DequeOp.step,SplayTree.push] using h
      have hU_succ:asn.U i.succ = .node y .nil (asn.U i.castSucc):=by
        unfold ThreeWayKeyAssignment.U
        rw [htree_step]
        exact projL_node_le asn.Lm y .nil (asn.treeAt i.castSucc) hbst_push hyL
      have hy_U_succ:y ∈ asn.U i.succ:=by rw [hU_succ]; exact .here
      apply exact_push (P:=popCount ops) (x:=rankVL asn y)
      · refine ⟨⟨hy1,hy2,?_⟩,trivial⟩
        intro k hk
        rw [simTreeAt,mem_rightSpineConcat_iff] at hk
        rcases hk with hkU | hkC
        · obtain ⟨uR,huR,rfl⟩:=(mem_map_iff _ _ _).mp hkU
          have hu_T:uR ∈ asn.treeAt i.castSucc:=(mem_projL_iff asn.Lm hT_bst uR).mp huR |>.1
          exact rankVL_lt_of_lt asn hy_VL (mem_VL_of_mem_U asn i.castSucc huR) (hvalR uR hu_T)
        · rw [mem_rightChain_iff,tailRanks,List.mem_map] at hkC
          obtain ⟨zR,hzR,rfl⟩:=hkC
          have hzR_succ:zR ∈ tailInjectKeysR asn (i.val + 1):=by
            simp only [Fin.val_castSucc] at hzR
            rw [htail_step,hinj_none] at hzR
            exact hzR
          obtain ⟨hz_VL,j,hij,hop_j,hzL⟩:=mem_tailInjectKeysR_props asn hzR_succ
          exact rankVL_lt_of_lt asn hy_VL hz_VL
            (lt_of_mem_U_before_inject asn j zR hop_j hzL i.succ hij y hy_U_succ)
      · unfold simTreeAt simU
        simp only [List.foldl_cons,List.foldl_nil,OneSidedOp.step,SplayTree.push,
          Fin.val_castSucc,hU_succ,htail_eq]
        rfl
      · simp [oneSidedCascadeCost,OneSidedOp.cascadeRots,DequeOp.isPop]
    · have hy_gt:asn.Lm < y:=lt_of_not_ge hyL
      have hbst_push:(BinaryTree.node y .nil (asn.treeAt i.castSucc)).IsBST:=by
        have h:=htree_step ▸ hT'_bst
        simpa [DequeOp.step,SplayTree.push] using h
      have hU_succ_nil:asn.U i.succ = .nil:=by
        unfold ThreeWayKeyAssignment.U
        rw [htree_step]
        exact projL_node_gt asn.Lm y .nil (asn.treeAt i.castSucc) hbst_push hy_gt
      have hU_prev_nil:asn.U i.castSucc = .nil:=by
        apply BinaryTree.eq_nil_of_toKeyList_eq_nil
        cases hkl:(asn.U i.castSucc).toKeyList with
        | nil => rfl
        | cons u us =>
          exfalso
          have hu_U:u ∈ asn.U i.castSucc:=
            BinaryTree.mem_iff_mem_toKeyList.mpr (by rw [hkl]; exact List.mem_cons_self)
          obtain ⟨hu_T,huL⟩:=(mem_projL_iff asn.Lm hT_bst u).mp hu_U
          exact absurd huL (not_le.mpr (lt_trans hy_gt (hvalR u hu_T)))
      apply exact_quiet
      · simp [simTreeAt,simU,hU_succ_nil,hU_prev_nil,htail_eq]
      · simp [oneSidedCascadeCost,DequeOp.isPop]
  ·
    rw [hop] at hvalR htree_step
    have hinj_none:injectVLKey? asn i = none:=by simp [injectVLKey?,hop]
    have htail_eq:tailRanks asn i.val = tailRanks asn i.succ.val:=by
      unfold tailRanks
      rw [htail_step,hinj_none]
      rfl
    let T:=asn.treeAt i.castSucc
    let C:=rightChain (tailRanks asn i.val)
    obtain ⟨q,hmax⟩:=exists_maxKey_of_ne_nil hvalR
    have hmax':(dequeSeq asn.T0 asn.opsR i.castSucc).maxKey? = some q:=hmax
    have hq_eKeys:q ∈ ejectDeletedKeys asn.T0 asn.opsR:=by
      simp only [ejectDeletedKeys,List.mem_filterMap,List.mem_finRange,true_and]
      exact ⟨i,by simp [hop,DequeOp.isEject,hmax']⟩
    have hq_VR:asn.Rm ≤ q:=by
      open Classical in
      have hmem:q ∈ (ejectDeletedKeys asn.T0 asn.opsR).toFinset:=List.mem_toFinset.mpr hq_eKeys
      rw [asn.hEjectOrder.2.2] at hmem
      exact (Finset.mem_filter.mp hmem).2
    have hLm_lt_q:asn.Lm < q:=lt_of_lt_of_le asn.hLmRm hq_VR
    have hsp_proj:projL asn.Lm (spliceMax T) = asn.U i.castSucc:=
      projL_spliceMax_of_gt asn.Lm hT_bst hmax hLm_lt_q
    have hej_eq:SplayTree.eject T = ejectCascade T:=
      (h_3_2 T hT_bst hvalR).2.2.2.2.2
    have hnext:asn.treeAt i.succ=ejectCascade T:=by simpa [DequeOp.step,hej_eq,T] using htree_step
    obtain ⟨k,run⟩:=eject_row asn.Lm (rankVL asn) C T hT_bst (hnext ▸ hT'_bst) q hmax hLm_lt_q
    refine ⟨0,k,?_⟩
    change Row (view asn.Lm (rankVL asn) C T)
      (view asn.Lm (rankVL asn) (rightChain (tailRanks asn i.succ.val)) (asn.treeAt i.succ)) 0 0 k 0
    rw [hnext,←htail_eq]
    exact run
  ·
    rw [hop] at hvalR htree_step
    by_cases hzL:z ≤ asn.Lm
    · have hinj_some:injectVLKey? asn i = some z:=by simp [injectVLKey?,hop,hzL]
      have htail_cons:tailRanks asn i.val = rankVL asn z :: tailRanks asn i.succ.val:=by
        unfold tailRanks
        rw [htail_step,hinj_some,List.map_cons]
        rfl
      have hT_all_le:∀ u ∈ asn.treeAt i.castSucc,u ≤ asn.Lm:=
        fun u hu => le_trans (le_of_lt (hvalR u hu)) hzL
      have hU_prev_eq:restrictTree (asn.treeAt i.castSucc) {x | x ≤ asn.Lm} = asn.treeAt i.castSucc:=
        restrictTree_eq_self_of_forall _ _ hT_all_le
      have hbst_inj:(BinaryTree.node z (asn.treeAt i.castSucc) .nil).IsBST:=by
        have h:=htree_step ▸ hT'_bst
        simpa [DequeOp.step,SplayTree.inject] using h
      have hU_succ:asn.U i.succ = .node z (asn.U i.castSucc) .nil:=by
        unfold ThreeWayKeyAssignment.U
        rw [htree_step,DequeOp.step,SplayTree.inject]
        change projL asn.Lm (.node z (asn.treeAt i.castSucc) .nil) = _
        rw [projL_node_le asn.Lm z (asn.treeAt i.castSucc) .nil hbst_inj hzL,projL_nil,hU_prev_eq]
      let C':=rightChain (tailRanks asn i.succ.val)
      have hsim_prev:simTreeAt asn i.castSucc =
          rightSpineConcat (simU asn i.castSucc) (.node (rankVL asn z) .nil C'):=by
        simp [simTreeAt,htail_cons,rightChain,C']
      have hsim_succ:simTreeAt asn i.succ =
          .node (rankVL asn z) (simU asn i.castSucc) C':=by
        unfold simTreeAt simU
        rw [hU_succ]
        rfl
      obtain ⟨k,run⟩:=sheltered_row (simU asn i.castSucc) (rankVL asn z) C'
      refine ⟨0,k,?_⟩
      change Row (tree (simTreeAt asn i.castSucc)) (tree (simTreeAt asn i.succ)) 0 0 k 0
      rw [hsim_prev,hsim_succ];exact run
    · have hinj_none:injectVLKey? asn i = none:=by simp [injectVLKey?,hop,hzL]
      have htail_eq:tailRanks asn i.val = tailRanks asn i.succ.val:=by
        unfold tailRanks
        rw [htail_step,hinj_none]
        rfl
      have hz_gt:asn.Lm < z:=lt_of_not_ge hzL
      have hbst_inj:(BinaryTree.node z (asn.treeAt i.castSucc) .nil).IsBST:=by
        have h:=htree_step ▸ hT'_bst
        simpa [DequeOp.step,SplayTree.inject] using h
      have hU_succ:asn.U i.succ = asn.U i.castSucc:=by
        unfold ThreeWayKeyAssignment.U
        rw [htree_step,DequeOp.step,SplayTree.inject]
        exact projL_node_gt asn.Lm z (asn.treeAt i.castSucc) .nil hbst_inj hz_gt
      apply exact_quiet
      · simp [simTreeAt,simU,hU_succ,htail_eq]
      · simp [oneSidedCascadeCost,DequeOp.isPop]
end DequeSplay.RightCompiler.Pinned
end
/- BEGIN source module Splay.CompilerPinnedArm -/
section
variable {α β γ:Type _}
namespace DequeSplay.RightCompiler.Pinned
open SplayTree Solution.EmptyingMod1.EmptyingSimInternal
private theorem glue (m:Nat) (g:Fin (m+1)→ DequeSplay.Tree) (p f:Fin m→ Nat)
    (rows:∀i,∃a k,Row (g i.castSucc) (g i.succ) a (p i) k (f i)) :
    ∃a k,History (g 0) (g (Fin.last m)) a (∑i,p i) k (∑i,f i):=by
  induction m with
  | zero => exact ⟨0,0,by simpa using (History.nil (g 0))⟩
  | succ m ih =>
    obtain ⟨a,k,r⟩:=rows 0
    obtain ⟨b,l,h⟩:=ih (fun i=> g i.succ) (fun i=> p i.succ) (fun i=> f i.succ)
      (fun i=> rows i.succ)
    refine ⟨a+b,k+l,?_⟩
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    exact History.cons r h
theorem arm (h_3_2:Ty_lem_3_2) {α:Type} [LinearOrder α] {m:Nat}
    {init:BST α} {ops:Fin m→ DequeOp α} (asn:ThreeWayKeyAssignment init ops) :
    ∃w,NativeRun .nil w .nil ∧ w.length≤29*popCount ops ∧ asn.cPopU≤ nativeCost .nil w ∧ (∀x,Op.pushMax x ∉ w):=by
  classical
  let g (t:Fin (m+1)):=tree (simTreeAt asn t)
  let p (i:Fin m):Nat:=if (asn.opsR i).isPop then 1 else 0
  let f (i:Fin m):Nat:=if (asn.opsR i).isPop then
    ((popCascadePairs (asn.treeAt i.castSucc)).filter (fun z=> z.1∈asn.VL∧z.2∈asn.VL)).length else 0
  obtain ⟨a,k,H⟩:=glue m g p f (source_row h_3_2 asn)
  have counts:∑i,p i=popCount ops:=by
    rw [popCount,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have hk:=asn.hKind i
    rcases h1:ops i with _|_|_|_ <;> rcases h2:asn.opsR i with _|_|_|_ <;>
      simp [p,h1,h2,DequeOp.isPop,DequeOp.sameKind] at hk ⊢
  have endState:g (Fin.last m)=.nil:=by simp [g,simTreeAt_last_eq_nil,tree]
  rw [endState,counts] at H
  have sorted:(g 0).Ordered:=by
    change (tree (simTreeAt asn 0)).inorder.Pairwise (·<·)
    rw [tree_inorder]
    exact (IsBST_iff_toKeyList_sorted _).mp (simTreeAt_props asn 0).2.1
  exact compile_emptying sorted H
end DequeSplay.RightCompiler.Pinned
end
/- BEGIN source module Splay.CompilerPinnedDual -/
section
variable {α β γ:Type _}
/- The assignment-level duality used inside MWYZ's
`EmptyingSimInternal.mirror_eject_to_oneSided`, exposed before the
choice of a one-sided executor so that a genuinely compiled witness
can be passed through the same dual. The order reversal and the
offline-assignment structure proof follow pinned revision 2b2f071. -/
namespace DequeSplay.PinnedDual
open SplayTree Solution.EmptyingMod1.EmptyingSimInternal
theorem assignment {α:Type} [LinearOrder α] {m:ℕ}
    (init:BST α) (ops:Fin m → DequeOp α) (asn:ThreeWayKeyAssignment init ops)
    (hValid:ValidDequeSeq init.tree ops) :
    ∃ (initDual:BST αᵒᵈ) (opsDual:Fin m → DequeOp αᵒᵈ)
      (asnDual:ThreeWayKeyAssignment initDual opsDual),
      ValidDequeSeq initDual.tree opsDual ∧ popCount opsDual=ejectCount ops ∧
        asnDual.cPopU=asn.cEjectW:=by
  have hantiD:∀ x y:α,OrderDual.toDual x < OrderDual.toDual y ↔ y < x:=
    fun _ _ => Iff.rfl
  have hantiR:∀ x y:ℝ,-x < -y ↔ y < x:=
    fun _ _ => neg_lt_neg_iff
  let initDual:BST αᵒᵈ:={
    tree:=flipTree OrderDual.toDual init.tree
    hBST:=isBST_flipTree hantiD init.hBST
  }
  let opsDual:Fin m → DequeOp αᵒᵈ:=fun i => flipOp OrderDual.toDual (ops i)
  let T0Dual:BinaryTree ℝ:=flipTree (fun x => -x) asn.T0
  let opsRDual:Fin m → DequeOp ℝ:=fun i => flipOp (fun x => -x) (asn.opsR i)
  have hValidDual:ValidDequeSeq initDual.tree opsDual:=
    (validDequeSeq_flipTree hantiD init.tree ops).mpr hValid
  have hpCountDual:popCount opsDual = ejectCount ops:=
    popCount_flipOp OrderDual.toDual ops
  have heCountDual:ejectCount opsDual = popCount ops:=
    ejectCount_flipOp OrderDual.toDual ops
  let asnDual:ThreeWayKeyAssignment initDual opsDual:={
    T0:=T0Dual
    opsR:=opsRDual
    Lm:=-asn.Rm
    Rm:=-asn.Lm
    hLmRm:=neg_lt_neg asn.hLmRm
    hKind:=fun i => by
      have hk:=asn.hKind i
      cases h1:ops i <;> cases h2:asn.opsR i <;>
        · rw [h1,h2] at hk
          simp [opsDual,opsRDual,h1,h2,flipOp,DequeOp.sameKind] at hk ⊢
    hValidR:=(validDequeSeq_flipTree hantiR asn.T0 asn.opsR).mpr asn.hValidR
    hBST:=fun t => by
      rw [dequeSeq_flipTree hantiR]
      exact isBST_flipTree hantiR (asn.hBST t)
    hShape:=fun t => by
      change (dequeSeq T0Dual opsRDual t).map (fun _ => ()) =
        (dequeSeq (flipTree OrderDual.toDual init.tree) opsDual t).map (fun _ => ())
      rw [dequeSeq_flipTree hantiR,dequeSeq_flipTree hantiD,
        map_unit_flipTree,map_unit_flipTree,asn.hShape t]
    hCost:=by
      change dequeSequenceCost T0Dual opsRDual =
        dequeSequenceCost (flipTree OrderDual.toDual init.tree) opsDual
      rw [dequeSequenceCost_flipTree hantiR,dequeSequenceCost_flipTree hantiD,asn.hCost]
    everPresentKeys:=open Classical in asn.everPresentKeys.image (fun x => -x)
    hActiveSub:=fun t => by
      open Classical in
      rw [dequeSeq_flipTree hantiR,keyFinset_flipTree]
      exact Finset.image_subset_iff.mpr (fun x hx =>
        Finset.mem_image_of_mem _ (asn.hActiveSub t hx))
    hEverCard:=by
      open Classical in
      have hcard:(asn.everPresentKeys.image (fun x:ℝ => -x)).card = asn.everPresentKeys.card:=
        Finset.card_image_of_injective _ neg_injective
      have hnodes:initDual.tree.num_nodes = init.tree.num_nodes:=
        num_nodes_flipTree OrderDual.toDual init.tree
      have h_orig:=asn.hEverCard
      rw [hcard,hpCountDual,heCountDual,hnodes]
      omega
    hSurviving:=by
      open Classical in
      rw [dequeSeq_flipTree hantiR,keyFinset_flipTree,asn.hSurviving]
      ext y
      simp only [Finset.mem_image,Finset.mem_filter]
      constructor
      · rintro ⟨x,⟨hx,hL,hR⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,by linarith,by linarith⟩
      · rintro ⟨⟨x,hx,rfl⟩,hL,hR⟩
        exact ⟨x,⟨hx,by linarith,by linarith⟩,rfl⟩
    hPopOrder:=by
      open Classical in
      dsimp only
      rw [popDeletedKeys_flipTree hantiR]
      refine ⟨?_,?_,?_⟩
      · have he_sort:=asn.hEjectOrder.1
        generalize ejectDeletedKeys asn.T0 asn.opsR = es at he_sort
        induction es with
        | nil => simp
        | cons a rest ih =>
          obtain ⟨ha_gt,hrest⟩:=List.pairwise_cons.mp he_sort
          simp only [List.map_cons,List.pairwise_cons,List.mem_map]
          refine ⟨?_,ih hrest⟩
          rintro _ ⟨b,hb,rfl⟩
          exact neg_lt_neg (ha_gt b hb)
      · rw [List.length_map,asn.hEjectOrder.2.1,hpCountDual]
      · rw [list_toFinset_map,asn.hEjectOrder.2.2]
        ext y
        simp only [Finset.mem_image,Finset.mem_filter]
        constructor
        · rintro ⟨x,⟨hx,hR⟩,rfl⟩
          exact ⟨⟨x,hx,rfl⟩,by linarith⟩
        · rintro ⟨⟨x,hx,rfl⟩,hR⟩
          exact ⟨x,⟨hx,by linarith⟩,rfl⟩
    hEjectOrder:=by
      open Classical in
      dsimp only
      rw [ejectDeletedKeys_flipTree hantiR]
      refine ⟨?_,?_,?_⟩
      · have hp_sort:=asn.hPopOrder.1
        generalize popDeletedKeys asn.T0 asn.opsR = ps at hp_sort
        induction ps with
        | nil => simp
        | cons a rest ih =>
          obtain ⟨ha_lt,hrest⟩:=List.pairwise_cons.mp hp_sort
          simp only [List.map_cons,List.pairwise_cons,List.mem_map]
          refine ⟨?_,ih hrest⟩
          rintro _ ⟨b,hb,rfl⟩
          exact neg_lt_neg (ha_lt b hb)
      · rw [List.length_map,asn.hPopOrder.2.1,heCountDual]
      · rw [list_toFinset_map,asn.hPopOrder.2.2]
        ext y
        simp only [Finset.mem_image,Finset.mem_filter]
        constructor
        · rintro ⟨x,⟨hx,hL⟩,rfl⟩
          exact ⟨⟨x,hx,rfl⟩,by linarith⟩
        · rintro ⟨⟨x,hx,rfl⟩,hL⟩
          exact ⟨x,⟨hx,by linarith⟩,rfl⟩
  }
  refine ⟨initDual,opsDual,asnDual,hValidDual,hpCountDual,?_⟩
  open Classical in
  unfold ThreeWayKeyAssignment.cPopU ThreeWayKeyAssignment.cEjectW
  apply Finset.sum_congr rfl
  intro i _
  have hisPop:(asnDual.opsR i).isPop = (asn.opsR i).isEject:=isPop_flipOp _ (asn.opsR i)
  rw [hisPop]
  split_ifs with hej
  · have htree:asnDual.treeAt i.castSucc = flipTree (fun x => -x) (asn.treeAt i.castSucc):=
      dequeSeq_flipTree hantiR asn.T0 asn.opsR i.castSucc
    rw [htree,popCascadePairs_flipTree,List.filter_map,List.length_map]
    congr 1
    apply List.filter_congr
    intro p _
    have hmem_iff:∀ z:ℝ,(-z ∈ asnDual.VL) ↔ (z ∈ asn.VR):=by
      intro z
      simp only [ThreeWayKeyAssignment.VL,ThreeWayKeyAssignment.VR,Finset.mem_filter,
        asnDual,Finset.mem_image]
      constructor
      · rintro ⟨⟨x,hx,hxz⟩,hle⟩
        have hzx:x = z:=neg_injective hxz
        subst hzx
        exact ⟨hx,by linarith⟩
      · rintro ⟨hz,hge⟩
        exact ⟨⟨z,hz,rfl⟩,by linarith⟩
    simp [Function.comp,hmem_iff]
  · rfl
end DequeSplay.PinnedDual
end
/- BEGIN source module Splay.DeathClock -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace DeathClock
def next:List Op → Nat → Nat
  | [],_ => 0
  | a::w,x => if a=.pop x then 0 else next w x+1
def atDate (i:Nat) (w:List Op) (x:Nat):Nat:=i+next w x
structure Ready (xs:List Nat) (w:List Op):Prop where
  occurs:∀x∈xs,next w x< w.length
  ordered:xs.Pairwise (fun x y=> next w x< next w y)
theorem Ready.sublist {as bs:List Nat} {w:List Op}
    (whole:Ready bs w) (sub:as.Sublist bs):Ready as w:=
  ⟨fun _ hx=> whole.occurs _ (sub.subset hx),whole.ordered.sublist sub⟩
theorem Ready.skip {xs:List Nat} {w:List Op} {a:Op} (whole:Ready xs w)
    (skip:∀x∈xs,a≠.pop x):Ready xs (a::w):=by
  refine ⟨?_,?_⟩
  · intro x m; simpa [next,skip x m] using whole.occurs x m
  · exact whole.ordered.imp_of_mem (fun {x y} mx my lt=> by
      simpa [next,skip x mx,skip y my] using lt)
theorem Ready.clock_order {xs w} (h:Ready xs w) (i:Nat) :
    (xs.map (atDate i w)).Pairwise (·<·):=by
  apply List.pairwise_map.mpr
  exact h.ordered.imp (fun lt=> Nat.add_lt_add_left lt i)
theorem backward {s t:Tree} {op:Op} {w:List Op} (step:NativeStep s op t)
    (o:s.Ordered) (after:Ready t.inorder w):Ready s.inorder (op::w):=by
  cases step with
  | push small =>
    exact (after.sublist (List.Sublist.cons _ (List.Sublist.refl _))).skip (by simp)
  | pushMax big =>
    exact (after.sublist (List.sublist_append_left _ _)).skip (by simp)
  | shift p y a b c =>
    have same:=after.skip (a:=.shift y) (by simp)
    simpa only [Tree.inorder,List.append_assoc,List.cons_append] using same
  | @pop x s min =>
    have eq:=Tree.min_pop_inorder min
    unfold Tree.Ordered at o
    rw [eq] at o ⊢
    have low:=(List.pairwise_cons.mp o).1
    have skip:=after.skip (a:=.pop x) (by
      intro y m; have:=low y m
      simp; omega)
    constructor
    · intro z mx
      rcases List.mem_cons.mp mx with rfl|m
      · simp [next]
      · exact skip.occurs _ m
    · exact List.pairwise_cons.mpr ⟨fun y m=> by
          have ne:_≠y:=Nat.ne_of_lt (low y m)
          simp [next,ne],skip.ordered⟩
end DeathClock
namespace NativeRun
open DeathClock
theorem ready {s t:Tree} {w:List Op} (run:NativeRun s w t)
    (o:s.Ordered) (empty:t=.nil):Ready s.inorder w:=by
  induction run with
  | nil u => subst u; exact ⟨by simp [Tree.inorder],by simp [Tree.inorder]⟩
  | cons step tail ih => exact backward step o (ih (step.ordered o) empty)
end NativeRun
end DequeSplay
end
/- BEGIN source module Splay.ClockedStep -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace DeathClock
private theorem same_date {i:Nat} {op:Op} {w:List Op} {x:Nat}
    (e:op≠.pop x):atDate i (op::w) x=atDate (i+1) w x:=by
  simp only [atDate,next,if_neg e]; omega
private theorem min_shape {t:Tree} {x:Nat} (m:t.minKey=some x) :
    ∃K rest,encode t=cons x K rest ∧ encode t.pop=K++rest.pairOff:=by
  have head:=m
  rw [Tree.minKey_inorder,←encode_labels] at head
  cases es:encode t with
  | nil => simp [es,labels] at head
  | cons k K rest =>
    rw [es] at head
    have eq:k=x:=Option.some.inj head
    subst k
    refine ⟨K,rest,rfl,?_⟩
    have same:=tree_pop (encode t)
    rw [tree_encode,es] at same
    rw [←same,encode_tree]
    rfl
theorem native_step {s t:Tree} {op:Op} {w:List Op} (i:Nat)
    (step:NativeStep s op t) (o:s.Ordered) (ready:Ready t.inorder w) :
    Step i ((encode s).rename (atDate i (op::w))) (op.rename (atDate i (op::w)))
      ((encode t).rename (atDate (i+1) w)):=by
  cases step with
  | @push x t small =>
    have eq:atDate i (.push x::w)=atDate (i+1) w:=funext (fun _=> same_date (by simp))
    rw [eq]
    simp only [encode,rename_append,nil_append,rename_one,Op.rename]
    have proper:i< atDate (i+1) w x:=by unfold atDate; omega
    apply Step.push _ _ proper
    intro y mem
    have ord:=ready.clock_order (i+1)
    simp only [Tree.inorder,List.nil_append,List.map_cons] at ord
    exact (List.pairwise_cons.mp ord).1 y (by simpa using mem)
  | @pushMax x t big =>
    have eq:atDate i (.pushMax x::w)=atDate (i+1) w:=funext (fun _=> same_date (by simp))
    rw [eq]
    simp only [encode,rename_append,rename_one,Op.rename,rename]
    apply Step.pushMax _ _ (by unfold atDate; omega)
    intro y mem
    have ord:=ready.clock_order (i+1)
    simp only [Tree.inorder,List.map_append,List.map_cons,List.map_nil] at ord
    exact (List.pairwise_append.mp ord).2.2 y (by simpa using mem) _ List.mem_cons_self
  | shift p y a b c =>
    have eq:atDate i (.shift y::w)=atDate (i+1) w:=funext (fun _=> same_date (by simp))
    rw [eq]
    simp only [encode,rename_append,rename_one,Op.rename]
    apply Step.shift
  | @pop x t min =>
    obtain ⟨K,r,es,after⟩:=min_shape min
    have fx:atDate i (.pop x::w) x=i:=by simp [atDate,next]
    have low:=Tree.min_pop_inorder min
    unfold Tree.Ordered at o
    rw [low] at o
    have survivor:=(List.pairwise_cons.mp o).1
    let f:=atDate i (.pop x::w)
    have keep:(K++r.pairOff).rename (atDate (i+1) w)=(K++r.pairOff).rename f:=by
      apply rename_congr
      intro y m
      rw [←after,encode_labels] at m
      exact (same_date (by simp [Nat.ne_of_lt (survivor y m)]:Op.pop x≠.pop y)).symm
    rw [es,after,keep]
    simp only [rename,Op.rename,fx,rename_append,←rename_pairs]
    exact Step.pop (K.rename f) (r.rename f)
end DeathClock
end DequeSplay
end
/- BEGIN source module Splay.NativeTrace -/
section
variable {α β γ:Type _}
namespace DequeSplay
open Forest
namespace DeathClock
def state (s:Tree):List Op → Nat → Tree
  | [],_ => s
  | _::_,0 => s
  | a::w,i+1 => state (s.applyOp a) w i
theorem state_succ (s:Tree) {w:List Op} (i:Nat) (valid:i< w.length) :
    (state s w i).applyOp w[i]=state s w (i+1):=by
  induction w generalizing s i with
  | nil => simp at valid
  | cons a w ih =>
    cases i with
    | zero => cases w <;> rfl
    | succ i => exact ih (s.applyOp a) i (by simpa using valid)
theorem state_nil (s:Tree) (w:List Op):state s w 0=s:=by cases w <;> rfl
end DeathClock
namespace NativeRun
open DeathClock
theorem tail_at {s t:Tree} {w:List Op} (run:NativeRun s w t) (i:Nat) :
    NativeRun (state s w i) (w.drop i) t:=by
  induction run generalizing i with
  | nil => simp [state]; exact .nil _
  | cons step tail ih =>
    cases i with
    | zero => exact .cons step tail
    | succ i => simpa [state,step.eval] using ih i
theorem state_ordered {s t:Tree} {w:List Op} (run:NativeRun s w t) (o:s.Ordered) (i:Nat) :
    (state s w i).Ordered:=by
  induction run generalizing i with
  | nil => exact o
  | cons step tail ih =>
    cases i with
    | zero => exact o
    | succ i => simpa [state,step.eval] using ih (step.ordered o) i
theorem finish_state {s t:Tree} {w:List Op} (run:NativeRun s w t) :
    state s w w.length=t:=by
  have tail:=run.tail_at w.length
  simp only [List.drop_length] at tail
  cases tail; rfl
theorem next_step {s t:Tree} {w:List Op} (run:NativeRun s w t) {i} (v:i< w.length) :
    NativeStep (state s w i) w[i] (state s w (i+1)):=by
  have h:=run.tail_at i
  rw [List.drop_eq_getElem_cons v] at h
  have raw:NativeStep (state s w i) w[i] ((state s w i).applyOp w[i]):=by
    cases h with
    | cons step => rw [step.eval]; exact step
  simpa only [state_succ _ _ v] using raw
end NativeRun
namespace DeathClock
def nativeOp (w:List Op) (i:Nat):Op:=w[i]?.getD (.pop 0)
theorem nativeOp_get {w:List Op} {i:Nat} (v:i< w.length):nativeOp w i=w[i]:=by
  simp [nativeOp,List.getElem?_eq_getElem v]
def lift {w:List Op} (run:NativeRun .nil w .nil):Trace where
  n:=w.length
  atTime i:=(encode (state .nil w i)).rename (atDate i (w.drop i))
  op i:=(nativeOp w i).rename (atDate i (w.drop i))
  start:=by simp [state_nil,encode,rename]
  finish:=by simp [run.finish_state,encode,rename]
  step i v:=by
    rw [nativeOp_get v,List.drop_eq_getElem_cons v]
    exact native_step i (run.next_step v) (run.state_ordered (by simp [Tree.Ordered,Tree.inorder]) i)
      ((run.tail_at (i+1)).ready (run.state_ordered (by simp [Tree.Ordered,Tree.inorder]) _) rfl)
theorem lift_length {w:List Op} (run:NativeRun .nil w .nil):(lift run).n=w.length:=rfl
end DeathClock
end DequeSplay
end
/- BEGIN source module Splay.NativeCosts -/
section
variable {α β γ:Type _}
namespace DequeSplay.DeathClock
open Forest
theorem lift_pairs {w:List Op} (run:NativeRun .nil w .nil) (i:Nat) :
    ((lift run).pairs i).length=(nativeOp w i).nativePairs (state .nil w i):=by
  unfold Trace.pairs Op.nativePairs
  change (match (nativeOp w i).rename _,((encode (state .nil w i)).rename _) with
    | .pop _,.cons _ _ r=> r.links | _,_=>[]).length=_
  cases hop:nativeOp w i <;> cases htree:encode (state .nil w i) <;>
    simp [Op.rename,rename]
theorem native_cost_sum (s:Tree) (w:List Op) :
    ((List.range w.length).map (fun i=>(nativeOp w i).nativePairs (state s w i))).sum=
    nativeCost s w:=by
  induction w generalizing s with
  | nil => simp [nativeCost]
  | cons a w ih =>
    rw [List.length_cons,List.range_succ_eq_map]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,nativeCost]
    change a.nativePairs s + ((List.range w.length).map
      (fun i=>(nativeOp w i).nativePairs (state (s.applyOp a) w i))).sum=_
    rw [ih]
theorem lift_cost {w:List Op} (run:NativeRun .nil w .nil):(lift run).cost=nativeCost .nil w:=by
  unfold Trace.cost
  simp only [lift_length,lift_pairs]
  exact native_cost_sum _ _
end DequeSplay.DeathClock
end
/- BEGIN source module Solution.KeyAssignmentSpine -/
section
variable {α β γ:Type _}
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
namespace Solution.KeyAssignmentSpine
open SplayTree BinaryTree
private theorem map_num_nodes {α β:Type} (f:α → β) (t:BinaryTree α) :
    (t.map f).num_nodes = t.num_nodes:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr => simp [BinaryTree.map,num_nodes,ihl,ihr]
private theorem toKeyList_map {α β:Type} (f:α → β) (t:BinaryTree α) :
    (t.map f).toKeyList = t.toKeyList.map f:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr => simp [BinaryTree.map,toKeyList,ihl,ihr]
private theorem mem_map_iff {α β:Type} (f:α → β) (t:BinaryTree α) (y:β) :
    y ∈ t.map f ↔ ∃ x ∈ t,f x = y:=by
  rw [mem_iff_mem_toKeyList,toKeyList_map,List.mem_map]
  simp only [mem_iff_mem_toKeyList]
private theorem mirror_map {α β:Type} (f:α → β) (t:BinaryTree α) :
    (t.map f).mirror = t.mirror.map f:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr => simp [BinaryTree.map,mirror,ihl,ihr]
private theorem mem_mirror_iff {α:Type} (t:BinaryTree α) (x:α) :
    x ∈ t.mirror ↔ x ∈ t:=by
  rw [mem_iff_mem_toKeyList,toKeyList_mirror,List.mem_reverse,← mem_iff_mem_toKeyList]
private theorem mem_keyFinset_iff {α:Type} [DecidableEq α] (t:BinaryTree α) (x:α) :
    x ∈ keyFinset t ↔ x ∈ t:=by
  induction t with
  | nil => simp [keyFinset]
  | node k l r ihl ihr =>
    simp only [keyFinset,Finset.mem_insert,Finset.mem_union,mem_node_iff,ihl,ihr]
private theorem toKeyList_toFinset_eq {α:Type} [DecidableEq α] (t:BinaryTree α) :
    t.toKeyList.toFinset = keyFinset t:=by
  ext x
  rw [List.mem_toFinset,← mem_iff_mem_toKeyList,mem_keyFinset_iff]
private theorem card_keyFinset_of_isBST {α:Type} [LinearOrder α] (t:BinaryTree α)
    (ht:t.IsBST) :
    (open Classical in (keyFinset t).card) = t.num_nodes:=by
  classical
  have hsorted:t.toKeyList.Pairwise (· < ·):=(IsBST_iff_toKeyList_sorted t).mp ht
  have hnodup:t.toKeyList.Nodup:=hsorted.imp ne_of_lt
  rw [← toKeyList_toFinset_eq,List.toFinset_card_of_nodup hnodup,num_nodes_eq_length_toKeyList]
private theorem minKey?_eq_none_iff {α:Type} (t:BinaryTree α) :
    t.minKey? = none ↔ t = .nil:=by
  cases t with
  | nil => simp [BinaryTree.minKey?]
  | node k l r =>
    simp only [BinaryTree.minKey?,reduceCtorEq,iff_false]
    cases l.minKey? <;> simp
private theorem maxKey?_eq_none_iff {α:Type} (t:BinaryTree α) :
    t.maxKey? = none ↔ t = .nil:=by
  cases t with
  | nil => simp [BinaryTree.maxKey?]
  | node k l r =>
    simp only [BinaryTree.maxKey?,reduceCtorEq,iff_false]
    cases r.maxKey? <;> simp
private theorem minKey?_mem {α:Type} (t:BinaryTree α) (x:α) (h:t.minKey? = some x) :
    x ∈ t:=by
  induction t generalizing x with
  | nil => simp [BinaryTree.minKey?] at h
  | node k l r ihl _ =>
    simp only [BinaryTree.minKey?] at h
    cases hl:l.minKey? with
    | none =>
      rw [hl] at h; injection h with hEq; subst hEq; exact .here
    | some m =>
      rw [hl] at h; injection h with hEq; subst hEq; exact .left (ihl m hl)
private theorem minKey?_le_of_isBST {α:Type} [LinearOrder α] (t:BinaryTree α) (x:α)
    (ht:t.IsBST) (hmin:t.minKey? = some x):∀ y ∈ t,x ≤ y:=by
  induction t generalizing x with
  | nil => simp [BinaryTree.minKey?] at hmin
  | node k l r ihl _ =>
    simp only [BinaryTree.minKey?] at hmin
    have hl_bst:=IsBST_left_of_IsBST ht
    cases hl:l.minKey? with
    | none =>
      rw [hl] at hmin
      rcases Option.some.inj hmin with rfl
      have hl_nil:l = .nil:=(minKey?_eq_none_iff l).mp hl
      subst hl_nil
      intro y hy
      rcases mem_node_iff.mp hy with rfl | hyl | hyr
      · exact le_rfl
      · simp at hyl
      · exact le_of_lt (gt_of_IsBST_right .nil k r ht hyr)
    | some m =>
      rw [hl] at hmin
      rcases Option.some.inj hmin with rfl
      have hm_lt_k:m < k:=lt_of_IsBST_left l k r ht (minKey?_mem l m hl)
      intro y hy
      rcases mem_node_iff.mp hy with rfl | hyl | hyr
      · exact le_of_lt hm_lt_k
      · exact ihl m hl_bst hl y hyl
      · exact le_of_lt (lt_trans hm_lt_k (gt_of_IsBST_right l k r ht hyr))
private def leftSpineLenU:BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l _ => 1 + leftSpineLenU l
private def rightSpineLenU:BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ _ r => 1 + rightSpineLenU r
private def descendLeftPoly {α:Type} :
    BinaryTree α → List (α × BinaryTree α) → BinaryTree α × List (α × BinaryTree α)
  | .nil,acc => (.nil,acc)
  | .node _ .nil r,acc => (r,acc)
  | .node k l@(.node _ _ _) r,acc => descendLeftPoly l ((k,r) :: acc)
private def splayLeftSpinePoly {α:Type} :
    BinaryTree α → List (α × BinaryTree α) → BinaryTree α
  | c,[] => c
  | c,[(k1,s1)] => .node k1 c s1
  | c,(k1,s1) :: (k2,s2) :: rest =>
      splayLeftSpinePoly (.node k1 c (.node k2 s1 s2)) rest
private def popPoly {α:Type} (t:BinaryTree α):BinaryTree α:=
  let (c,path):=descendLeftPoly t []
  splayLeftSpinePoly c path
private def toFrameL {α:Type} (p:α × BinaryTree α):Frame α:=
  { dir:=.L,key:=p.1,sibling:=p.2 }
private theorem descendLeftPoly_map {α β:Type} (f:α → β) (t:BinaryTree α)
    (acc:List (α × BinaryTree α)) :
    descendLeftPoly (t.map f) (acc.map (fun p => (f p.1,p.2.map f))) =
      ((descendLeftPoly t acc).1.map f,
       (descendLeftPoly t acc).2.map (fun p => (f p.1,p.2.map f))):=by
  induction t generalizing acc with
  | nil => simp [descendLeftPoly,BinaryTree.map]
  | node k l r ihl _ =>
    rcases l with _ | ⟨lk,ll,lr⟩
    · simp [descendLeftPoly,BinaryTree.map]
    · simpa [BinaryTree.map,descendLeftPoly] using ihl ((k,r) :: acc)
private theorem splayLeftSpinePoly_map {α β:Type} (f:α → β) (c:BinaryTree α)
    (path:List (α × BinaryTree α)) :
    (splayLeftSpinePoly c path).map f =
      splayLeftSpinePoly (c.map f) (path.map (fun p => (f p.1,p.2.map f))):=by
  induction path using List.twoStepInduction generalizing c with
  | nil => rfl
  | singleton p => rcases p with ⟨k1,s1⟩; rfl
  | cons_cons p1 p2 rest ih _ =>
    rcases p1 with ⟨k1,s1⟩; rcases p2 with ⟨k2,s2⟩
    simpa [splayLeftSpinePoly,BinaryTree.map] using ih (.node k1 c (.node k2 s1 s2))
private theorem popPoly_map {α β:Type} (f:α → β) (t:BinaryTree α) :
    (popPoly t).map f = popPoly (t.map f):=by
  unfold popPoly
  have hd:=descendLeftPoly_map f t []
  simp only [List.map_nil] at hd
  rw [hd,splayLeftSpinePoly_map]
private theorem descendLeftPoly_len {α:Type} (t:BinaryTree α)
    (acc:List (α × BinaryTree α)) (hne:t ≠ .nil) :
    (descendLeftPoly t acc).2.length + 1 = leftSpineLenU (t.map (fun _ => ())) + acc.length:=by
  induction t generalizing acc with
  | nil => exact absurd rfl hne
  | node k l r ihl _ =>
    rcases l with _ | ⟨lk,ll,lr⟩
    · simp [descendLeftPoly,BinaryTree.map,leftSpineLenU]; omega
    · have h1:=ihl ((k,r) :: acc) (by simp)
      simp only [descendLeftPoly,List.length_cons,BinaryTree.map,leftSpineLenU] at h1 ⊢
      omega
private theorem descend_go_minKey {α:Type} [LinearOrder α] (t:BinaryTree α) (x:α)
    (acc:List (α × BinaryTree α)) (ht:t.IsBST) (hmin:t.minKey? = some x) :
    descend.go x t (acc.map toFrameL) =
      (.node x .nil (descendLeftPoly t acc).1,(descendLeftPoly t acc).2.map toFrameL):=by
  induction t generalizing acc with
  | nil => simp [BinaryTree.minKey?] at hmin
  | node k l r ihl _ =>
    have hl_bst:=IsBST_left_of_IsBST ht
    rcases l with _ | ⟨lk,ll,lr⟩
    · simp only [BinaryTree.minKey?,Option.some.injEq] at hmin
      subst hmin
      simp [descend.go,descendLeftPoly]
    · have hl_ne:BinaryTree.node lk ll lr ≠ .nil:=by simp
      cases hl:(BinaryTree.node lk ll lr).minKey? with
      | none => exact absurd ((minKey?_eq_none_iff _).mp hl) hl_ne
      | some m =>
        have hnode_min:(BinaryTree.node k (BinaryTree.node lk ll lr) r).minKey? =
            match (BinaryTree.node lk ll lr).minKey? with
            | none => some k
            | some m => some m:=rfl
        rw [hnode_min,hl] at hmin
        rcases Option.some.inj hmin with rfl
        have hm_lt:m < k:=lt_of_IsBST_left _ k r ht (minKey?_mem _ m hl)
        have hm_ne:m ≠ k:=ne_of_lt hm_lt
        simp only [descend.go,hm_ne,hm_lt,↓reduceIte,descendLeftPoly]
        exact ihl ((k,r) :: acc) hl_bst hl
private theorem splayUp_toFrameL {α:Type} (x:α) (c:BinaryTree α)
    (path:List (α × BinaryTree α)) :
    splayUp (.node x .nil c) (path.map toFrameL) =
      .node x .nil (splayLeftSpinePoly c path):=by
  induction path using List.twoStepInduction generalizing c with
  | nil => rfl
  | singleton p => rcases p with ⟨k1,s1⟩; rfl
  | cons_cons p1 p2 rest ih _ =>
    rcases p1 with ⟨k1,s1⟩; rcases p2 with ⟨k2,s2⟩
    simpa [splayUp,toFrameL,Frame.attach,Dir.bringUp,BinaryTree.rotateRight,
      splayLeftSpinePoly] using ih (.node k1 c (.node k2 s1 s2))
private theorem pop_spec_poly {α:Type} [LinearOrder α] (t:BinaryTree α)
    (ht:t.IsBST) (hne:t ≠ .nil) :
    ∃ x:α,
      t.minKey? = some x ∧
      x ∈ t ∧
      (∀ y ∈ t,x ≤ y) ∧
      SplayTree.pop t = popPoly t ∧
      popCost t = ((leftSpineLenU (t.map (fun _ => ())) - 1:ℕ):ℝ) ∧
      t.toKeyList = x :: (SplayTree.pop t).toKeyList ∧
      (SplayTree.pop t).IsBST ∧
      (∀ y ∈ SplayTree.pop t,x < y) ∧
      (SplayTree.pop t).num_nodes + 1 = t.num_nodes:=by
  cases hmin:t.minKey? with
  | none => exact absurd ((minKey?_eq_none_iff t).mp hmin) hne
  | some x =>
    have hd:=descend_go_minKey t x [] ht hmin
    simp only [List.map_nil] at hd
    have hsplay:splay t x = .node x .nil (popPoly t):=by
      unfold splay descend popPoly
      rw [hd]
      exact splayUp_toFrameL x _ _
    have hpop_eq:SplayTree.pop t = popPoly t:=by
      unfold SplayTree.pop
      rw [hmin]
      dsimp only
      rw [hsplay]
      rfl
    have hcost_eq:popCost t = ((leftSpineLenU (t.map (fun _ => ())) - 1:ℕ):ℝ):=by
      have hlen:=descendLeftPoly_len t [] hne
      simp only [List.length_nil,Nat.add_zero] at hlen
      unfold popCost
      rw [hmin]
      dsimp only
      unfold splay.cost descend
      rw [hd]
      dsimp only
      rw [List.length_map]
      have:(descendLeftPoly t []).2.length = leftSpineLenU (t.map (fun _ => ())) - 1:=by omega
      rw [this]
    have hkeys:t.toKeyList = x :: (SplayTree.pop t).toKeyList:=by
      have hk:=toKeyList_splay t x
      rw [hsplay,← hpop_eq] at hk
      simpa [toKeyList] using hk.symm
    have hsorted:(x :: (SplayTree.pop t).toKeyList).Pairwise (· < ·):=by
      rw [← hkeys]
      exact (IsBST_iff_toKeyList_sorted t).mp ht
    rw [List.pairwise_cons] at hsorted
    have hpop_bst:(SplayTree.pop t).IsBST:=
      (IsBST_iff_toKeyList_sorted _).mpr hsorted.2
    have hpop_gt:∀ y ∈ SplayTree.pop t,x < y:=by
      intro y hy
      exact hsorted.1 y (mem_iff_mem_toKeyList.mp hy)
    have hnodes:(SplayTree.pop t).num_nodes + 1 = t.num_nodes:=by
      rw [num_nodes_eq_length_toKeyList,num_nodes_eq_length_toKeyList t,hkeys,List.length_cons]
    exact ⟨x,rfl,minKey?_mem t x hmin,minKey?_le_of_isBST t x ht hmin,
      hpop_eq,hcost_eq,hkeys,hpop_bst,hpop_gt,hnodes⟩
private def dualTree {α:Type} (t:BinaryTree α):BinaryTree αᵒᵈ:=
  (t.map OrderDual.toDual).mirror
private def dualFrame {α:Type} (f:Frame α):Frame αᵒᵈ:=
  { dir:=f.dir.flip,key:=OrderDual.toDual f.key,sibling:=dualTree f.sibling }
private theorem map_map {α β γ:Type} (f:α → β) (g:β → γ) (t:BinaryTree α) :
    (t.map f).map g = t.map (g ∘ f):=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr => simp [BinaryTree.map,ihl,ihr]
private theorem map_id' {α:Type} (t:BinaryTree α):t.map (fun x => x) = t:=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr => simp [BinaryTree.map,ihl,ihr]
private theorem unDual_dualTree {α:Type} (t:BinaryTree α) :
    (dualTree t).mirror.map OrderDual.ofDual = t:=by
  rw [dualTree,mirror_mirror,map_map]
  exact map_id' t
private theorem dualTree_isBST {α:Type} [LinearOrder α] (t:BinaryTree α) (ht:t.IsBST) :
    (dualTree t).IsBST:=by
  rw [IsBST_iff_toKeyList_sorted] at ht ⊢
  unfold dualTree
  rw [toKeyList_mirror,toKeyList_map,List.pairwise_reverse]
  rw [List.pairwise_map]
  exact ht.imp (fun {a b} hab => OrderDual.toDual_lt_toDual.mpr hab)
private theorem dualTree_minKey? {α:Type} (t:BinaryTree α) :
    (dualTree t).minKey? = t.maxKey?.map OrderDual.toDual:=by
  induction t with
  | nil => rfl
  | node k l r _ ihr =>
    simp only [dualTree,BinaryTree.map,mirror,BinaryTree.minKey?,BinaryTree.maxKey?]
    change (match (dualTree r).minKey? with
      | none => some (OrderDual.toDual k) | some m => some m) = _
    rw [ihr]
    cases r.maxKey? <;> rfl
private theorem descend_go_dualTree {α:Type} [LinearOrder α] (t:BinaryTree α) (q:α)
    (acc:List (Frame α)) :
    descend.go (OrderDual.toDual q) (dualTree t) (acc.map dualFrame) =
      (dualTree (descend.go q t acc).1,(descend.go q t acc).2.map dualFrame):=by
  induction t generalizing acc with
  | nil => rfl
  | node k l r ihl ihr =>
    simp only [dualTree,BinaryTree.map,mirror,descend.go]
    by_cases hqk:q = k
    · subst hqk
      simp [BinaryTree.map]
    · have hnq:OrderDual.toDual q ≠ OrderDual.toDual k:=
        fun h => hqk (OrderDual.toDual.injective h)
      by_cases hqlt:q < k
      · have hnot:¬(OrderDual.toDual q < OrderDual.toDual k):=
          not_lt.mpr (OrderDual.toDual_le_toDual.mpr (le_of_lt hqlt))
        simp only [hqk,hqlt,hnq,hnot,↓reduceIte]
        exact ihl ({ dir:=.L,key:=k,sibling:=r } :: acc)
      · have hklt:k < q:=lt_of_le_of_ne (not_lt.mp hqlt) (Ne.symm hqk)
        have hyes:OrderDual.toDual q < OrderDual.toDual k:=
          OrderDual.toDual_lt_toDual.mpr hklt
        simp only [hqk,hqlt,hnq,hyes,↓reduceIte]
        exact ihr ({ dir:=.R,key:=k,sibling:=l } :: acc)
private theorem dualTree_bringUp {α:Type} (d:Dir) (t:BinaryTree α) :
    dualTree (d.bringUp t) = d.flip.bringUp (dualTree t):=by
  cases d <;> rcases t with _ | ⟨k,_ | ⟨lk,ll,lr⟩,_ | ⟨rk,rl,rr⟩⟩ <;> rfl
private theorem dualTree_attach {α:Type} (c:BinaryTree α) (f:Frame α) :
    dualTree (f.attach c) = (dualFrame f).attach (dualTree c):=by
  rcases f with ⟨_ | _,k,sib⟩ <;> rfl
private theorem dualTree_applyChild_bringUp {α:Type} (d1 d2:Dir) (t:BinaryTree α) :
    dualTree (applyChild d2 d1.bringUp t) =
      applyChild d2.flip d1.flip.bringUp (dualTree t):=by
  rcases t with _ | ⟨k,l,r⟩
  · cases d1 <;> cases d2 <;> rfl
  · cases d2
    · change dualTree ((d1.bringUp l) △[k] r) = applyChild .R d1.flip.bringUp (dualTree (l △[k] r))
      have h:=dualTree_bringUp d1 l
      simp only [applyChild,dualTree,BinaryTree.map,mirror] at h ⊢
      rw [h]
    · change dualTree (l △[k] (d1.bringUp r)) = applyChild .L d1.flip.bringUp (dualTree (l △[k] r))
      have h:=dualTree_bringUp d1 r
      simp only [applyChild,dualTree,BinaryTree.map,mirror] at h ⊢
      rw [h]
private theorem dualTree_splayUp {α:Type} (c:BinaryTree α) (path:List (Frame α)) :
    dualTree (splayUp c path) = splayUp (dualTree c) (path.map dualFrame):=by
  induction path using List.twoStepInduction generalizing c with
  | nil => rfl
  | singleton f =>
    simp [splayUp,dualTree_bringUp,dualTree_attach,dualFrame]
  | cons_cons f1 f2 rest ih _ =>
    have hflip_iff:f1.dir.flip = f2.dir.flip ↔ f1.dir = f2.dir:=by
      cases f1.dir <;> cases f2.dir <;> decide
    simp only [List.map_cons,splayUp]
    by_cases hd:f1.dir = f2.dir
    · have hdf:(dualFrame f1).dir = (dualFrame f2).dir:=hflip_iff.mpr hd
      simp only [hd,hdf,↓reduceIte]
      rw [ih,dualTree_bringUp,dualTree_bringUp,dualTree_attach,dualTree_attach]
      rfl
    · have hdf:(dualFrame f1).dir ≠ (dualFrame f2).dir:=mt hflip_iff.mp hd
      simp only [hd,hdf,↓reduceIte]
      rw [ih,dualTree_bringUp,dualTree_applyChild_bringUp,dualTree_attach,dualTree_attach]
      rfl
private theorem dualTree_splay {α:Type} [LinearOrder α] (t:BinaryTree α) (q:α) :
    dualTree (splay t q) = splay (dualTree t) (OrderDual.toDual q):=by
  unfold splay descend
  have hd:=descend_go_dualTree t q []
  simp only [List.map_nil] at hd
  rw [hd]
  rcases hdg:descend.go q t [] with ⟨c,path⟩
  cases c with
  | nil =>
    cases path with
    | nil => rfl
    | cons f rest =>
      change dualTree (splayUp (f.attach .nil) rest) =
        splayUp ((dualFrame f).attach .nil) (rest.map dualFrame)
      rw [dualTree_splayUp,dualTree_attach]
      rfl
  | node ck cl cr =>
    exact dualTree_splayUp (.node ck cl cr) path
private theorem splay_cost_dualTree {α:Type} [LinearOrder α] (t:BinaryTree α) (q:α) :
    splay.cost t q = splay.cost (dualTree t) (OrderDual.toDual q):=by
  unfold splay.cost descend
  have hd:=descend_go_dualTree t q []
  simp only [List.map_nil] at hd
  rw [hd]
  rcases descend.go q t [] with ⟨_ | ⟨ck,cl,cr⟩,_ | ⟨f,rest⟩⟩ <;>
    simp [dualTree,BinaryTree.map]
private def ejectPoly {α:Type} (t:BinaryTree α):BinaryTree α:=
  (popPoly t.mirror).mirror
private theorem leftSpineLenU_mirror (u:BinaryTree Unit) :
    leftSpineLenU u.mirror = rightSpineLenU u:=by
  induction u with
  | nil => rfl
  | node _ l r _ ihr => simp [mirror,leftSpineLenU,rightSpineLenU,ihr]
private theorem eject_spec_poly {α:Type} [LinearOrder α] (t:BinaryTree α)
    (ht:t.IsBST) (hne:t ≠ .nil) :
    ∃ z:α,
      t.maxKey? = some z ∧
      z ∈ t ∧
      (∀ y ∈ t,y ≤ z) ∧
      SplayTree.eject t = ejectPoly t ∧
      ejectCost t = ((rightSpineLenU (t.map (fun _ => ())) - 1:ℕ):ℝ) ∧
      t.toKeyList = (SplayTree.eject t).toKeyList ++ [z] ∧
      (SplayTree.eject t).IsBST ∧
      (∀ y ∈ SplayTree.eject t,y < z) ∧
      (SplayTree.eject t).num_nodes + 1 = t.num_nodes:=by
  have hd_ne:dualTree t ≠ .nil:=by
    rcases t with _ | ⟨k,l,r⟩
    · exact absurd rfl hne
    · simp [dualTree,BinaryTree.map]
  obtain ⟨nx,hnmin,_,_,hnpop,hncost,hnkeys,_,_,_⟩:=
    pop_spec_poly (dualTree t) (dualTree_isBST t ht) hd_ne
  rw [dualTree_minKey?] at hnmin
  cases hmax:t.maxKey? with
  | none => simp [hmax] at hnmin
  | some z =>
    simp only [hmax,Option.map_some,Option.some.injEq] at hnmin
    subst hnmin
    have hright_dual:∀ u:BinaryTree α,(dualTree u).right = dualTree u.left:=by
      rintro (_ | ⟨k,l,r⟩) <;> rfl
    have hej_dual:dualTree (SplayTree.eject t) = SplayTree.pop (dualTree t):=by
      unfold SplayTree.eject SplayTree.pop
      rw [hmax,dualTree_minKey?,hmax]
      dsimp only [Option.map_some]
      rw [← hright_dual,dualTree_splay]
    have hpop_dual_eq:popPoly (dualTree t) = dualTree (ejectPoly t):=by
      unfold dualTree ejectPoly
      rw [mirror_map,← popPoly_map,mirror_map,mirror_mirror]
    have hej_eq:SplayTree.eject t = ejectPoly t:=by
      have h1:dualTree (SplayTree.eject t) = dualTree (ejectPoly t):=by
        rw [hej_dual,hnpop,hpop_dual_eq]
      have h2:=congrArg (fun u => u.mirror.map OrderDual.ofDual) h1
      simpa only [unDual_dualTree] using h2
    have hcost_eq:ejectCost t = ((rightSpineLenU (t.map (fun _ => ())) - 1:ℕ):ℝ):=by
      unfold ejectCost
      rw [hmax]
      dsimp only
      rw [splay_cost_dualTree]
      have hpop_cost_d:popCost (dualTree t) = splay.cost (dualTree t) (OrderDual.toDual z):=by
        unfold popCost
        rw [dualTree_minKey?,hmax]
        rfl
      rw [← hpop_cost_d,hncost]
      have hmap_eq:(dualTree t).map (fun _ => ()) = (t.map (fun _ => ())).mirror:=by
        rw [dualTree,← mirror_map,map_map]
      rw [hmap_eq,leftSpineLenU_mirror]
    have hkeys_eq:t.toKeyList = (SplayTree.eject t).toKeyList ++ [z]:=by
      rw [← hej_dual] at hnkeys
      unfold dualTree at hnkeys
      rw [toKeyList_mirror,toKeyList_map,toKeyList_mirror,toKeyList_map] at hnkeys
      have hrev:=congrArg (fun xs => xs.reverse.map OrderDual.ofDual) hnkeys
      simpa [List.map_reverse,List.map_append,Function.comp_def] using hrev
    have hsorted:((SplayTree.eject t).toKeyList ++ [z]).Pairwise (· < ·):=by
      rw [← hkeys_eq]
      exact (IsBST_iff_toKeyList_sorted t).mp ht
    rw [List.pairwise_append] at hsorted
    have hej_bst:(SplayTree.eject t).IsBST:=
      (IsBST_iff_toKeyList_sorted _).mpr hsorted.1
    have hej_lt:∀ y ∈ SplayTree.eject t,y < z:=by
      intro y hy
      exact hsorted.2.2 y (mem_iff_mem_toKeyList.mp hy) z (List.mem_singleton_self z)
    have hz_mem:z ∈ t:=by
      rw [mem_iff_mem_toKeyList,hkeys_eq]
      simp
    have hz_ge:∀ y ∈ t,y ≤ z:=by
      intro y hy
      rw [mem_iff_mem_toKeyList,hkeys_eq,List.mem_append,List.mem_singleton] at hy
      rcases hy with hy' | rfl
      · exact le_of_lt (hej_lt y (mem_iff_mem_toKeyList.mpr hy'))
      · exact le_rfl
    have hnodes:(SplayTree.eject t).num_nodes + 1 = t.num_nodes:=by
      rw [num_nodes_eq_length_toKeyList,num_nodes_eq_length_toKeyList t,hkeys_eq,
        List.length_append,List.length_singleton]
    exact ⟨z,rfl,hz_mem,hz_ge,hej_eq,hcost_eq,hkeys_eq,hej_bst,hej_lt,hnodes⟩
private theorem ejectPoly_map {α β:Type} (f:α → β) (t:BinaryTree α) :
    (ejectPoly t).map f = ejectPoly (t.map f):=by
  unfold ejectPoly
  rw [← mirror_map,popPoly_map,mirror_map]
private theorem isBST_push {α:Type} [LinearOrder α] (t:BinaryTree α) (q:α)
    (ht:t.IsBST) (hq:∀ y ∈ t,q < y):(SplayTree.push t q).IsBST:=
  SplayDeque.Direct.isBSTNode q .nil t .left
    ((SplayDeque.Direct.forallTree_iff _ _).mpr hq) SplayDeque.Direct.isBSTNil ht
private theorem isBST_inject {α:Type} [LinearOrder α] (t:BinaryTree α) (q:α)
    (ht:t.IsBST) (hq:∀ y ∈ t,y < q):(SplayTree.inject t q).IsBST:=
  SplayDeque.Direct.isBSTNode q t .nil
    ((SplayDeque.Direct.forallTree_iff _ _).mpr hq) .left ht SplayDeque.Direct.isBSTNil
private theorem dequeSeq_zero {α:Type} [LinearOrder α] {m:ℕ}
    (init:BinaryTree α) (ops:Fin m → DequeOp α) :
    dequeSeq init ops 0 = init:=rfl
private theorem dequeSeq_step {α:Type} [LinearOrder α] {m:ℕ}
    (init:BinaryTree α) (ops:Fin m → DequeOp α) (i:Fin m) :
    dequeSeq init ops i.succ = (ops i).step (dequeSeq init ops i.castSucc):=by
  unfold dequeSeq
  simp [Fin.val_succ,i.isLt]
private theorem dequeSeq_succ_cons {α:Type} [LinearOrder α] {m:ℕ}
    (init:BinaryTree α) (ops:Fin (m + 1) → DequeOp α) (t:Fin (m + 1)) :
    dequeSeq init ops t.succ = dequeSeq ((ops 0).step init) (fun j => ops j.succ) t:=by
  induction t using Fin.induction with
  | zero => exact dequeSeq_step init ops 0
  | succ k ih =>
    rw [dequeSeq_step init ops k.succ,dequeSeq_step _ _ k]
    have hcs:k.succ.castSucc = k.castSucc.succ:=rfl
    rw [hcs,ih]
private theorem validDequeSeq_cons_iff {α:Type} [LinearOrder α] {m:ℕ}
    (init:BinaryTree α) (ops:Fin (m + 1) → DequeOp α) :
    ValidDequeSeq init ops ↔
      (ops 0).Valid init ∧ ValidDequeSeq ((ops 0).step init) (fun j => ops j.succ):=by
  unfold ValidDequeSeq
  rw [Fin.forall_fin_succ]
  constructor
  · rintro ⟨h0,hs⟩
    refine ⟨h0,fun j => ?_⟩
    have hj:=hs j
    have hcs:j.succ.castSucc = j.castSucc.succ:=rfl
    rw [hcs,dequeSeq_succ_cons] at hj
    exact hj
  · rintro ⟨h0,hs⟩
    refine ⟨h0,fun j => ?_⟩
    have hcs:j.succ.castSucc = j.castSucc.succ:=rfl
    rw [hcs,dequeSeq_succ_cons]
    exact hs j
private theorem dequeSequenceCost_cons {α:Type} [LinearOrder α] {m:ℕ}
    (init:BinaryTree α) (ops:Fin (m + 1) → DequeOp α) :
    dequeSequenceCost init ops =
      (ops 0).cost init + dequeSequenceCost ((ops 0).step init) (fun j => ops j.succ):=by
  unfold dequeSequenceCost
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hcs:j.succ.castSucc = j.castSucc.succ:=rfl
  rw [hcs,dequeSeq_succ_cons]
private theorem popCount_cons {α:Type} {m:ℕ} (ops:Fin (m + 1) → DequeOp α) :
    popCount ops = (if (ops 0).isPop then 1 else 0) + popCount (fun j => ops j.succ):=by
  simp only [popCount,Finset.card_filter]
  exact Fin.sum_univ_succ _
private theorem ejectCount_cons {α:Type} {m:ℕ} (ops:Fin (m + 1) → DequeOp α) :
    ejectCount ops = (if (ops 0).isEject then 1 else 0) + ejectCount (fun j => ops j.succ):=by
  simp only [ejectCount,Finset.card_filter]
  exact Fin.sum_univ_succ _
private theorem popDeletedKeys_cons {α:Type} [LinearOrder α] {m:ℕ}
    (init:BinaryTree α) (ops:Fin (m + 1) → DequeOp α) :
    popDeletedKeys init ops =
      (match if (ops 0).isPop then init.minKey? else none with
       | none => []
       | some x => [x]) ++
        popDeletedKeys ((ops 0).step init) (fun j => ops j.succ):=by
  unfold popDeletedKeys
  rw [List.finRange_succ,List.filterMap_cons,List.filterMap_map]
  have htail :
      ((fun i:Fin (m + 1) =>
          if (ops i).isPop then (dequeSeq init ops i.castSucc).minKey? else none) ∘ Fin.succ) =
        fun j:Fin m =>
          if (ops j.succ).isPop then
            (dequeSeq ((ops 0).step init) (fun k => ops k.succ) j.castSucc).minKey?
          else none:=by
    funext j
    simp only [Function.comp_apply]
    have hcs:j.succ.castSucc = j.castSucc.succ:=rfl
    rw [hcs,dequeSeq_succ_cons]
  rw [htail]
  have h0:dequeSeq init ops (0:Fin (m + 1)).castSucc = init:=rfl
  rw [h0]
  cases (if (ops 0).isPop then init.minKey? else none) <;> rfl
private theorem ejectDeletedKeys_cons {α:Type} [LinearOrder α] {m:ℕ}
    (init:BinaryTree α) (ops:Fin (m + 1) → DequeOp α) :
    ejectDeletedKeys init ops =
      (match if (ops 0).isEject then init.maxKey? else none with
       | none => []
       | some z => [z]) ++
        ejectDeletedKeys ((ops 0).step init) (fun j => ops j.succ):=by
  unfold ejectDeletedKeys
  rw [List.finRange_succ,List.filterMap_cons,List.filterMap_map]
  have htail :
      ((fun i:Fin (m + 1) =>
          if (ops i).isEject then (dequeSeq init ops i.castSucc).maxKey? else none) ∘ Fin.succ) =
        fun j:Fin m =>
          if (ops j.succ).isEject then
            (dequeSeq ((ops 0).step init) (fun k => ops k.succ) j.castSucc).maxKey?
          else none:=by
    funext j
    simp only [Function.comp_apply]
    have hcs:j.succ.castSucc = j.castSucc.succ:=rfl
    rw [hcs,dequeSeq_succ_cons]
  rw [htail]
  have h0:dequeSeq init ops (0:Fin (m + 1)).castSucc = init:=rfl
  rw [h0]
  cases (if (ops 0).isEject then init.maxKey? else none) <;> rfl
private noncomputable def opInsSet:DequeOp ℝ → Finset ℝ
  | .push x => {x}
  | .inject x => {x}
  | _ => ∅
private noncomputable def everKeys {m:ℕ} (T0:BinaryTree ℝ) (opsR:Fin m → DequeOp ℝ) :
    Finset ℝ:=
  open Classical in
  keyFinset T0 ∪ Finset.univ.biUnion (fun i:Fin m =>
    match opsR i with
    | .push x => {x}
    | .inject x => {x}
    | _ => ∅)
private theorem everKeys_eq_biUnion {m:ℕ} (T0:BinaryTree ℝ) (opsR':Fin m → DequeOp ℝ) :
    everKeys T0 opsR' =
      (open Classical in keyFinset T0) ∪
        Finset.univ.biUnion (fun j:Fin m => opInsSet (opsR' j)):=rfl
private theorem everKeys_cons {m:ℕ} (T0:BinaryTree ℝ) (op0:DequeOp ℝ)
    (opsR':Fin m → DequeOp ℝ) :
    everKeys T0 (Fin.cons op0 opsR') =
      (open Classical in keyFinset T0) ∪ opInsSet op0 ∪
        Finset.univ.biUnion (fun j:Fin m => opInsSet (opsR' j)):=by
  classical
  rw [everKeys_eq_biUnion]
  ext x
  simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro (hx | ⟨i,hi⟩)
    · exact Or.inl (Or.inl hx)
    · refine Fin.cases ?_ ?_ i hi
      · intro h0
        exact Or.inl (Or.inr h0)
      · intro j hj
        exact Or.inr ⟨j,hj⟩
  · rintro ((hx | h0) | ⟨j,hj⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨0,h0⟩
    · exact Or.inr ⟨j.succ,hj⟩
private theorem everKeys_cons_push {m:ℕ} (T0:BinaryTree ℝ) (q:ℝ)
    (opsR':Fin m → DequeOp ℝ) :
    everKeys T0 (Fin.cons (.push q) opsR') = everKeys (SplayTree.push T0 q) opsR':=by
  classical
  rw [everKeys_cons,everKeys_eq_biUnion]
  ext x
  simp [SplayTree.push,keyFinset,opInsSet]
private theorem everKeys_cons_inject {m:ℕ} (T0:BinaryTree ℝ) (q:ℝ)
    (opsR':Fin m → DequeOp ℝ) :
    everKeys T0 (Fin.cons (.inject q) opsR') = everKeys (SplayTree.inject T0 q) opsR':=by
  classical
  rw [everKeys_cons,everKeys_eq_biUnion]
  ext x
  simp [SplayTree.inject,keyFinset,opInsSet]
private theorem everKeys_cons_pop {m:ℕ} (T0:BinaryTree ℝ) (x:ℝ)
    (opsR':Fin m → DequeOp ℝ)
    (hkeys:T0.toKeyList = x :: (SplayTree.pop T0).toKeyList) :
    everKeys T0 (Fin.cons .pop opsR') = insert x (everKeys (SplayTree.pop T0) opsR'):=by
  classical
  have hkf:keyFinset T0 = insert x (keyFinset (SplayTree.pop T0)):=by
    ext y
    simp only [mem_keyFinset_iff,mem_iff_mem_toKeyList,hkeys,List.mem_cons,Finset.mem_insert]
  rw [everKeys_cons,everKeys_eq_biUnion,hkf]
  ext y
  simp [opInsSet]
private theorem everKeys_cons_eject {m:ℕ} (T0:BinaryTree ℝ) (z:ℝ)
    (opsR':Fin m → DequeOp ℝ)
    (hkeys:T0.toKeyList = (SplayTree.eject T0).toKeyList ++ [z]) :
    everKeys T0 (Fin.cons .eject opsR') = insert z (everKeys (SplayTree.eject T0) opsR'):=by
  classical
  have hkf:keyFinset T0 = insert z (keyFinset (SplayTree.eject T0)):=by
    ext y
    simp only [mem_keyFinset_iff,mem_iff_mem_toKeyList,hkeys,List.mem_append,
      List.mem_singleton,Finset.mem_insert]
    tauto
  rw [everKeys_cons,everKeys_eq_biUnion,hkf]
  ext y
  simp [opInsSet]
private def labelRange (a:ℕ):BinaryTree Unit → BinaryTree ℕ
  | .nil => .nil
  | .node _ l r =>
    let k:=a + l.num_nodes
    .node k (labelRange a l) (labelRange (k + 1) r)
private theorem labelRange_shape (a:ℕ) (u:BinaryTree Unit) :
    (labelRange a u).map (fun _ => ()) = u:=by
  induction u generalizing a with
  | nil => rfl
  | node u0 l r ihl ihr =>
    cases u0
    simp [labelRange,BinaryTree.map,ihl,ihr]
private theorem labelRange_toKeyList (a:ℕ) (u:BinaryTree Unit) :
    (labelRange a u).toKeyList = List.range' a u.num_nodes:=by
  induction u generalizing a with
  | nil => rfl
  | node _ l r ihl ihr =>
    simp only [labelRange,toKeyList,ihl,ihr,num_nodes]
    have h1:List.range' a l.num_nodes ++ [a + l.num_nodes] =
        List.range' a (l.num_nodes + 1):=by
      have hr:=List.range'_append (s:=a) (m:=l.num_nodes) (n:=1) (step:=1)
      simpa only [Nat.one_mul,List.range'_one] using hr
    have h2:List.range' a (l.num_nodes + 1) ++ List.range' (a + l.num_nodes + 1) r.num_nodes =
        List.range' a (l.num_nodes + 1 + r.num_nodes):=by
      have hr:=List.range'_append (s:=a) (m:=l.num_nodes + 1)
        (n:=r.num_nodes) (step:=1)
      have ha:a + (l.num_nodes + 1) = a + l.num_nodes + 1:=by omega
      simpa only [Nat.one_mul,ha] using hr
    have h3:l.num_nodes + 1 + r.num_nodes = 1 + l.num_nodes + r.num_nodes:=by omega
    rw [h1,h2,h3]
private theorem range'_pairwise_lt (a n:ℕ):(List.range' a n).Pairwise (· < ·):=by
  induction n generalizing a with
  | zero => simp
  | succ k ih =>
    simp only [List.range'_succ,List.pairwise_cons]
    refine ⟨fun y hy => ?_,ih (a + 1)⟩
    rw [List.mem_range'] at hy
    rcases hy with ⟨i,_,rfl⟩
    omega
private theorem unit_map_eq_nil_iff {α:Type} (t:BinaryTree α) :
    t.map (fun _ => ()) = .nil ↔ t = .nil:=by
  cases t <;> simp [BinaryTree.map]
private theorem exists_nested_opsR {α:Type} [LinearOrder α] :
    ∀ (m:ℕ) (t0:BinaryTree α) (ops:Fin m → DequeOp α)
      (T0:BinaryTree ℝ) (L0 R0:ℝ),
      t0.IsBST →
      ValidDequeSeq t0 ops →
      T0.IsBST →
      T0.map (fun _ => ()) = t0.map (fun _ => ()) →
      L0 < R0 →
      (∀ u ∈ T0,L0 < u ∧ u < R0) →
      ∃ (opsR:Fin m → DequeOp ℝ) (Lm Rm:ℝ),
        Lm < Rm ∧
        L0 ≤ Lm ∧ Rm ≤ R0 ∧
        (∀ u ∈ everKeys T0 opsR,L0 < u ∧ u < R0) ∧
        (∀ i:Fin m,DequeOp.sameKind (ops i) (opsR i)) ∧
        ValidDequeSeq T0 opsR ∧
        (∀ t:Fin (m + 1),(dequeSeq T0 opsR t).IsBST) ∧
        (∀ t:Fin (m + 1),
          (dequeSeq T0 opsR t).map (fun _ => ()) = (dequeSeq t0 ops t).map (fun _ => ())) ∧
        dequeSequenceCost T0 opsR = dequeSequenceCost t0 ops ∧
        (∀ t:Fin (m + 1),
          (open Classical in keyFinset (dequeSeq T0 opsR t)) ⊆ everKeys T0 opsR) ∧
        (everKeys T0 opsR).card + (popCount ops + ejectCount ops) = t0.num_nodes + m ∧
        (open Classical in keyFinset (dequeSeq T0 opsR (Fin.last m))) =
          (everKeys T0 opsR).filter (fun u => Lm < u ∧ u < Rm) ∧
        ((popDeletedKeys T0 opsR).Pairwise (· < ·) ∧
          (popDeletedKeys T0 opsR).length = popCount ops ∧
          (open Classical in (popDeletedKeys T0 opsR).toFinset) =
            (everKeys T0 opsR).filter (· ≤ Lm)) ∧
        ((ejectDeletedKeys T0 opsR).Pairwise (· > ·) ∧
          (ejectDeletedKeys T0 opsR).length = ejectCount ops ∧
          (open Classical in (ejectDeletedKeys T0 opsR).toFinset) =
            (everKeys T0 opsR).filter (Rm ≤ ·))
  | 0,t0,ops,T0,L0,R0,_,_,hT0,hShape0,hLR0,hIn0 => by
    classical
    let opsR:Fin 0 → DequeOp ℝ:=Fin.elim0
    have hever0:everKeys T0 opsR = keyFinset T0:=by
      ext u
      simp [everKeys]
    have hnodes0:T0.num_nodes = t0.num_nodes:=by
      have h:=congrArg BinaryTree.num_nodes hShape0
      simpa only [map_num_nodes] using h
    refine ⟨opsR,L0,R0,hLR0,le_rfl,le_rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro u hu
      rw [hever0,mem_keyFinset_iff] at hu
      exact hIn0 u hu
    · intro i; exact i.elim0
    · intro i; exact i.elim0
    · intro t
      rcases Fin.eq_zero t with rfl
      exact hT0
    · intro t
      rcases Fin.eq_zero t with rfl
      exact hShape0
    · simp [dequeSequenceCost]
    · intro t
      rcases Fin.eq_zero t with rfl
      rw [hever0]
      exact Finset.Subset.refl _
    · rw [hever0,card_keyFinset_of_isBST T0 hT0,hnodes0]
      simp [popCount,ejectCount]
    · rw [hever0]
      ext u
      change u ∈ keyFinset T0 ↔ u ∈ (keyFinset T0).filter (fun u => L0 < u ∧ u < R0)
      rw [Finset.mem_filter]
      exact ⟨fun hu => ⟨hu,hIn0 u ((mem_keyFinset_iff T0 u).mp hu)⟩,fun h => h.1⟩
    · refine ⟨by simp [popDeletedKeys],by simp [popDeletedKeys,popCount],?_⟩
      rw [hever0]
      ext u
      simp only [popDeletedKeys,List.finRange_zero,List.filterMap_nil,List.toFinset_nil,
        Finset.notMem_empty,Finset.mem_filter,mem_keyFinset_iff,false_iff,not_and]
      intro hu hle
      exact not_lt_of_ge hle (hIn0 u hu).1
    · refine ⟨by simp [ejectDeletedKeys],by simp [ejectDeletedKeys,ejectCount],?_⟩
      rw [hever0]
      ext u
      simp only [ejectDeletedKeys,List.finRange_zero,List.filterMap_nil,List.toFinset_nil,
        Finset.notMem_empty,Finset.mem_filter,mem_keyFinset_iff,false_iff,not_and]
      intro hu hge
      exact not_lt_of_ge hge (hIn0 u hu).2
  | m + 1,t0,ops,T0,L0,R0,ht0,hValid,hT0,hShape0,hLR0,hIn0 => by
    classical
    obtain ⟨hv0,hValid'⟩:=(validDequeSeq_cons_iff t0 ops).mp hValid
    have hnodes0:T0.num_nodes = t0.num_nodes:=by
      have h:=congrArg BinaryTree.num_nodes hShape0
      simpa only [map_num_nodes] using h
    cases hop0:ops 0 with
    | push k_a =>
      rw [hop0] at hv0 hValid'
      have hv0':∀ y ∈ t0,k_a < y:=hv0
      have ht1:(SplayTree.push t0 k_a).IsBST:=isBST_push t0 k_a ht0 hv0'
      let q:ℝ:=match T0.minKey? with
        | none => (L0 + R0) / 2
        | some mn => (L0 + mn) / 2
      have hq_bounds:L0 < q ∧ q < R0 ∧ ∀ y ∈ T0,q < y:=by
        cases hmin:T0.minKey? with
        | none =>
          have hnil:T0 = .nil:=(minKey?_eq_none_iff T0).mp hmin
          dsimp only [q]; rw [hmin]; dsimp only
          refine ⟨by linarith,by linarith,fun y hy => ?_⟩
          rw [hnil] at hy; simp at hy
        | some mn =>
          have hmn_in:mn ∈ T0:=minKey?_mem T0 mn hmin
          have hmn_b:=hIn0 mn hmn_in
          have hmn_le:=minKey?_le_of_isBST T0 mn hT0 hmin
          dsimp only [q]; rw [hmin]; dsimp only
          refine ⟨by linarith,by linarith,fun y hy => ?_⟩
          have:=hmn_le y hy
          linarith
      let T1:=SplayTree.push T0 q
      have hT1:T1.IsBST:=isBST_push T0 q hT0 hq_bounds.2.2
      have hShape1:T1.map (fun _ => ()) = (SplayTree.push t0 k_a).map (fun _ => ()):=by
        simp [T1,SplayTree.push,BinaryTree.map,hShape0]
      have hIn1:∀ u ∈ T1,L0 < u ∧ u < R0:=by
        intro u hu
        simp only [T1,SplayTree.push,mem_node_iff,not_mem_nil,false_or] at hu
        rcases hu with rfl | hu'
        · exact ⟨hq_bounds.1,hq_bounds.2.1⟩
        · exact hIn0 u hu'
      obtain ⟨opsR',Lm,Rm,hLmRm,hL0Lm,hRmR0,hEverIn',hKind',hValidR',
          hBST',hShape',hCost',hActive',hCard',hSurv',hPop',hEj'⟩:=
        exists_nested_opsR m (SplayTree.push t0 k_a) (fun j => ops j.succ)
          T1 L0 R0 ht1 hValid' hT1 hShape1 hLR0 hIn1
      let opsR:Fin (m + 1) → DequeOp ℝ:=Fin.cons (.push q) opsR'
      have hever_eq:everKeys T0 opsR = everKeys T1 opsR':=everKeys_cons_push T0 q opsR'
      refine ⟨opsR,Lm,Rm,hLmRm,hL0Lm,hRmR0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [hever_eq]; exact hEverIn'
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [opsR,hop0,DequeOp.sameKind]
        · intro j; simpa [opsR] using hKind' j
      · rw [validDequeSeq_cons_iff]
        refine ⟨hq_bounds.2.2,?_⟩
        simpa [opsR,DequeOp.step,T1] using hValidR'
      · intro t
        refine Fin.cases ?_ ?_ t
        · exact hT0
        · intro j
          rw [dequeSeq_succ_cons]
          simpa [opsR,DequeOp.step,T1] using hBST' j
      · intro t
        refine Fin.cases ?_ ?_ t
        · exact hShape0
        · intro j
          rw [dequeSeq_succ_cons,dequeSeq_succ_cons,hop0]
          simpa [opsR,DequeOp.step,T1] using hShape' j
      · rw [dequeSequenceCost_cons,dequeSequenceCost_cons,hop0]
        simpa [opsR,DequeOp.cost,DequeOp.step,T1] using hCost'
      · intro t
        refine Fin.cases ?_ ?_ t
        · rw [hever_eq]
          intro u hu
          have hu1:u ∈ keyFinset T1:=by
            rw [mem_keyFinset_iff] at hu ⊢
            exact .right hu
          exact hActive' 0 hu1
        · intro j
          rw [hever_eq,dequeSeq_succ_cons]
          simpa [opsR,DequeOp.step,T1] using hActive' j
      · rw [hever_eq,popCount_cons,ejectCount_cons,hop0]
        simp only [DequeOp.isPop,DequeOp.isEject,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
        have hstep_nodes:(SplayTree.push t0 k_a).num_nodes = 1 + t0.num_nodes:=by
          simp [SplayTree.push,num_nodes]
        omega
      · have hlast:Fin.last (m + 1) = (Fin.last m).succ:=rfl
        rw [hever_eq,hlast,dequeSeq_succ_cons]
        simpa [opsR,DequeOp.step,T1] using hSurv'
      · have hp_eq:popDeletedKeys T0 opsR = popDeletedKeys T1 opsR':=by
          rw [popDeletedKeys_cons]
          simp [opsR,DequeOp.isPop,DequeOp.step,T1]
        have hpc_eq:popCount ops = popCount (fun j => ops j.succ):=by
          rw [popCount_cons,hop0]
          simp [DequeOp.isPop]
        rw [hp_eq,hpc_eq,hever_eq]
        exact hPop'
      · have he_eq:ejectDeletedKeys T0 opsR = ejectDeletedKeys T1 opsR':=by
          rw [ejectDeletedKeys_cons]
          simp [opsR,DequeOp.isEject,DequeOp.step,T1]
        have hec_eq:ejectCount ops = ejectCount (fun j => ops j.succ):=by
          rw [ejectCount_cons,hop0]
          simp [DequeOp.isEject]
        rw [he_eq,hec_eq,hever_eq]
        exact hEj'
    | inject k_a =>
      rw [hop0] at hv0 hValid'
      have hv0':∀ y ∈ t0,y < k_a:=hv0
      have ht1:(SplayTree.inject t0 k_a).IsBST:=isBST_inject t0 k_a ht0 hv0'
      let q:ℝ:=match T0.maxKey? with
        | none => (L0 + R0) / 2
        | some mx => (mx + R0) / 2
      have hq_bounds:L0 < q ∧ q < R0 ∧ ∀ y ∈ T0,y < q:=by
        cases hmax:T0.maxKey? with
        | none =>
          have hnil:T0 = .nil:=(maxKey?_eq_none_iff T0).mp hmax
          dsimp only [q]; rw [hmax]; dsimp only
          refine ⟨by linarith,by linarith,fun y hy => ?_⟩
          rw [hnil] at hy; simp at hy
        | some mx =>
          have hT0_ne:T0 ≠ .nil:=fun h => by simp [h,BinaryTree.maxKey?] at hmax
          obtain ⟨z,hz_max,hz_mem,hz_ge,_,_,_,_,_,_⟩:=eject_spec_poly T0 hT0 hT0_ne
          rw [hmax] at hz_max; rcases Option.some.inj hz_max with rfl
          have hmx_b:=hIn0 mx hz_mem
          dsimp only [q]; rw [hmax]; dsimp only
          refine ⟨by linarith,by linarith,fun y hy => ?_⟩
          have:=hz_ge y hy
          linarith
      let T1:=SplayTree.inject T0 q
      have hT1:T1.IsBST:=isBST_inject T0 q hT0 hq_bounds.2.2
      have hShape1:T1.map (fun _ => ()) = (SplayTree.inject t0 k_a).map (fun _ => ()):=by
        simp [T1,SplayTree.inject,BinaryTree.map,hShape0]
      have hIn1:∀ u ∈ T1,L0 < u ∧ u < R0:=by
        intro u hu
        simp only [T1,SplayTree.inject,mem_node_iff,not_mem_nil,or_false] at hu
        rcases hu with rfl | hu'
        · exact ⟨hq_bounds.1,hq_bounds.2.1⟩
        · exact hIn0 u hu'
      obtain ⟨opsR',Lm,Rm,hLmRm,hL0Lm,hRmR0,hEverIn',hKind',hValidR',
          hBST',hShape',hCost',hActive',hCard',hSurv',hPop',hEj'⟩:=
        exists_nested_opsR m (SplayTree.inject t0 k_a) (fun j => ops j.succ)
          T1 L0 R0 ht1 hValid' hT1 hShape1 hLR0 hIn1
      let opsR:Fin (m + 1) → DequeOp ℝ:=Fin.cons (.inject q) opsR'
      have hever_eq:everKeys T0 opsR = everKeys T1 opsR':=everKeys_cons_inject T0 q opsR'
      refine ⟨opsR,Lm,Rm,hLmRm,hL0Lm,hRmR0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [hever_eq]; exact hEverIn'
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [opsR,hop0,DequeOp.sameKind]
        · intro j; simpa [opsR] using hKind' j
      · rw [validDequeSeq_cons_iff]
        refine ⟨hq_bounds.2.2,?_⟩
        simpa [opsR,DequeOp.step,T1] using hValidR'
      · intro t
        refine Fin.cases ?_ ?_ t
        · exact hT0
        · intro j
          rw [dequeSeq_succ_cons]
          simpa [opsR,DequeOp.step,T1] using hBST' j
      · intro t
        refine Fin.cases ?_ ?_ t
        · exact hShape0
        · intro j
          rw [dequeSeq_succ_cons,dequeSeq_succ_cons,hop0]
          simpa [opsR,DequeOp.step,T1] using hShape' j
      · rw [dequeSequenceCost_cons,dequeSequenceCost_cons,hop0]
        simpa [opsR,DequeOp.cost,DequeOp.step,T1] using hCost'
      · intro t
        refine Fin.cases ?_ ?_ t
        · rw [hever_eq]
          intro u hu
          have hu1:u ∈ keyFinset T1:=by
            rw [mem_keyFinset_iff] at hu ⊢
            exact .left hu
          exact hActive' 0 hu1
        · intro j
          rw [hever_eq,dequeSeq_succ_cons]
          simpa [opsR,DequeOp.step,T1] using hActive' j
      · rw [hever_eq,popCount_cons,ejectCount_cons,hop0]
        simp only [DequeOp.isPop,DequeOp.isEject,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
        have hstep_nodes:(SplayTree.inject t0 k_a).num_nodes = 1 + t0.num_nodes:=by
          simp [SplayTree.inject,num_nodes]
        omega
      · have hlast:Fin.last (m + 1) = (Fin.last m).succ:=rfl
        rw [hever_eq,hlast,dequeSeq_succ_cons]
        simpa [opsR,DequeOp.step,T1] using hSurv'
      · have hp_eq:popDeletedKeys T0 opsR = popDeletedKeys T1 opsR':=by
          rw [popDeletedKeys_cons]
          simp [opsR,DequeOp.isPop,DequeOp.step,T1]
        have hpc_eq:popCount ops = popCount (fun j => ops j.succ):=by
          rw [popCount_cons,hop0]
          simp [DequeOp.isPop]
        rw [hp_eq,hpc_eq,hever_eq]
        exact hPop'
      · have he_eq:ejectDeletedKeys T0 opsR = ejectDeletedKeys T1 opsR':=by
          rw [ejectDeletedKeys_cons]
          simp [opsR,DequeOp.isEject,DequeOp.step,T1]
        have hec_eq:ejectCount ops = ejectCount (fun j => ops j.succ):=by
          rw [ejectCount_cons,hop0]
          simp [DequeOp.isEject]
        rw [he_eq,hec_eq,hever_eq]
        exact hEj'
    | pop =>
      rw [hop0] at hv0 hValid'
      have ht0_ne:t0 ≠ .nil:=hv0
      have hT0_ne:T0 ≠ .nil:=by
        intro h; apply ht0_ne
        rw [← unit_map_eq_nil_iff,← hShape0,h]; rfl
      obtain ⟨_,_,_,_,ht_pop_eq,ht_cost_eq,_,ht1,_,ht1_nodes⟩:=
        pop_spec_poly t0 ht0 ht0_ne
      obtain ⟨x,hx_min,hx_mem,_,hT_pop_eq,hT_cost_eq,hT_keys,hT1,hT1_gt,_⟩:=
        pop_spec_poly T0 hT0 hT0_ne
      have hx_b:=hIn0 x hx_mem
      let T1:=SplayTree.pop T0
      have hShape1:T1.map (fun _ => ()) = (SplayTree.pop t0).map (fun _ => ()):=by
        dsimp only [T1]
        rw [hT_pop_eq,ht_pop_eq,popPoly_map,popPoly_map,hShape0]
      have hIn1:∀ u ∈ T1,x < u ∧ u < R0:=by
        intro u hu
        have hu_in0:u ∈ T0:=by
          rw [mem_iff_mem_toKeyList,hT_keys,List.mem_cons]
          exact Or.inr (mem_iff_mem_toKeyList.mp hu)
        exact ⟨hT1_gt u hu,(hIn0 u hu_in0).2⟩
      obtain ⟨opsR',Lm,Rm,hLmRm,hxLm,hRmR0,hEverIn',hKind',hValidR',
          hBST',hShape',hCost',hActive',hCard',hSurv',hPop',hEj'⟩:=
        exists_nested_opsR m (SplayTree.pop t0) (fun j => ops j.succ)
          T1 x R0 ht1 hValid' hT1 hShape1 hx_b.2 hIn1
      let opsR:Fin (m + 1) → DequeOp ℝ:=Fin.cons .pop opsR'
      have hever_eq:everKeys T0 opsR = insert x (everKeys T1 opsR'):=
        everKeys_cons_pop T0 x opsR' hT_keys
      have hx_not_mem:x ∉ everKeys T1 opsR':=by
        intro hx_in
        exact lt_irrefl x (hEverIn' x hx_in).1
      refine ⟨opsR,Lm,Rm,hLmRm,le_trans (le_of_lt hx_b.1) hxLm,hRmR0,
        ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro u hu
        rw [hever_eq,Finset.mem_insert] at hu
        rcases hu with rfl | hu'
        · exact hx_b
        · exact ⟨lt_trans hx_b.1 (hEverIn' u hu').1,(hEverIn' u hu').2⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [opsR,hop0,DequeOp.sameKind]
        · intro j; simpa [opsR] using hKind' j
      · rw [validDequeSeq_cons_iff]
        refine ⟨hT0_ne,?_⟩
        simpa [opsR,DequeOp.step,T1] using hValidR'
      · intro t
        refine Fin.cases ?_ ?_ t
        · exact hT0
        · intro j
          rw [dequeSeq_succ_cons]
          simpa [opsR,DequeOp.step,T1] using hBST' j
      · intro t
        refine Fin.cases ?_ ?_ t
        · exact hShape0
        · intro j
          rw [dequeSeq_succ_cons,dequeSeq_succ_cons,hop0]
          simpa [opsR,DequeOp.step,T1] using hShape' j
      · rw [dequeSequenceCost_cons,dequeSequenceCost_cons,hop0]
        have hc0:popCost T0 = popCost t0:=by
          rw [hT_cost_eq,ht_cost_eq,hShape0]
        have htail_eq:dequeSequenceCost ((opsR 0).step T0) (fun j => opsR j.succ) =
            dequeSequenceCost (SplayTree.pop t0) (fun j => ops j.succ):=by
          simpa [opsR,DequeOp.step,T1] using hCost'
        simp only [opsR,Fin.cons_zero,DequeOp.cost] at htail_eq ⊢
        rw [hc0,htail_eq]
        rfl
      · intro t
        refine Fin.cases ?_ ?_ t
        · rw [hever_eq]
          intro u hu
          change u ∈ keyFinset T0 at hu
          rw [mem_keyFinset_iff,mem_iff_mem_toKeyList,hT_keys,List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (hActive' 0 ?_)
            change u ∈ keyFinset T1
            rw [mem_keyFinset_iff,mem_iff_mem_toKeyList]
            exact hu'
        · intro j
          rw [hever_eq,dequeSeq_succ_cons]
          intro u hu
          refine Finset.mem_insert_of_mem ?_
          simpa [opsR,DequeOp.step,T1] using hActive' j hu
      · rw [hever_eq,Finset.card_insert_of_notMem hx_not_mem,popCount_cons,ejectCount_cons,hop0]
        simp only [DequeOp.isPop,DequeOp.isEject,↓reduceIte,Bool.false_eq_true,Nat.zero_add]
        omega
      · have hlast:Fin.last (m + 1) = (Fin.last m).succ:=rfl
        rw [hever_eq,Finset.filter_insert]
        have hnot_mid:¬(Lm < x ∧ x < Rm):=fun h => not_lt_of_ge hxLm h.1
        simp only [hnot_mid,↓reduceIte]
        rw [hlast,dequeSeq_succ_cons]
        simpa [opsR,DequeOp.step,T1] using hSurv'
      · have hp_eq:popDeletedKeys T0 opsR = x :: popDeletedKeys T1 opsR':=by
          rw [popDeletedKeys_cons]
          simp [opsR,DequeOp.isPop,hx_min,DequeOp.step,T1]
        have hpc_eq:popCount ops = 1 + popCount (fun j => ops j.succ):=by
          rw [popCount_cons,hop0]
          simp [DequeOp.isPop]
        rw [hp_eq,hpc_eq,hever_eq,Finset.filter_insert]
        simp only [hxLm,↓reduceIte]
        refine ⟨List.pairwise_cons.mpr ⟨?_,hPop'.1⟩,?_,?_⟩
        · intro y hy
          have hy_in:y ∈ (popDeletedKeys T1 opsR').toFinset:=List.mem_toFinset.mpr hy
          rw [hPop'.2.2,Finset.mem_filter] at hy_in
          exact (hEverIn' y hy_in.1).1
        · rw [List.length_cons,hPop'.2.1]; omega
        · rw [List.toFinset_cons,hPop'.2.2]
      · have he_eq:ejectDeletedKeys T0 opsR = ejectDeletedKeys T1 opsR':=by
          rw [ejectDeletedKeys_cons]
          simp [opsR,DequeOp.isEject,DequeOp.step,T1]
        have hec_eq:ejectCount ops = ejectCount (fun j => ops j.succ):=by
          rw [ejectCount_cons,hop0]
          simp [DequeOp.isEject]
        rw [he_eq,hec_eq,hever_eq,Finset.filter_insert]
        have hnot_ge:¬(Rm ≤ x):=not_le_of_gt (lt_of_le_of_lt hxLm hLmRm)
        simp only [hnot_ge,↓reduceIte]
        exact hEj'
    | eject =>
      rw [hop0] at hv0 hValid'
      have ht0_ne:t0 ≠ .nil:=hv0
      have hT0_ne:T0 ≠ .nil:=by
        intro h; apply ht0_ne
        rw [← unit_map_eq_nil_iff,← hShape0,h]; rfl
      obtain ⟨_,_,_,_,ht_ej_eq,ht_cost_eq,_,ht1,_,ht1_nodes⟩:=
        eject_spec_poly t0 ht0 ht0_ne
      obtain ⟨z,hz_max,hz_mem,_,hT_ej_eq,hT_cost_eq,hT_keys,hT1,hT1_lt,_⟩:=
        eject_spec_poly T0 hT0 hT0_ne
      have hz_b:=hIn0 z hz_mem
      let T1:=SplayTree.eject T0
      have hShape1:T1.map (fun _ => ()) = (SplayTree.eject t0).map (fun _ => ()):=by
        dsimp only [T1]
        rw [hT_ej_eq,ht_ej_eq,ejectPoly_map,ejectPoly_map,hShape0]
      have hIn1:∀ u ∈ T1,L0 < u ∧ u < z:=by
        intro u hu
        have hu_in0:u ∈ T0:=by
          rw [mem_iff_mem_toKeyList,hT_keys,List.mem_append]
          exact Or.inl (mem_iff_mem_toKeyList.mp hu)
        exact ⟨(hIn0 u hu_in0).1,hT1_lt u hu⟩
      obtain ⟨opsR',Lm,Rm,hLmRm,hL0Lm,hRmz,hEverIn',hKind',hValidR',
          hBST',hShape',hCost',hActive',hCard',hSurv',hPop',hEj'⟩:=
        exists_nested_opsR m (SplayTree.eject t0) (fun j => ops j.succ)
          T1 L0 z ht1 hValid' hT1 hShape1 hz_b.1 hIn1
      let opsR:Fin (m + 1) → DequeOp ℝ:=Fin.cons .eject opsR'
      have hever_eq:everKeys T0 opsR = insert z (everKeys T1 opsR'):=
        everKeys_cons_eject T0 z opsR' hT_keys
      have hz_not_mem:z ∉ everKeys T1 opsR':=by
        intro hz_in
        exact lt_irrefl z (hEverIn' z hz_in).2
      refine ⟨opsR,Lm,Rm,hLmRm,hL0Lm,le_trans hRmz (le_of_lt hz_b.2),
        ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro u hu
        rw [hever_eq,Finset.mem_insert] at hu
        rcases hu with rfl | hu'
        · exact hz_b
        · exact ⟨(hEverIn' u hu').1,lt_trans (hEverIn' u hu').2 hz_b.2⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [opsR,hop0,DequeOp.sameKind]
        · intro j; simpa [opsR] using hKind' j
      · rw [validDequeSeq_cons_iff]
        refine ⟨hT0_ne,?_⟩
        simpa [opsR,DequeOp.step,T1] using hValidR'
      · intro t
        refine Fin.cases ?_ ?_ t
        · exact hT0
        · intro j
          rw [dequeSeq_succ_cons]
          simpa [opsR,DequeOp.step,T1] using hBST' j
      · intro t
        refine Fin.cases ?_ ?_ t
        · exact hShape0
        · intro j
          rw [dequeSeq_succ_cons,dequeSeq_succ_cons,hop0]
          simpa [opsR,DequeOp.step,T1] using hShape' j
      · rw [dequeSequenceCost_cons,dequeSequenceCost_cons,hop0]
        have hc0:ejectCost T0 = ejectCost t0:=by
          rw [hT_cost_eq,ht_cost_eq,hShape0]
        have htail_eq:dequeSequenceCost ((opsR 0).step T0) (fun j => opsR j.succ) =
            dequeSequenceCost (SplayTree.eject t0) (fun j => ops j.succ):=by
          simpa [opsR,DequeOp.step,T1] using hCost'
        simp only [opsR,Fin.cons_zero,DequeOp.cost] at htail_eq ⊢
        rw [hc0,htail_eq]
        rfl
      · intro t
        refine Fin.cases ?_ ?_ t
        · rw [hever_eq]
          intro u hu
          change u ∈ keyFinset T0 at hu
          rw [mem_keyFinset_iff,mem_iff_mem_toKeyList,hT_keys,List.mem_append,
            List.mem_singleton] at hu
          rcases hu with hu' | rfl
          · refine Finset.mem_insert_of_mem (hActive' 0 ?_)
            change u ∈ keyFinset T1
            rw [mem_keyFinset_iff,mem_iff_mem_toKeyList]
            exact hu'
          · exact Finset.mem_insert_self _ _
        · intro j
          rw [hever_eq,dequeSeq_succ_cons]
          intro u hu
          refine Finset.mem_insert_of_mem ?_
          simpa [opsR,DequeOp.step,T1] using hActive' j hu
      · rw [hever_eq,Finset.card_insert_of_notMem hz_not_mem,popCount_cons,ejectCount_cons,hop0]
        simp only [DequeOp.isPop,DequeOp.isEject,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
        omega
      · have hlast:Fin.last (m + 1) = (Fin.last m).succ:=rfl
        rw [hever_eq,Finset.filter_insert]
        have hnot_mid:¬(Lm < z ∧ z < Rm):=fun h => not_lt_of_ge hRmz h.2
        simp only [hnot_mid,↓reduceIte]
        rw [hlast,dequeSeq_succ_cons]
        simpa [opsR,DequeOp.step,T1] using hSurv'
      · have hp_eq:popDeletedKeys T0 opsR = popDeletedKeys T1 opsR':=by
          rw [popDeletedKeys_cons]
          simp [opsR,DequeOp.isPop,DequeOp.step,T1]
        have hpc_eq:popCount ops = popCount (fun j => ops j.succ):=by
          rw [popCount_cons,hop0]
          simp [DequeOp.isPop]
        rw [hp_eq,hpc_eq,hever_eq,Finset.filter_insert]
        have hnot_le:¬(z ≤ Lm):=not_le_of_gt (lt_of_lt_of_le hLmRm hRmz)
        simp only [hnot_le,↓reduceIte]
        exact hPop'
      · have he_eq:ejectDeletedKeys T0 opsR = z :: ejectDeletedKeys T1 opsR':=by
          rw [ejectDeletedKeys_cons]
          simp [opsR,DequeOp.isEject,hz_max,DequeOp.step,T1]
        have hec_eq:ejectCount ops = 1 + ejectCount (fun j => ops j.succ):=by
          rw [ejectCount_cons,hop0]
          simp [DequeOp.isEject]
        rw [he_eq,hec_eq,hever_eq,Finset.filter_insert]
        simp only [hRmz,↓reduceIte]
        refine ⟨List.pairwise_cons.mpr ⟨?_,hEj'.1⟩,?_,?_⟩
        · intro y hy
          have hy_in:y ∈ (ejectDeletedKeys T1 opsR').toFinset:=List.mem_toFinset.mpr hy
          rw [hEj'.2.2,Finset.mem_filter] at hy_in
          exact (hEverIn' y hy_in.1).2
        · rw [List.length_cons,hEj'.2.1]; omega
        · rw [List.toFinset_cons,hEj'.2.2]
theorem lem_3_3_nested_keys {α:Type} [LinearOrder α] {m:ℕ}
    (init:BST α) (ops:Fin m → DequeOp α) (hValid:ValidDequeSeq init.tree ops) :
    ∃ asn:ThreeWayKeyAssignment init ops,
      asn.VL.card = popCount ops ∧
      asn.VM.card + 2 * (popCount ops + ejectCount ops) = init.tree.num_nodes + m ∧
      asn.VR.card = ejectCount ops ∧
      asn.everPresentKeys = asn.VL ∪ asn.VM ∪ asn.VR ∧
      (∀ x ∈ asn.VL,∀ y ∈ asn.VM,x < y) ∧
      (∀ y ∈ asn.VM,∀ z ∈ asn.VR,y < z):=by
  classical
  let u0:=init.tree.map (fun _ => ())
  let T0:BinaryTree ℝ:=(labelRange 1 u0).map (fun k:ℕ => (k:ℝ))
  let L0:ℝ:=0
  let R0:ℝ:=(init.tree.num_nodes:ℝ) + 1
  have hT0_bst:T0.IsBST:=by
    rw [IsBST_iff_toKeyList_sorted,toKeyList_map,labelRange_toKeyList,List.pairwise_map]
    exact (range'_pairwise_lt 1 u0.num_nodes).imp (fun {a b} hab => Nat.cast_lt.mpr hab)
  have hT0_shape:T0.map (fun _ => ()) = init.tree.map (fun _ => ()):=by
    dsimp only [T0]
    rw [map_map]
    exact labelRange_shape 1 u0
  have hLR0:L0 < R0:=by
    dsimp only [L0,R0]
    positivity
  have hIn0:∀ u ∈ T0,L0 < u ∧ u < R0:=by
    intro u hu
    dsimp only [T0] at hu
    rw [mem_map_iff] at hu
    rcases hu with ⟨k,hk,rfl⟩
    rw [mem_iff_mem_toKeyList,labelRange_toKeyList,map_num_nodes,List.mem_range'] at hk
    rcases hk with ⟨i,hi,rfl⟩
    simp only [Nat.one_mul]
    dsimp only [L0,R0]
    constructor
    · exact_mod_cast (by omega:0 < 1 + i)
    · exact_mod_cast (by omega:1 + i < init.tree.num_nodes + 1)
  obtain ⟨opsR,Lm,Rm,hLmRm,_,_,_,hKind,hValidR,
      hBST,hShape,hCost,hActive,hCard,hSurv,hPop,hEj⟩:=
    exists_nested_opsR m init.tree ops T0 L0 R0 init.hBST hValid hT0_bst hT0_shape hLR0 hIn0
  let asn:ThreeWayKeyAssignment init ops:=
    { T0:=T0
      opsR:=opsR
      Lm:=Lm
      Rm:=Rm
      hLmRm:=hLmRm
      hKind:=hKind
      hValidR:=hValidR
      hBST:=hBST
      hShape:=hShape
      hCost:=hCost
      hActiveSub:=hActive
      hEverCard:=hCard
      hSurviving:=hSurv
      hPopOrder:=hPop
      hEjectOrder:=hEj }
  have hVL_card:asn.VL.card = popCount ops:=by
    have hnodup:(popDeletedKeys T0 opsR).Nodup:=hPop.1.imp ne_of_lt
    have hc:(popDeletedKeys T0 opsR).toFinset.card = (popDeletedKeys T0 opsR).length:=
      List.toFinset_card_of_nodup hnodup
    change ((everKeys T0 opsR).filter (· ≤ Lm)).card = popCount ops
    rw [← hPop.2.2,hc,hPop.2.1]
  have hVR_card:asn.VR.card = ejectCount ops:=by
    have hnodup:(ejectDeletedKeys T0 opsR).Nodup:=hEj.1.imp (fun h => ne_of_gt h)
    have hc:(ejectDeletedKeys T0 opsR).toFinset.card = (ejectDeletedKeys T0 opsR).length:=
      List.toFinset_card_of_nodup hnodup
    change ((everKeys T0 opsR).filter (Rm ≤ ·)).card = ejectCount ops
    rw [← hEj.2.2,hc,hEj.2.1]
  have hVL_lt_VM:∀ x ∈ asn.VL,∀ y ∈ asn.VM,x < y:=by
    intro x hx y hy
    simp only [ThreeWayKeyAssignment.VL,ThreeWayKeyAssignment.VM,Finset.mem_filter] at hx hy
    exact lt_of_le_of_lt hx.2 hy.2.1
  have hVM_lt_VR:∀ y ∈ asn.VM,∀ z ∈ asn.VR,y < z:=by
    intro y hy z hz
    simp only [ThreeWayKeyAssignment.VM,ThreeWayKeyAssignment.VR,Finset.mem_filter] at hy hz
    exact lt_of_lt_of_le hy.2.2 hz.2
  have hunion:asn.everPresentKeys = asn.VL ∪ asn.VM ∪ asn.VR:=by
    ext x
    simp only [ThreeWayKeyAssignment.VL,ThreeWayKeyAssignment.VM,ThreeWayKeyAssignment.VR,
      Finset.mem_union,Finset.mem_filter]
    constructor
    · intro hx
      by_cases h1:x ≤ asn.Lm
      · exact Or.inl (Or.inl ⟨hx,h1⟩)
      · by_cases h2:asn.Rm ≤ x
        · exact Or.inr ⟨hx,h2⟩
        · exact Or.inl (Or.inr ⟨hx,lt_of_not_ge h1,lt_of_not_ge h2⟩)
    · rintro ((⟨hx,_⟩ | ⟨hx,_⟩) | ⟨hx,_⟩) <;> exact hx
  have hdisj1:Disjoint asn.VL asn.VM:=by
    rw [Finset.disjoint_left]
    intro x hxL hxM
    exact lt_irrefl x (hVL_lt_VM x hxL x hxM)
  have hdisj2:Disjoint (asn.VL ∪ asn.VM) asn.VR:=by
    rw [Finset.disjoint_left]
    intro x hxLM hxR
    rw [Finset.mem_union] at hxLM
    rcases hxLM with hxL | hxM
    · simp only [ThreeWayKeyAssignment.VL,ThreeWayKeyAssignment.VR,
        Finset.mem_filter] at hxL hxR
      exact not_lt_of_ge (le_trans hxR.2 hxL.2) asn.hLmRm
    · exact lt_irrefl x (hVM_lt_VR x hxM x hxR)
  have hsum_cards:asn.everPresentKeys.card = asn.VL.card + asn.VM.card + asn.VR.card:=by
    rw [hunion,Finset.card_union_of_disjoint hdisj2,Finset.card_union_of_disjoint hdisj1]
  have hVM_card:asn.VM.card + 2 * (popCount ops + ejectCount ops) = init.tree.num_nodes + m:=by
    have hc:asn.everPresentKeys.card + (popCount ops + ejectCount ops) =
        init.tree.num_nodes + m:=asn.hEverCard
    omega
  exact ⟨asn,hVL_card,hVM_card,hVR_card,hunion,hVL_lt_VM,hVM_lt_VR⟩
abbrev Ty_lem_3_1:Prop:=
  ∀ {α:Type} [LinearOrder α] (t:BinaryTree α) (S:Set α),
    t.IsBST → IsLCAClosed t S →
    ((restrictTree t S).IsBST ∧ ∀ v:α,v ∈ restrictTree t S ↔ v ∈ t ∧ v ∈ S) ∧
    (∀ x y:α,IsSingleRotEdge t x y →
      let t':=rotateEdge t x y
      IsLCAClosed t' S →
        (x ∈ S ∧ y ∈ S →
          IsSingleRotEdge (restrictTree t S) x y ∧
            restrictTree t' S = rotateEdge (restrictTree t S) x y) ∧
        (¬ (x ∈ S ∧ y ∈ S) → restrictTree t' S = restrictTree t S)) ∧
    (t ≠ .nil →
      (let tMin:=spliceMin t
       IsLCAClosed tMin S ∧
         ∀ xMin:α,t.minKey? = some xMin →
           (xMin ∈ S →
             (restrictTree t S).minKey? = some xMin ∧
               restrictTree tMin S = spliceMin (restrictTree t S)) ∧
           (xMin ∉ S → restrictTree tMin S = restrictTree t S)) ∧
      (let tMax:=spliceMax t
       IsLCAClosed tMax S ∧
         ∀ xMax:α,t.maxKey? = some xMax →
           (xMax ∈ S →
             (restrictTree t S).maxKey? = some xMax ∧
               restrictTree tMax S = spliceMax (restrictTree t S)) ∧
           (xMax ∉ S → restrictTree tMax S = restrictTree t S)))
abbrev Ty_lem_3_2:Prop:=
  ∀ {α:Type} [LinearOrder α] (t:BinaryTree α),
    t.IsBST → t ≠ .nil →
    (let k:=(leftSpine t).length - 1
     let r:=k / 2
     (leftSpine t).length = k + 1 ∧
       (k = 2 * r ∨ k = 2 * r + 1) ∧
       (popCascadePairs t).length = r ∧
       popCost t = (k:ℝ) ∧
       SplayTree.pop t = popCascade t) ∧
    (let k':=(rightSpineBottomUp t).length - 1
     let r':=k' / 2
     (rightSpineBottomUp t).length = k' + 1 ∧
       (k' = 2 * r' ∨ k' = 2 * r' + 1) ∧
       (ejectCascadePairs t).length = r' ∧
       ejectCost t = (k':ℝ) ∧
       SplayTree.eject t = ejectCascade t)
private def OrdConvex {α:Type} [LinearOrder α] (S:Set α):Prop:=
  ∀ ⦃a b c:α⦄,a ≤ b → b ≤ c → a ∈ S → c ∈ S → b ∈ S
private theorem ordConvex_Iic (L:ℝ):OrdConvex {x:ℝ | x ≤ L}:=
  fun _ _ _ _ hbc _ hc => le_trans hbc hc
private theorem ordConvex_Ioo (L R:ℝ):OrdConvex {x:ℝ | L < x ∧ x < R}:=
  fun _ _ _ hab hbc ha hc => ⟨lt_of_lt_of_le ha.1 hab,lt_of_le_of_lt hbc hc.2⟩
private theorem ordConvex_Ici (R:ℝ):OrdConvex {x:ℝ | R ≤ x}:=
  fun _ _ _ hab _ ha _ => le_trans ha hab
private theorem lcaBST_between {α:Type} [LinearOrder α] (t:BinaryTree α) (x y z:α)
    (h:lcaBST t x y = some z):(x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x):=by
  induction t with
  | nil => simp [lcaBST] at h
  | node k l r ihl ihr =>
    simp only [lcaBST] at h
    by_cases h1:x < k ∧ y < k
    · simp only [h1,and_self,↓reduceIte] at h
      exact ihl h
    · simp only [h1,↓reduceIte] at h
      by_cases h2:k < x ∧ k < y
      · simp only [h2,and_self,↓reduceIte] at h
        exact ihr h
      · simp only [h2,↓reduceIte,Option.some.injEq] at h
        subst h
        rcases le_or_gt x k with hxk | hkx
        · rcases le_or_gt k y with hky | hyk
          · exact Or.inl ⟨hxk,hky⟩
          · rcases eq_or_lt_of_le hxk with rfl | hxlt
            · exact Or.inr ⟨le_of_lt hyk,le_rfl⟩
            · exact absurd ⟨hxlt,hyk⟩ h1
        · rcases le_or_gt y k with hyk | hky
          · exact Or.inr ⟨hyk,le_of_lt hkx⟩
          · exact absurd ⟨hkx,hky⟩ h2
private theorem isLCAClosed_of_ordConvex {α:Type} [LinearOrder α] {S:Set α}
    (hS:OrdConvex S) (t:BinaryTree α):IsLCAClosed t S:=by
  intro x _ y _ hxS hyS z hz
  rcases lcaBST_between t x y z hz with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact hS h1 h2 hxS hyS
  · exact hS h1 h2 hyS hxS
private theorem restrictTree_eq_nil_of_disjoint {α:Type} (t:BinaryTree α) (S:Set α)
    (h:∀ x ∈ t,x ∉ S):restrictTree t S = .nil:=by
  classical
  induction t with
  | nil => rfl
  | node u A B ihA ihB =>
    have hu:u ∉ S:=h u .here
    have hA:∀ x ∈ A,x ∉ S:=fun x hx => h x (.left hx)
    have hB:∀ x ∈ B,x ∉ S:=fun x hx => h x (.right hx)
    have hnoB:¬∃ b ∈ B,b ∈ S:=fun ⟨b,hb,hbS⟩ => hB b hb hbS
    simp only [restrictTree,hu,hnoB,↓reduceIte]
    exact ihA hA
private theorem restrictTree_push {α:Type} (t:BinaryTree α) (q:α) (S:Set α) :
    restrictTree (SplayTree.push t q) S =
      (open Classical in if q ∈ S then .node q .nil (restrictTree t S) else restrictTree t S):=by
  classical
  simp only [SplayTree.push,restrictTree]
  by_cases hq:q ∈ S
  · simp [hq]
  · simp only [hq,↓reduceIte]
    by_cases hB:∃ b ∈ t,b ∈ S
    · simp [hB]
    · simp only [hB,↓reduceIte]
      symm
      exact restrictTree_eq_nil_of_disjoint t S (fun b hb hbS => hB ⟨b,hb,hbS⟩)
private theorem restrictTree_inject {α:Type} (t:BinaryTree α) (q:α) (S:Set α) :
    restrictTree (SplayTree.inject t q) S =
      (open Classical in if q ∈ S then .node q (restrictTree t S) .nil else restrictTree t S):=by
  classical
  simp only [SplayTree.inject,restrictTree]
  by_cases hq:q ∈ S
  · simp [hq]
  · simp [hq]
private theorem mem_leftSpine_mem {α:Type} {t:BinaryTree α} {x:α}
    (h:x ∈ leftSpine t):x ∈ t:=by
  induction t with
  | nil => simp [leftSpine] at h
  | node k l r ihl _ =>
    simp only [leftSpine,List.mem_append,List.mem_singleton] at h
    rcases h with hl | rfl
    · exact .left (ihl hl)
    · exact .here
private theorem mem_rightSpine_mem {α:Type} {t:BinaryTree α} {x:α}
    (h:x ∈ rightSpine t):x ∈ t:=by
  induction t with
  | nil => simp [rightSpine] at h
  | node k l r _ ihr =>
    simp only [rightSpine,List.mem_cons] at h
    rcases h with rfl | hr
    · exact .here
    · exact .right (ihr hr)
private theorem leftSpine_eq_nil_iff {α:Type} (t:BinaryTree α) :
    leftSpine t = [] ↔ t = .nil:=by
  cases t <;> simp [leftSpine]
private theorem rightSpine_eq_nil_iff {α:Type} (t:BinaryTree α) :
    rightSpine t = [] ↔ t = .nil:=by
  cases t <;> simp [rightSpine]
private theorem leftSpine_length_le_num_nodes {α:Type} (t:BinaryTree α) :
    (leftSpine t).length ≤ t.num_nodes:=by
  induction t with
  | nil => simp [leftSpine]
  | node _ l r ihl _ =>
    simp only [leftSpine,List.length_append,List.length_singleton,num_nodes]
    omega
private theorem rightSpine_length_le_num_nodes {α:Type} (t:BinaryTree α) :
    (rightSpine t).length ≤ t.num_nodes:=by
  induction t with
  | nil => simp [rightSpine]
  | node _ l r _ ihr =>
    simp only [rightSpine,List.length_cons,num_nodes]
    omega
private theorem leftSpine_sorted {α:Type} [LinearOrder α] (t:BinaryTree α) (ht:t.IsBST) :
    (leftSpine t).Pairwise (· < ·):=by
  induction t with
  | nil => simp [leftSpine]
  | node k l r ihl _ =>
    simp only [leftSpine,List.pairwise_append,List.pairwise_singleton]
    refine ⟨ihl (IsBST_left_of_IsBST ht),trivial,fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy; subst y
    exact lt_of_IsBST_left l k r ht (mem_leftSpine_mem hx)
private theorem tail_append_of_ne_nil {α:Type} {xs ys:List α} (h:xs ≠ []) :
    (xs ++ ys).tail = xs.tail ++ ys:=by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl
private theorem snoc_inj {α:Type} {xs ys:List α} {a b:α}
    (h:xs ++ [a] = ys ++ [b]):xs = ys ∧ a = b:=by
  obtain ⟨h1,h2⟩:=List.append_inj' h rfl
  exact ⟨h1,List.singleton_inj.mp h2⟩
private theorem toKeyList_spliceMin {α:Type} (t:BinaryTree α) :
    (spliceMin t).toKeyList = t.toKeyList.tail:=by
  induction t with
  | nil => rfl
  | node k l r ihl _ =>
    rcases l with _ | ⟨lk,ll,lr⟩
    · simp [spliceMin,toKeyList]
    · have hl_ne:(ll △[lk] lr).toKeyList ≠ []:=by simp [toKeyList]
      have hsp:spliceMin ((ll △[lk] lr) △[k] r) = (spliceMin (ll △[lk] lr)) △[k] r:=rfl
      rw [hsp,toKeyList_node,toKeyList_node,ihl]
      rw [List.append_assoc,List.append_assoc,tail_append_of_ne_nil hl_ne]
private theorem isBST_spliceMin {α:Type} [LinearOrder α] (t:BinaryTree α) (ht:t.IsBST) :
    (spliceMin t).IsBST:=by
  rw [IsBST_iff_toKeyList_sorted] at ht ⊢
  rw [toKeyList_spliceMin]
  cases htkl:t.toKeyList with
  | nil => simp
  | cons a as =>
    rw [htkl] at ht
    exact (List.pairwise_cons.mp ht).2
private theorem leftSpine_spliceMin_suffix {α:Type} (t:BinaryTree α) :
    ∃ pre:List α,leftSpine (spliceMin t) = pre ++ (leftSpine t).tail:=by
  induction t with
  | nil => exact ⟨[],rfl⟩
  | node k l r ihl _ =>
    rcases l with _ | ⟨lk,ll,lr⟩
    · exact ⟨leftSpine r,by simp [spliceMin,leftSpine]⟩
    · rcases ihl with ⟨pre,hpre⟩
      have hl_ne:leftSpine ll ++ [lk] ≠ []:=by simp
      refine ⟨pre,?_⟩
      have hsp:spliceMin ((ll △[lk] lr) △[k] r) = (spliceMin (ll △[lk] lr)) △[k] r:=rfl
      rw [hsp]
      simp only [leftSpine,hpre]
      rw [tail_append_of_ne_nil hl_ne,List.append_assoc]
private theorem rightSpine_spliceMin_of_two {α:Type} (t:BinaryTree α)
    (h:2 ≤ (leftSpine t).length) :
    rightSpine (spliceMin t) = rightSpine t:=by
  rcases t with _ | ⟨k,_ | ⟨lk,ll,lr⟩,r⟩
  · simp [leftSpine] at h
  · simp [leftSpine] at h
  · rfl
private theorem leftSpine_restrictTree_suffix {α:Type} [LinearOrder α]
    (t:BinaryTree α) (S:Set α) (ht:t.IsBST) (hS:OrdConvex S) :
    ∃ pre:List α,
      leftSpine (restrictTree t S) =
        pre ++ (open Classical in (leftSpine t).filter (fun x => decide (x ∈ S))):=by
  classical
  induction t with
  | nil => exact ⟨[],by simp [restrictTree,leftSpine]⟩
  | node u A B ihA _ =>
    have hA_bst:=IsBST_left_of_IsBST ht
    rcases ihA hA_bst with ⟨preA,hpreA⟩
    by_cases hu:u ∈ S
    · refine ⟨preA,?_⟩
      simp [restrictTree,hu,leftSpine,hpreA,List.filter_append]
    · by_cases hB:∃ b ∈ B,b ∈ S
      · refine ⟨leftSpine (restrictTree B S),?_⟩
        have hA_disj:∀ a ∈ A,a ∉ S:=by
          intro a ha haS
          rcases hB with ⟨b,hb,hbS⟩
          have hau:a ≤ u:=le_of_lt (lt_of_IsBST_left A u B ht ha)
          have hub:u ≤ b:=le_of_lt (gt_of_IsBST_right A u B ht hb)
          exact hu (hS hau hub haS hbS)
        have hfiltA:(leftSpine A).filter (fun x => decide (x ∈ S)) = []:=by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp [hA_disj x (mem_leftSpine_mem hx)]
        simp [restrictTree,hu,hB,leftSpine,List.filter_append,hfiltA]
      · refine ⟨preA,?_⟩
        simp [restrictTree,hu,hB,leftSpine,List.filter_append,hpreA]
private theorem restrictTree_eq_self_of_all {α:Type} (t:BinaryTree α) (S:Set α)
    (h:∀ x ∈ t,x ∈ S):restrictTree t S = t:=by
  classical
  induction t with
  | nil => rfl
  | node u A B ihA ihB =>
    have hu:u ∈ S:=h u .here
    have hA:=ihA (fun x hx => h x (.left hx))
    have hB:=ihB (fun x hx => h x (.right hx))
    simp [restrictTree,hu,hA,hB]
private theorem leftSpine_restrictTree_Iic (t:BinaryTree ℝ) (L:ℝ) (ht:t.IsBST) :
    leftSpine (restrictTree t {x:ℝ | x ≤ L}) =
      (open Classical in (leftSpine t).filter (fun x => decide (x ≤ L))):=by
  classical
  induction t with
  | nil => simp [restrictTree,leftSpine]
  | node u A B ihA _ =>
    have hA_bst:=IsBST_left_of_IsBST ht
    by_cases hu:u ≤ L
    · have huS:u ∈ ({x:ℝ | x ≤ L}:Set ℝ):=hu
      have hA_all:∀ a ∈ A,a ≤ L:=
        fun a ha => le_trans (le_of_lt (lt_of_IsBST_left A u B ht ha)) hu
      have hA_eq:restrictTree A {x:ℝ | x ≤ L} = A:=
        restrictTree_eq_self_of_all A {x:ℝ | x ≤ L} hA_all
      have hfiltA:(leftSpine A).filter (fun x => decide (x ≤ L)) = leftSpine A:=by
        rw [List.filter_eq_self]
        intro x hx
        exact decide_eq_true (hA_all x (mem_leftSpine_mem hx))
      simp only [restrictTree,huS,↓reduceIte,leftSpine,hA_eq,List.filter_append,hfiltA]
      simp [hu]
    · have huS:u ∉ ({x:ℝ | x ≤ L}:Set ℝ):=hu
      have hnoB:¬∃ b ∈ B,b ∈ ({x:ℝ | x ≤ L}:Set ℝ):=by
        rintro ⟨b,hb,hbL⟩
        exact hu (le_trans (le_of_lt (gt_of_IsBST_right A u B ht hb)) hbL)
      simp only [restrictTree,huS,hnoB,↓reduceIte,leftSpine,List.filter_append,ihA hA_bst]
      simp [hu]
private theorem rotateRightEdge_on_leftSpine {α:Type} [LinearOrder α]
    (B:BinaryTree α) (pre:List α) (x y:α) (rest:List α)
    (hB:B.IsBST) (hLS:leftSpine B = pre ++ (x :: y :: rest)) :
    x < y ∧
    IsSingleRotEdge B x y ∧
    rotateEdge B x y = rotateRightEdge B x y ∧
    (rotateRightEdge B x y).toKeyList = B.toKeyList ∧
    (rotateRightEdge B x y).IsBST ∧
    leftSpine (rotateRightEdge B x y) = (pre ++ [x]) ++ rest ∧
    rightSpine (rotateRightEdge B x y) =
      if rest = [] then x :: rightSpine B else rightSpine B:=by
  have hsorted:(leftSpine B).Pairwise (· < ·):=leftSpine_sorted B hB
  have hxy:x < y:=by
    rw [hLS,List.pairwise_append] at hsorted
    exact (List.pairwise_cons.mp hsorted.2.1).1 y List.mem_cons_self
  suffices hmain :
      IsRightRotEdge B x y ∧
      (rotateRightEdge B x y).toKeyList = B.toKeyList ∧
      leftSpine (rotateRightEdge B x y) = (pre ++ [x]) ++ rest ∧
      rightSpine (rotateRightEdge B x y) =
        if rest = [] then x :: rightSpine B else rightSpine B by
    rcases hmain with ⟨hrr,htkl,hls',hrs'⟩
    have hbst':(rotateRightEdge B x y).IsBST:=by
      rw [IsBST_iff_toKeyList_sorted,htkl,← IsBST_iff_toKeyList_sorted]
      exact hB
    have hre:rotateEdge B x y = rotateRightEdge B x y:=by
      simp [rotateEdge,hxy]
    exact ⟨hxy,Or.inl ⟨hxy,hrr⟩,hre,htkl,hbst',hls',hrs'⟩
  induction B generalizing pre rest with
  | nil =>
    simp [leftSpine] at hLS
  | node k l r ihl _ =>
    have hl_bst:=IsBST_left_of_IsBST hB
    rcases List.eq_nil_or_concat rest with rfl | ⟨mid,last,hrest_eq⟩
    · have hl_eq:leftSpine l ++ [k] = (pre ++ [x]) ++ [y]:=by
        simpa [leftSpine,List.append_assoc] using hLS
      obtain ⟨hl_pre,hk_eq⟩:=snoc_inj hl_eq
      subst hk_eq
      rcases l with _ | ⟨lk,ll,lr⟩
      · simp [leftSpine] at hl_pre
      · simp only [leftSpine] at hl_pre
        obtain ⟨hll_pre,hlk_eq⟩:=snoc_inj hl_pre
        subst hlk_eq
        have hrot_eq:rotateRightEdge ((ll △[lk] lr) △[k] r) lk k = ll △[lk] (lr △[k] r):=by
          simp [rotateRightEdge]
        refine ⟨?_,?_,?_,?_⟩
        · refine ⟨ll,lr,r,.here,?_⟩
          simp [subtreeAtKey]
        · rw [hrot_eq]
          simp [toKeyList,List.append_assoc]
        · rw [hrot_eq]
          simp [leftSpine,hll_pre]
        · rw [hrot_eq]
          simp [rightSpine]
    · subst hrest_eq
      have hmid_ne:mid ++ [last] ≠ []:=by simp
      have hl_eq:leftSpine l ++ [k] = (pre ++ (x :: y :: mid)) ++ [last]:=by
        simpa [leftSpine,List.append_assoc] using hLS
      obtain ⟨hl_pre,hk_eq⟩:=snoc_inj hl_eq
      subst hk_eq
      have hy_in_l:y ∈ l:=mem_leftSpine_mem (by rw [hl_pre]; simp)
      have hy_lt_k:y < k:=lt_of_IsBST_left l k r hB hy_in_l
      have hl_sorted:(leftSpine l).Pairwise (· < ·):=leftSpine_sorted l hl_bst
      obtain ⟨⟨A,B_sub,C,hy_mem,hsub⟩,htkl_l,hls_l,_⟩:=ihl pre mid hl_bst hl_pre hl_sorted
      have hrot_eq:rotateRightEdge (l △[k] r) x y = (rotateRightEdge l x y) △[k] r:=by
        simp [rotateRightEdge,hy_lt_k]
      refine ⟨?_,?_,?_,?_⟩
      · refine ⟨A,B_sub,C,.left hy_mem,?_⟩
        simpa [subtreeAtKey,hy_lt_k] using hsub
      · rw [hrot_eq]
        simp [toKeyList,htkl_l]
      · rw [hrot_eq]
        simp [leftSpine,hls_l,List.append_assoc]
      · rw [hrot_eq]
        simp [rightSpine]
private theorem mem_of_mem_adjacentPairs {α:Type} {xs:List α} {p:α × α}
    (hp:p ∈ adjacentPairs xs):p.1 ∈ xs ∧ p.2 ∈ xs:=by
  induction xs using List.twoStepInduction with
  | nil => simp [adjacentPairs] at hp
  | singleton a => simp [adjacentPairs] at hp
  | cons_cons a b rest ih _ =>
    simp only [adjacentPairs,List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨by simp,by simp⟩
    · rcases ih hp' with ⟨h1,h2⟩
      exact ⟨by simp [h1],by simp [h2]⟩
private theorem lt_of_mem_adjacentPairs {α:Type} [LinearOrder α] {xs:List α} {p:α × α}
    (hsorted:xs.Pairwise (· < ·)) (hp:p ∈ adjacentPairs xs):p.1 < p.2:=by
  induction xs using List.twoStepInduction with
  | nil => simp [adjacentPairs] at hp
  | singleton a => simp [adjacentPairs] at hp
  | cons_cons a b rest ih _ =>
    rw [List.pairwise_cons,List.pairwise_cons] at hsorted
    simp only [adjacentPairs,List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hsorted.1 b List.mem_cons_self
    · exact ih hsorted.2.2 hp'
private theorem fold_adjacentPairs_restrict
    (h_3_1:Ty_lem_3_1)
    (S:Set ℝ) (hS:OrdConvex S)
    (xs:List ℝ) :
    ∀ (T:BinaryTree ℝ) (preT preB:List ℝ),
      T.IsBST →
      leftSpine T = preT ++ xs →
      leftSpine (restrictTree T S) =
        preB ++ (open Classical in xs.filter (fun x => decide (x ∈ S))) →
      let T_end:=(adjacentPairs xs).foldl (fun acc p => rotateRightEdge acc p.1 p.2) T
      let pairsS:=(open Classical in (adjacentPairs xs).filter
        (fun p => decide (p.1 ∈ S ∧ p.2 ∈ S)))
      let B0:=restrictTree T S
      let B_end:=pairsS.foldl (fun acc p => rotateRightEdge acc p.1 p.2) B0
      T_end.IsBST ∧
      restrictTree T_end S = B_end ∧
      (leftSpine B_end).length + pairsS.length = (leftSpine B0).length ∧
      (rightSpine B_end).length ≤ (rightSpine B0).length + (if pairsS = [] then 0 else 1) ∧
      (∀ p ∈ pairsS,p.1 ∈ leftSpine B0 ∧ p.2 ∈ leftSpine B0 ∧ p.1 < p.2):=by
  classical
  induction xs using List.twoStepInduction with
  | nil =>
    intro T preT preB hT _ _
    simp [adjacentPairs,hT]
  | singleton a =>
    intro T preT preB hT _ _
    simp [adjacentPairs,hT]
  | cons_cons x y xs' ih _ =>
    intro T preT preB hT hLST hLSB
    have hsortedT:(leftSpine T).Pairwise (· < ·):=leftSpine_sorted T hT
    have hsorted_xs:(x :: y :: xs').Pairwise (· < ·):=by
      rw [hLST,List.pairwise_append] at hsortedT
      exact hsortedT.2.1
    have hB0_bst:(restrictTree T S).IsBST:=
      (h_3_1 T S hT (isLCAClosed_of_ordConvex hS T)).1.1
    have hpairs_props:∀ p ∈ (adjacentPairs (x :: y :: xs')).filter
        (fun p => decide (p.1 ∈ S ∧ p.2 ∈ S)),
        p.1 ∈ leftSpine (restrictTree T S) ∧
        p.2 ∈ leftSpine (restrictTree T S) ∧ p.1 < p.2:=by
      intro p hp
      rw [List.mem_filter] at hp
      rcases hp with ⟨hp_adj,hp_S⟩
      simp only [decide_eq_true_eq] at hp_S
      rcases mem_of_mem_adjacentPairs hp_adj with ⟨hp1_xs,hp2_xs⟩
      have hp1_f:p.1 ∈ (x :: y :: xs').filter (fun u => decide (u ∈ S)):=
        List.mem_filter.mpr ⟨hp1_xs,decide_eq_true hp_S.1⟩
      have hp2_f:p.2 ∈ (x :: y :: xs').filter (fun u => decide (u ∈ S)):=
        List.mem_filter.mpr ⟨hp2_xs,decide_eq_true hp_S.2⟩
      rw [hLSB]
      exact ⟨List.mem_append_right preB hp1_f,List.mem_append_right preB hp2_f,
        lt_of_mem_adjacentPairs hsorted_xs hp_adj⟩
    obtain ⟨hxy,hrotT,hreT,_,hT1_bst,hLST1,_⟩:=
      rotateRightEdge_on_leftSpine T preT x y xs' hT hLST
    let T1:=rotateRightEdge T x y
    have h31_rot:=(h_3_1 T S hT (isLCAClosed_of_ordConvex hS T)).2.1 x y hrotT
      (by rw [hreT]; exact isLCAClosed_of_ordConvex hS T1)
    rw [hreT] at h31_rot
    by_cases hxS:x ∈ S
    · by_cases hyS:y ∈ S
      ·
        have hboth:x ∈ S ∧ y ∈ S:=⟨hxS,hyS⟩
        have hLSB_xy:leftSpine (restrictTree T S) =
            preB ++ (x :: y :: xs'.filter (fun u => decide (u ∈ S))):=by
          simpa [hxS,hyS] using hLSB
        obtain ⟨_,_,hreB,_,_,hLSB1,hRSB1⟩:=
          rotateRightEdge_on_leftSpine (restrictTree T S) preB x y
            (xs'.filter (fun u => decide (u ∈ S))) hB0_bst hLSB_xy
        have hRT1_eq:restrictTree T1 S = rotateRightEdge (restrictTree T S) x y:=by
          rw [(h31_rot.1 hboth).2,hreB]
        have hLSB1':leftSpine (restrictTree T1 S) =
            (preB ++ [x]) ++ xs'.filter (fun u => decide (u ∈ S)):=by
          rw [hRT1_eq]; exact hLSB1
        obtain ⟨hTend_bst,hRTend,hLS_len',hRS_len',_⟩:=
          ih T1 (preT ++ [x]) (preB ++ [x]) hT1_bst hLST1 hLSB1'
        have hLSB0_B1:(leftSpine (restrictTree T1 S)).length + 1 =
            (leftSpine (restrictTree T S)).length:=by
          rw [hLSB1',hLSB_xy]
          simp [List.length_append]
          omega
        refine ⟨hTend_bst,?_,?_,?_,hpairs_props⟩
        · simpa [adjacentPairs,hxS,hyS,T1,hRT1_eq] using hRTend
        · dsimp only [adjacentPairs]
          simp only [List.filter_cons,hxS,hyS,and_self,decide_true,↓reduceIte,
            List.length_cons,List.foldl_cons]
          rw [← hRT1_eq]
          omega
        · dsimp only [adjacentPairs]
          simp only [List.filter_cons,hxS,hyS,and_self,decide_true,↓reduceIte,
            List.foldl_cons,reduceCtorEq]
          rw [← hRT1_eq]
          by_cases hfilt_nil:xs'.filter (fun u => decide (u ∈ S)) = []
          · have hpairs'_nil :
                (adjacentPairs xs').filter (fun p => decide (p.1 ∈ S ∧ p.2 ∈ S)) = []:=by
              rw [List.filter_eq_nil_iff]
              intro p hp
              simp only [decide_eq_true_eq,not_and]
              intro hp1S _
              have hp1_xs':=(mem_of_mem_adjacentPairs hp).1
              have hp1_in:p.1 ∈ xs'.filter (fun u => decide (u ∈ S)):=
                List.mem_filter.mpr ⟨hp1_xs',decide_eq_true hp1S⟩
              rw [hfilt_nil] at hp1_in
              simp at hp1_in
            rw [hpairs'_nil,List.foldl_nil,hRT1_eq,hRSB1]
            simp [hfilt_nil]
          · have hRSB1_eq:rightSpine (restrictTree T1 S) = rightSpine (restrictTree T S):=by
              rw [hRT1_eq,hRSB1]
              simp [hfilt_nil]
            have:=hRS_len'
            rw [hRSB1_eq] at this
            split at this <;> omega
      ·
        have hnboth:¬(x ∈ S ∧ y ∈ S):=fun h => hyS h.2
        have hRT1_eq:restrictTree T1 S = restrictTree T S:=h31_rot.2 hnboth
        have hfilt_nil:xs'.filter (fun u => decide (u ∈ S)) = []:=by
          rw [List.filter_eq_nil_iff]
          intro z hz
          simp only [decide_eq_true_eq]
          intro hzS
          rw [List.pairwise_cons,List.pairwise_cons] at hsorted_xs
          have hyz:y < z:=hsorted_xs.2.1 z hz
          exact hyS (hS (le_of_lt hxy) (le_of_lt hyz) hxS hzS)
        have hLSB1:leftSpine (restrictTree T1 S) =
            (preB ++ [x]) ++ xs'.filter (fun u => decide (u ∈ S)):=by
          rw [hRT1_eq,hLSB]
          simp [hxS,hyS,hfilt_nil]
        obtain ⟨hTend_bst,hRTend,hLS_len',hRS_len',_⟩:=
          ih T1 (preT ++ [x]) (preB ++ [x]) hT1_bst hLST1 hLSB1
        refine ⟨hTend_bst,?_,?_,?_,hpairs_props⟩
        · simpa [adjacentPairs,hxS,hyS,T1,hRT1_eq] using hRTend
        · simpa [adjacentPairs,hxS,hyS,T1,hRT1_eq] using hLS_len'
        · simpa [adjacentPairs,hxS,hyS,T1,hRT1_eq] using hRS_len'
    ·
      have hnboth:¬(x ∈ S ∧ y ∈ S):=fun h => hxS h.1
      have hRT1_eq:restrictTree T1 S = restrictTree T S:=h31_rot.2 hnboth
      by_cases hyS:y ∈ S
      · have hLSB1:leftSpine (restrictTree T1 S) =
            (preB ++ [y]) ++ xs'.filter (fun u => decide (u ∈ S)):=by
          rw [hRT1_eq,hLSB]
          simp [hxS,hyS,List.append_assoc]
        obtain ⟨hTend_bst,hRTend,hLS_len',hRS_len',_⟩:=
          ih T1 (preT ++ [x]) (preB ++ [y]) hT1_bst hLST1 hLSB1
        refine ⟨hTend_bst,?_,?_,?_,hpairs_props⟩
        · simpa [adjacentPairs,hxS,hyS,T1,hRT1_eq] using hRTend
        · simpa [adjacentPairs,hxS,hyS,T1,hRT1_eq] using hLS_len'
        · simpa [adjacentPairs,hxS,hyS,T1,hRT1_eq] using hRS_len'
      · have hLSB1:leftSpine (restrictTree T1 S) =
            preB ++ xs'.filter (fun u => decide (u ∈ S)):=by
          rw [hRT1_eq,hLSB]
          simp [hxS,hyS]
        obtain ⟨hTend_bst,hRTend,hLS_len',hRS_len',_⟩:=
          ih T1 (preT ++ [x]) preB hT1_bst hLST1 hLSB1
        refine ⟨hTend_bst,?_,?_,?_,hpairs_props⟩
        · simpa [adjacentPairs,hxS,hyS,T1,hRT1_eq] using hRTend
        · simpa [adjacentPairs,hxS,hyS,T1,hRT1_eq] using hLS_len'
        · simpa [adjacentPairs,hxS,hyS,T1,hRT1_eq] using hRS_len'
private noncomputable def zoneCode (Lm Rm x:ℝ):ℕ:=
  open Classical in
  if x ≤ Lm then 0 else if x < Rm then 1 else 2
private theorem zoneCode_le_two (Lm Rm x:ℝ):zoneCode Lm Rm x ≤ 2:=by
  classical
  unfold zoneCode
  split_ifs <;> omega
private theorem zoneCode_mono {Lm Rm x y:ℝ} (_hLmRm:Lm < Rm) (hxy:x ≤ y) :
    zoneCode Lm Rm x ≤ zoneCode Lm Rm y:=by
  classical
  unfold zoneCode
  split_ifs <;> linarith
private theorem straddle_bound_aux {Lm Rm:ℝ} (hLmRm:Lm < Rm) :
    ∀ (xs:List ℝ) (b:ℕ),
      xs.Pairwise (· < ·) →
      (∀ x ∈ xs,b ≤ zoneCode Lm Rm x) →
      (adjacentPairs xs).length ≤
        (open Classical in
          ((adjacentPairs xs).filter (fun p => decide (p.1 ≤ Lm ∧ p.2 ≤ Lm))).length +
          ((adjacentPairs xs).filter
            (fun p => decide ((Lm < p.1 ∧ p.1 < Rm) ∧ (Lm < p.2 ∧ p.2 < Rm)))).length +
          ((adjacentPairs xs).filter (fun p => decide (Rm ≤ p.1 ∧ Rm ≤ p.2))).length) +
        (2 - b):=by
  classical
  intro xs
  induction xs using List.twoStepInduction with
  | nil => intro b _ _; simp [adjacentPairs]
  | singleton a => intro b _ _; simp [adjacentPairs]
  | cons_cons x y xs' ih _ =>
    intro b hsorted hb
    rw [List.pairwise_cons,List.pairwise_cons] at hsorted
    have hxy:x < y:=hsorted.1 y List.mem_cons_self
    have hbx:b ≤ zoneCode Lm Rm x:=hb x List.mem_cons_self
    have hxy_z:zoneCode Lm Rm x ≤ zoneCode Lm Rm y:=zoneCode_mono hLmRm (le_of_lt hxy)
    have hy2:zoneCode Lm Rm y ≤ 2:=zoneCode_le_two Lm Rm y
    have hb':∀ z ∈ xs',zoneCode Lm Rm y ≤ zoneCode Lm Rm z:=
      fun z hz => zoneCode_mono hLmRm (le_of_lt (hsorted.2.1 z hz))
    have hrec:=ih (zoneCode Lm Rm y) hsorted.2.2 hb'
    dsimp only [adjacentPairs]
    simp only [List.length_cons,List.filter_cons]
    by_cases hsame:zoneCode Lm Rm x = zoneCode Lm Rm y
    · rcases hzx:zoneCode Lm Rm x with _ | _ | _ | k
      · have hxL:x ≤ Lm:=by
          unfold zoneCode at hzx; split_ifs at hzx with h1; exact h1
        have hyL:y ≤ Lm:=by
          have hzy:zoneCode Lm Rm y = 0:=by omega
          unfold zoneCode at hzy; split_ifs at hzy with h1; exact h1
        have hnotM:¬((Lm < x ∧ x < Rm) ∧ (Lm < y ∧ y < Rm)):=
          fun h => not_lt_of_ge hxL h.1.1
        have hnotR:¬(Rm ≤ x ∧ Rm ≤ y):=
          fun h => not_lt_of_ge (le_trans h.1 hxL) hLmRm
        simp only [hxL,hyL,and_self,hnotM,hnotR,decide_true,decide_false,
          Bool.false_eq_true,↓reduceIte,List.length_cons]
        omega
      · have hxM:Lm < x ∧ x < Rm:=by
          unfold zoneCode at hzx
          split_ifs at hzx with h1 h2 <;> first | exact ⟨lt_of_not_ge h1,h2⟩ | omega
        have hyM:Lm < y ∧ y < Rm:=by
          have hzy:zoneCode Lm Rm y = 1:=by omega
          unfold zoneCode at hzy
          split_ifs at hzy with h1 h2 <;> first | exact ⟨lt_of_not_ge h1,h2⟩ | omega
        have hnotL:¬(x ≤ Lm ∧ y ≤ Lm):=fun h => not_lt_of_ge h.1 hxM.1
        have hnotR:¬(Rm ≤ x ∧ Rm ≤ y):=fun h => not_lt_of_ge h.1 hxM.2
        simp only [hxM,hyM,and_self,hnotL,hnotR,decide_true,decide_false,
          Bool.false_eq_true,↓reduceIte,List.length_cons]
        omega
      · have hxR:Rm ≤ x:=by
          unfold zoneCode at hzx
          split_ifs at hzx with h1 h2 <;> first | exact le_of_not_gt h2 | omega
        have hyR:Rm ≤ y:=le_trans hxR (le_of_lt hxy)
        have hnotL:¬(x ≤ Lm ∧ y ≤ Lm):=
          fun h => not_lt_of_ge (le_trans hxR h.1) hLmRm
        have hnotM:¬((Lm < x ∧ x < Rm) ∧ (Lm < y ∧ y < Rm)):=
          fun h => not_lt_of_ge hxR h.1.2
        simp only [hxR,hyR,and_self,hnotL,hnotM,decide_true,decide_false,
          Bool.false_eq_true,↓reduceIte,List.length_cons]
        omega
      · have:=zoneCode_le_two Lm Rm x
        omega
    · have hnotL:¬(x ≤ Lm ∧ y ≤ Lm):=by
        rintro ⟨hxL,hyL⟩
        apply hsame
        unfold zoneCode
        simp [hxL,hyL]
      have hnotM:¬((Lm < x ∧ x < Rm) ∧ (Lm < y ∧ y < Rm)):=by
        rintro ⟨⟨hx1,hx2⟩,⟨hy1,hy2'⟩⟩
        apply hsame
        have hnx:¬(x ≤ Lm):=not_le_of_gt hx1
        have hny:¬(y ≤ Lm):=not_le_of_gt hy1
        unfold zoneCode
        simp [hnx,hx2,hny,hy2']
      have hnotR:¬(Rm ≤ x ∧ Rm ≤ y):=by
        rintro ⟨hxR,hyR⟩
        apply hsame
        have hnx1:¬(x ≤ Lm):=not_le_of_gt (lt_of_lt_of_le hLmRm hxR)
        have hnx2:¬(x < Rm):=not_lt_of_ge hxR
        have hny1:¬(y ≤ Lm):=not_le_of_gt (lt_of_lt_of_le hLmRm hyR)
        have hny2:¬(y < Rm):=not_lt_of_ge hyR
        unfold zoneCode
        simp [hnx1,hnx2,hny1,hny2]
      simp only [hnotL,hnotM,hnotR,decide_false,Bool.false_eq_true,↓reduceIte]
      omega
private def negMirror (t:BinaryTree ℝ):BinaryTree ℝ:=
  (t.map (- ·)).mirror
private theorem negMirror_involutive (t:BinaryTree ℝ) :
    negMirror (negMirror t) = t:=by
  unfold negMirror
  rw [mirror_map,mirror_mirror,map_map]
  have hcomp:((- ·:ℝ → ℝ) ∘ (- ·)) = fun x => x:=by
    funext x; exact neg_neg x
  rw [hcomp,map_id']
private theorem negMirror_eq_nil_iff (t:BinaryTree ℝ) :
    negMirror t = .nil ↔ t = .nil:=by
  cases t <;> simp [negMirror,BinaryTree.map]
private theorem negMirror_isBST (t:BinaryTree ℝ) (ht:t.IsBST) :
    (negMirror t).IsBST:=by
  rw [IsBST_iff_toKeyList_sorted] at ht ⊢
  unfold negMirror
  rw [toKeyList_mirror,toKeyList_map,List.pairwise_reverse,List.pairwise_map]
  exact ht.imp (fun {a b} hab => neg_lt_neg hab)
private theorem leftSpine_negMirror (t:BinaryTree ℝ) :
    leftSpine (negMirror t) = (rightSpineBottomUp t).map (- ·):=by
  induction t with
  | nil => rfl
  | node k l r _ ihr =>
    simp only [negMirror,BinaryTree.map,mirror,leftSpine,rightSpineBottomUp,rightSpine,
      List.reverse_cons,List.map_append,List.map_singleton]
    congr 1
private theorem rightSpine_negMirror (t:BinaryTree ℝ) :
    rightSpine (negMirror t) = (leftSpine t).reverse.map (- ·):=by
  induction t with
  | nil => rfl
  | node k l r ihl _ =>
    simp only [negMirror,BinaryTree.map,mirror,rightSpine,leftSpine,
      List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons]
    congr 1
private theorem minKey?_negMirror (t:BinaryTree ℝ) :
    (negMirror t).minKey? = t.maxKey?.map (- ·):=by
  induction t with
  | nil => rfl
  | node k l r _ ihr =>
    have hn:negMirror (l △[k] r) = (negMirror r) △[-k] (negMirror l):=rfl
    rw [hn]
    simp only [BinaryTree.minKey?,BinaryTree.maxKey?,ihr]
    cases r.maxKey? <;> rfl
private theorem spliceMin_negMirror (t:BinaryTree ℝ) :
    spliceMin (negMirror t) = negMirror (spliceMax t):=by
  induction t with
  | nil => rfl
  | node k l r _ ihr =>
    rcases r with _ | ⟨rk,rl,rr⟩
    · rfl
    · have hr_eq:negMirror (rl △[rk] rr) = (negMirror rr) △[-rk] (negMirror rl):=rfl
      change spliceMin ((negMirror (rl △[rk] rr)) △[-k] (negMirror l)) =
        (negMirror (spliceMax (rl △[rk] rr))) △[-k] (negMirror l)
      rw [← ihr,hr_eq]
      rfl
private theorem rotateRightEdge_negMirror (t:BinaryTree ℝ) (x p:ℝ) :
    rotateRightEdge (negMirror t) (-x) (-p) = negMirror (rotateLeftEdge t x p):=by
  induction t with
  | nil => rfl
  | node k l r ihl ihr =>
    change rotateRightEdge ((negMirror r) △[-k] (negMirror l)) (-x) (-p) =
      negMirror (rotateLeftEdge (l △[k] r) x p)
    by_cases hpk:p < k
    · have hnp:-k < -p:=neg_lt_neg hpk
      have hnot:¬(-p < -k):=not_lt_of_gt hnp
      simp only [rotateRightEdge,rotateLeftEdge,hpk,hnp,hnot,↓reduceIte]
      change (negMirror r) △[-k] (rotateRightEdge (negMirror l) (-x) (-p)) =
        (negMirror r) △[-k] (negMirror (rotateLeftEdge l x p))
      rw [ihl]
    · by_cases hkp:k < p
      · have hnp:-p < -k:=neg_lt_neg hkp
        simp only [rotateRightEdge,rotateLeftEdge,hpk,hkp,hnp,↓reduceIte]
        change (rotateRightEdge (negMirror r) (-x) (-p)) △[-k] (negMirror l) =
          (negMirror (rotateLeftEdge r x p)) △[-k] (negMirror l)
        rw [ihr]
      · have hp_eq:p = k:=le_antisymm (not_lt.mp hkp) (not_lt.mp hpk)
        subst hp_eq
        simp only [rotateRightEdge,rotateLeftEdge,lt_irrefl,↓reduceIte]
        rcases r with _ | ⟨rx,rb,rc⟩
        · rfl
        · change (if -rx = -x then (negMirror rc) △[-rx] ((negMirror rb) △[-p] (negMirror l))
            else ((negMirror rc) △[-rx] (negMirror rb)) △[-p] (negMirror l)) =
            negMirror (if rx = x then (l △[p] rb) △[rx] rc else l △[p] (rb △[rx] rc))
          by_cases hrx:rx = x
          · subst hrx; simp [negMirror,BinaryTree.map,mirror]
          · have hnrx:-rx ≠ -x:=fun h => hrx (neg_inj.mp h)
            simp [hrx,hnrx,negMirror,BinaryTree.map,mirror]
private theorem adjacentPairs_map {α β:Type} (f:α → β) (xs:List α) :
    adjacentPairs (xs.map f) = (adjacentPairs xs).map (fun p => (f p.1,f p.2)):=by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b rest ih _ =>
    simp [adjacentPairs,ih]
private theorem popCascadePairs_negMirror (t:BinaryTree ℝ) :
    popCascadePairs (negMirror t) = (ejectCascadePairs t).map (fun p => (-p.1,-p.2)):=by
  unfold popCascadePairs ejectCascadePairs
  rw [leftSpine_negMirror,← List.map_tail,adjacentPairs_map]
private theorem popCascade_negMirror (t:BinaryTree ℝ) :
    popCascade (negMirror t) = negMirror (ejectCascade t):=by
  unfold popCascade ejectCascade
  rw [popCascadePairs_negMirror,spliceMin_negMirror,List.foldl_map]
  suffices h:∀ (ps:List (ℝ × ℝ)) (acc:BinaryTree ℝ),
      ps.foldl (fun a p => rotateRightEdge a (-p.1) (-p.2)) (negMirror acc) =
        negMirror (ps.foldl (fun a p => rotateLeftEdge a p.1 p.2) acc) from
    h (ejectCascadePairs t) (spliceMax t)
  intro ps
  induction ps with
  | nil => intro acc; rfl
  | cons p rest ih =>
    intro acc
    simp only [List.foldl_cons,rotateRightEdge_negMirror]
    exact ih (rotateLeftEdge acc p.1 p.2)
private theorem mem_negMirror_iff (t:BinaryTree ℝ) (y:ℝ) :
    y ∈ negMirror t ↔ -y ∈ t:=by
  unfold negMirror
  rw [mem_mirror_iff,mem_map_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩; simpa using hx
  · intro h; exact ⟨-y,h,neg_neg y⟩
private theorem restrictTree_negMirror (t:BinaryTree ℝ) (S:Set ℝ)
    (ht:t.IsBST) (hS:OrdConvex S) :
    restrictTree (negMirror t) {y:ℝ | -y ∈ S} = negMirror (restrictTree t S):=by
  classical
  induction t with
  | nil => rfl
  | node u A B ihA ihB =>
    have hA_bst:=IsBST_left_of_IsBST ht
    have hB_bst:=IsBST_right_of_IsBST ht
    change restrictTree ((negMirror B) △[-u] (negMirror A)) {y:ℝ | -y ∈ S} =
      negMirror (restrictTree (u |> fun u => A △[u] B) S)
    by_cases hu:u ∈ S
    · have hnu:-u ∈ ({y:ℝ | -y ∈ S}:Set ℝ):=by simp [hu]
      simp only [restrictTree,hu,hnu,↓reduceIte]
      rw [ihB hB_bst,ihA hA_bst]
      rfl
    · have hnu:-u ∉ ({y:ℝ | -y ∈ S}:Set ℝ):=by simp [hu]
      have hexA_iff:(∃ y ∈ negMirror A,y ∈ ({y:ℝ | -y ∈ S}:Set ℝ)) ↔ ∃ a ∈ A,a ∈ S:=by
        constructor
        · rintro ⟨y,hy,hyS⟩
          exact ⟨-y,(mem_negMirror_iff A y).mp hy,hyS⟩
        · rintro ⟨a,ha,haS⟩
          exact ⟨-a,(mem_negMirror_iff A (-a)).mpr (by simpa using ha),by simpa using haS⟩
      by_cases hB:∃ b ∈ B,b ∈ S
      · have hnoA:¬∃ a ∈ A,a ∈ S:=by
          rintro ⟨a,ha,haS⟩
          rcases hB with ⟨b,hb,hbS⟩
          have hau:a ≤ u:=le_of_lt (lt_of_IsBST_left A u B ht ha)
          have hub:u ≤ b:=le_of_lt (gt_of_IsBST_right A u B ht hb)
          exact hu (hS hau hub haS hbS)
        have hnoA':¬∃ y ∈ negMirror A,y ∈ ({y:ℝ | -y ∈ S}:Set ℝ):=
          mt hexA_iff.mp hnoA
        simp only [restrictTree,hu,hnu,hB,hnoA',↓reduceIte]
        exact ihB hB_bst
      · by_cases hA:∃ a ∈ A,a ∈ S
        · have hA':∃ y ∈ negMirror A,y ∈ ({y:ℝ | -y ∈ S}:Set ℝ):=hexA_iff.mpr hA
          simp only [restrictTree,hu,hnu,hB,hA',↓reduceIte]
          exact ihA hA_bst
        · have hnoA':¬∃ y ∈ negMirror A,y ∈ ({y:ℝ | -y ∈ S}:Set ℝ):=
            mt hexA_iff.mp hA
          simp only [restrictTree,hu,hnu,hB,hnoA',↓reduceIte]
          rw [ihB hB_bst,restrictTree_eq_nil_of_disjoint B S (fun b hb hbS => hB ⟨b,hb,hbS⟩),
            restrictTree_eq_nil_of_disjoint A S (fun a ha haS => hA ⟨a,ha,haS⟩)]
private noncomputable def spinePot (Lm Rm:ℝ) (T:BinaryTree ℝ):ℕ:=
  let U:=restrictTree T {x:ℝ | x ≤ Lm}
  let M:=restrictTree T {x:ℝ | Lm < x ∧ x < Rm}
  let W:=restrictTree T {x:ℝ | Rm ≤ x}
  (leftSpine M).length + (rightSpine M).length + (rightSpine U).length + (leftSpine W).length
private theorem pop_step_accounting
    (h_3_1:Ty_lem_3_1) (h_3_2:Ty_lem_3_2)
    {Lm Rm:ℝ} (hLmRm:Lm < Rm)
    (T:BinaryTree ℝ) (hT:T.IsBST) (hne:T ≠ .nil)
    (hminL:∀ xMin:ℝ,T.minKey? = some xMin → xMin ≤ Lm) :
    let T':=SplayTree.pop T
    let U:=restrictTree T {x:ℝ | x ≤ Lm}
    let U':=restrictTree T' {x:ℝ | x ≤ Lm}
    let W:=restrictTree T {x:ℝ | Rm ≤ x}
    let W':=restrictTree T' {x:ℝ | Rm ≤ x}
    let pairsL:=(open Classical in
      (popCascadePairs T).filter (fun p => decide (p.1 ≤ Lm ∧ p.2 ≤ Lm)))
    let pairsR:=(open Classical in
      (popCascadePairs T).filter (fun p => decide (Rm ≤ p.1 ∧ Rm ≤ p.2)))
    popCost T + 2 * (spinePot Lm Rm T':ℝ) ≤
      2 * (pairsL.length:ℝ) + 2 * (spinePot Lm Rm T:ℝ) + 9 ∧
    U ≠ .nil ∧
    (rightSpine U').length ≤ (rightSpine U).length + 1 ∧
    (leftSpine W').length + pairsR.length = (leftSpine W).length ∧
    (∀ p ∈ pairsR,p.1 ∈ leftSpine W ∧ p.2 ∈ leftSpine W ∧ p.1 < p.2) ∧
    W' = pairsR.foldl (fun acc p => rotateRightEdge acc p.1 p.2) W:=by
  classical
  obtain ⟨xMin,hxMin,hxMin_mem,_,_,_,_,_,_,_⟩:=pop_spec_poly T hT hne
  have hxMinL:xMin ≤ Lm:=hminL xMin hxMin
  obtain ⟨⟨_,hk_div,hpairs_len,hcost_eq,hpop_eq⟩,_⟩:=(h_3_2 T hT hne)
  let xs:=(leftSpine T).tail
  have hxs_sorted:xs.Pairwise (· < ·):=by
    have hls:=leftSpine_sorted T hT
    cases h:leftSpine T with
    | nil => exact absurd ((leftSpine_eq_nil_iff T).mp h) hne
    | cons a as =>
      rw [h] at hls
      simpa [xs,h] using (List.pairwise_cons.mp hls).2
  have hTmin_bst:(spliceMin T).IsBST:=isBST_spliceMin T hT
  rcases leftSpine_spliceMin_suffix T with ⟨preT,hLSTmin⟩
  let IL:Set ℝ:={x:ℝ | x ≤ Lm}
  have h31_L:=h_3_1 T IL hT (isLCAClosed_of_ordConvex (ordConvex_Iic Lm) T)
  have hU_ne:restrictTree T IL ≠ .nil:=by
    have hxU:xMin ∈ restrictTree T IL:=(h31_L.1.2 xMin).mpr ⟨hxMin_mem,hxMinL⟩
    exact ne_nil_of_mem xMin hxU
  have hsplice_L:restrictTree (spliceMin T) IL = spliceMin (restrictTree T IL):=
    ((h31_L.2.2 hne).1.2 xMin hxMin).1 hxMinL |>.2
  have hLS_U:leftSpine (restrictTree T IL) =
      (leftSpine T).filter (fun x => decide (x ≤ Lm)):=
    leftSpine_restrictTree_Iic T Lm hT
  have hLS_T_cons:leftSpine T = xMin :: xs:=by
    cases h:leftSpine T with
    | nil => exact absurd ((leftSpine_eq_nil_iff T).mp h) hne
    | cons a as =>
      have ha_min:T.minKey? = some a:=by
        clear * - h
        induction T generalizing a as with
        | nil => simp [leftSpine] at h
        | node k l r ihl _ =>
          simp only [leftSpine] at h
          cases hl:leftSpine l with
          | nil =>
            have hl_nil:l = .nil:=(leftSpine_eq_nil_iff l).mp hl
            subst hl_nil
            simp only [leftSpine,List.nil_append,List.cons.injEq] at h
            rcases h with ⟨rfl,_⟩
            rfl
          | cons b bs =>
            rw [hl,List.cons_append,List.cons.injEq] at h
            rcases h with ⟨rfl,_⟩
            have hmin_l:=ihl b bs hl
            simp [BinaryTree.minKey?,hmin_l]
      rw [hxMin] at ha_min
      rcases Option.some.inj ha_min with rfl
      dsimp only [xs]
      rw [h]
      rfl
  have hfilt_eq_IL:∀ l:List ℝ,
      l.filter (fun x => decide (x ∈ IL)) = l.filter (fun x => decide (x ≤ Lm)):=
    fun l => List.filter_congr (fun x _ => by simp [IL])
  have hLS_U_tail:(leftSpine (restrictTree T IL)).tail =
      xs.filter (fun x => decide (x ∈ IL)):=by
    rw [hfilt_eq_IL,hLS_U,hLS_T_cons]
    simp [hxMinL]
  rcases leftSpine_spliceMin_suffix (restrictTree T IL) with ⟨preUL,hLS_Usplice⟩
  rw [hLS_U_tail,← hsplice_L] at hLS_Usplice
  obtain ⟨_,hRTend_L,_,hRS_U_end,_⟩:=
    fold_adjacentPairs_restrict h_3_1 IL (ordConvex_Iic Lm) xs (spliceMin T) preT preUL
      hTmin_bst hLSTmin hLS_Usplice
  have hRS_U_bound :
      (rightSpine (restrictTree (SplayTree.pop T) IL)).length ≤
        (rightSpine (restrictTree T IL)).length + 1:=by
    rw [hpop_eq]
    change (rightSpine (restrictTree ((adjacentPairs xs).foldl _ (spliceMin T)) IL)).length ≤ _
    rw [hRTend_L]
    by_cases hxsL_nil:xs.filter (fun x => decide (x ≤ Lm)) = []
    · have hpairsL_nil :
          (adjacentPairs xs).filter (fun p => decide (p.1 ∈ IL ∧ p.2 ∈ IL)) = []:=by
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp only [decide_eq_true_eq,not_and]
        intro hp1L _
        have hp1_le:p.1 ≤ Lm:=hp1L
        have hp1_in:p.1 ∈ xs.filter (fun x => decide (x ≤ Lm)):=
          List.mem_filter.mpr ⟨(mem_of_mem_adjacentPairs hp).1,decide_eq_true hp1_le⟩
        rw [hxsL_nil] at hp1_in; simp at hp1_in
      rw [hpairsL_nil,List.foldl_nil,hsplice_L]
      have hLS_U_one:leftSpine (restrictTree T IL) = [xMin]:=by
        rw [hLS_U,hLS_T_cons]
        simp [hxMinL,hxsL_nil]
      rcases hU_cases:restrictTree T IL with _ | ⟨uk,ul,ur⟩
      · exact absurd hU_cases hU_ne
      · rw [hU_cases] at hLS_U_one
        have hul_nil:ul = .nil:=by
          cases ul with
          | nil => rfl
          | node a b c =>
            simp only [leftSpine,List.append_assoc,List.singleton_append] at hLS_U_one
            cases hls_b:leftSpine b <;> simp [hls_b] at hLS_U_one
        subst hul_nil
        simp only [spliceMin,rightSpine,List.length_cons]
        omega
    · have hlen2:2 ≤ (leftSpine (restrictTree T IL)).length:=by
        rw [hLS_U,hLS_T_cons]
        simp only [List.filter_cons,hxMinL,decide_true,↓reduceIte,List.length_cons]
        have hpos:0 < (xs.filter (fun x => decide (x ≤ Lm))).length:=
          List.length_pos_iff_ne_nil.mpr hxsL_nil
        omega
      have hrs_eq:rightSpine (restrictTree (spliceMin T) IL) = rightSpine (restrictTree T IL):=by
        rw [hsplice_L]
        exact rightSpine_spliceMin_of_two _ hlen2
      have h:=hRS_U_end
      rw [hrs_eq] at h
      split at h <;> omega
  let IM:Set ℝ:={x:ℝ | Lm < x ∧ x < Rm}
  have h31_M:=h_3_1 T IM hT (isLCAClosed_of_ordConvex (ordConvex_Ioo Lm Rm) T)
  have hxMin_notM:xMin ∉ IM:=fun h => not_lt_of_ge hxMinL h.1
  have hsplice_M:restrictTree (spliceMin T) IM = restrictTree T IM:=
    ((h31_M.2.2 hne).1.2 xMin hxMin).2 hxMin_notM
  rcases leftSpine_restrictTree_suffix T IM hT (ordConvex_Ioo Lm Rm) with ⟨preM,hLS_M⟩
  have hLS_M_xs:leftSpine (restrictTree (spliceMin T) IM) =
      preM ++ xs.filter (fun x => @decide (x ∈ IM) (Classical.propDecidable _)):=by
    rw [hsplice_M,hLS_M,hLS_T_cons]
    simp only [List.filter_cons,hxMin_notM,decide_false,Bool.false_eq_true,↓reduceIte]
  obtain ⟨_,hRTend_M,hLS_M_end,hRS_M_end,_⟩:=
    fold_adjacentPairs_restrict h_3_1 IM (ordConvex_Ioo Lm Rm) xs (spliceMin T) preT preM
      hTmin_bst hLSTmin hLS_M_xs
  let IR:Set ℝ:={x:ℝ | Rm ≤ x}
  have h31_R:=h_3_1 T IR hT (isLCAClosed_of_ordConvex (ordConvex_Ici Rm) T)
  have hxMin_notR:xMin ∉ IR:=not_le_of_gt (lt_of_le_of_lt hxMinL hLmRm)
  have hsplice_R:restrictTree (spliceMin T) IR = restrictTree T IR:=
    ((h31_R.2.2 hne).1.2 xMin hxMin).2 hxMin_notR
  rcases leftSpine_restrictTree_suffix T IR hT (ordConvex_Ici Rm) with ⟨preR,hLS_R⟩
  have hLS_R_xs:leftSpine (restrictTree (spliceMin T) IR) =
      preR ++ xs.filter (fun x => @decide (x ∈ IR) (Classical.propDecidable _)):=by
    rw [hsplice_R,hLS_R,hLS_T_cons]
    simp only [List.filter_cons,hxMin_notR,decide_false,Bool.false_eq_true,↓reduceIte]
  obtain ⟨_,hRTend_R,hLS_R_end,_,hpairsR_props⟩:=
    fold_adjacentPairs_restrict h_3_1 IR (ordConvex_Ici Rm) xs (spliceMin T) preT preR
      hTmin_bst hLSTmin hLS_R_xs
  have hpairsR_eq :
      (adjacentPairs xs).filter (fun p => decide (p.1 ∈ IR ∧ p.2 ∈ IR)) =
        (adjacentPairs xs).filter (fun p => decide (Rm ≤ p.1 ∧ Rm ≤ p.2)):=
    List.filter_congr (fun p _ => by simp [IR])
  have hstraddle' :
      (adjacentPairs xs).length ≤
        ((adjacentPairs xs).filter (fun p => decide (p.1 ≤ Lm ∧ p.2 ≤ Lm))).length +
          ((adjacentPairs xs).filter
            (fun p => decide ((Lm < p.1 ∧ p.1 < Rm) ∧ (Lm < p.2 ∧ p.2 < Rm)))).length +
          ((adjacentPairs xs).filter (fun p => decide (Rm ≤ p.1 ∧ Rm ≤ p.2))).length + 2:=
    straddle_bound_aux hLmRm xs 0 hxs_sorted (fun _ _ => Nat.zero_le _)
  have hW_eq':restrictTree (SplayTree.pop T) IR =
      ((adjacentPairs xs).filter (fun p => decide (Rm ≤ p.1 ∧ Rm ≤ p.2))).foldl
        (fun acc p => rotateRightEdge acc p.1 p.2) (restrictTree T IR):=by
    rw [hpop_eq]
    change restrictTree ((adjacentPairs xs).foldl _ (spliceMin T)) IR = _
    rw [hRTend_R,hsplice_R,hpairsR_eq]
  have hM_ls_bound :
      (leftSpine (restrictTree (SplayTree.pop T) IM)).length +
        ((adjacentPairs xs).filter
          (fun p => decide ((Lm < p.1 ∧ p.1 < Rm) ∧ (Lm < p.2 ∧ p.2 < Rm)))).length =
        (leftSpine (restrictTree T IM)).length:=by
    rw [hpop_eq]
    change (leftSpine (restrictTree ((adjacentPairs xs).foldl _ (spliceMin T)) IM)).length + _ = _
    rw [hRTend_M,hsplice_M]
    have hlen_eq :
        ((adjacentPairs xs).filter
          (fun p => decide ((Lm < p.1 ∧ p.1 < Rm) ∧ (Lm < p.2 ∧ p.2 < Rm)))).length =
        ((adjacentPairs xs).filter
          (fun p => @decide (p.1 ∈ IM ∧ p.2 ∈ IM)
            (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)))).length:=
      congrArg List.length (List.filter_congr (fun p _ => by simp [IM]))
    rw [hlen_eq]
    have h:=hLS_M_end
    rwa [hsplice_M] at h
  have hM_rs_bound :
      (rightSpine (restrictTree (SplayTree.pop T) IM)).length ≤
        (rightSpine (restrictTree T IM)).length + 1:=by
    rw [hpop_eq]
    change (rightSpine (restrictTree ((adjacentPairs xs).foldl _ (spliceMin T)) IM)).length ≤ _
    rw [hRTend_M,hsplice_M]
    have h:=hRS_M_end
    rw [hsplice_M] at h
    split at h <;> omega
  have hW_ls_bound :
      (leftSpine (restrictTree (SplayTree.pop T) IR)).length +
        ((adjacentPairs xs).filter (fun p => decide (Rm ≤ p.1 ∧ Rm ≤ p.2))).length =
        (leftSpine (restrictTree T IR)).length:=by
    rw [hW_eq',← hpairsR_eq]
    have h:=hLS_R_end
    rwa [hsplice_R] at h
  have hr_pot_nat :
      (adjacentPairs xs).length + spinePot Lm Rm (SplayTree.pop T) ≤
        ((adjacentPairs xs).filter (fun p => decide (p.1 ≤ Lm ∧ p.2 ≤ Lm))).length +
          spinePot Lm Rm T + 4:=by
    unfold spinePot
    change (adjacentPairs xs).length +
      ((leftSpine (restrictTree (SplayTree.pop T) IM)).length +
        (rightSpine (restrictTree (SplayTree.pop T) IM)).length +
        (rightSpine (restrictTree (SplayTree.pop T) IL)).length +
        (leftSpine (restrictTree (SplayTree.pop T) IR)).length) ≤
      _ + ((leftSpine (restrictTree T IM)).length +
        (rightSpine (restrictTree T IM)).length +
        (rightSpine (restrictTree T IL)).length +
        (leftSpine (restrictTree T IR)).length) + 4
    omega
  have hk_le:((leftSpine T).length - 1:ℕ) ≤ 2 * (adjacentPairs xs).length + 1:=by
    have:popCascadePairs T = adjacentPairs xs:=rfl
    rw [← this,hpairs_len]
    rcases hk_div with hk0 | hk1 <;> omega
  have hpairsL_out :
      (popCascadePairs T).filter (fun p => decide (p.1 ≤ Lm ∧ p.2 ≤ Lm)) =
        (adjacentPairs xs).filter (fun p => decide (p.1 ≤ Lm ∧ p.2 ≤ Lm)):=rfl
  have hpairsR_out :
      (popCascadePairs T).filter (fun p => decide (Rm ≤ p.1 ∧ Rm ≤ p.2)) =
        (adjacentPairs xs).filter (fun p => decide (Rm ≤ p.1 ∧ Rm ≤ p.2)):=rfl
  have hcost_real :
      popCost T + 2 * (spinePot Lm Rm (SplayTree.pop T):ℝ) ≤
        2 * (((popCascadePairs T).filter (fun p => decide (p.1 ≤ Lm ∧ p.2 ≤ Lm))).length:ℝ) +
          2 * (spinePot Lm Rm T:ℝ) + 9:=by
    rw [hpairsL_out,hcost_eq]
    have hnat:((leftSpine T).length - 1) + 2 * spinePot Lm Rm (SplayTree.pop T) ≤
        2 * ((adjacentPairs xs).filter (fun p => decide (p.1 ≤ Lm ∧ p.2 ≤ Lm))).length +
          2 * spinePot Lm Rm T + 9:=by
      omega
    exact_mod_cast hnat
  refine ⟨hcost_real,hU_ne,hRS_U_bound,?_,?_,?_⟩
  · rw [hpairsR_out]; exact hW_ls_bound
  · intro p hp
    rw [hpairsR_out,← hpairsR_eq] at hp
    have hres:=hpairsR_props p hp
    rwa [hsplice_R] at hres
  · rw [hpairsR_out]; exact hW_eq'
private theorem eject_step_accounting
    (h_3_1:Ty_lem_3_1) (h_3_2:Ty_lem_3_2)
    {Lm Rm:ℝ} (hLmRm:Lm < Rm)
    (T:BinaryTree ℝ) (hT:T.IsBST) (hne:T ≠ .nil)
    (hmaxR:∀ zMax:ℝ,T.maxKey? = some zMax → Rm ≤ zMax) :
    let T':=SplayTree.eject T
    let U:=restrictTree T {x:ℝ | x ≤ Lm}
    let U':=restrictTree T' {x:ℝ | x ≤ Lm}
    let W:=restrictTree T {x:ℝ | Rm ≤ x}
    let W':=restrictTree T' {x:ℝ | Rm ≤ x}
    let pairsR:=(open Classical in
      (ejectCascadePairs T).filter (fun p => decide (Rm ≤ p.1 ∧ Rm ≤ p.2)))
    let pairsL:=(open Classical in
      (ejectCascadePairs T).filter (fun p => decide (p.1 ≤ Lm ∧ p.2 ≤ Lm)))
    ejectCost T + 2 * (spinePot Lm Rm T':ℝ) ≤
      2 * (pairsR.length:ℝ) + 2 * (spinePot Lm Rm T:ℝ) + 9 ∧
    W ≠ .nil ∧
    (leftSpine W').length ≤ (leftSpine W).length + 1 ∧
    (rightSpine U').length + pairsL.length = (rightSpine U).length ∧
    (∀ p ∈ pairsL,p.1 ∈ rightSpine U ∧ p.2 ∈ rightSpine U ∧ p.2 < p.1) ∧
    U' = pairsL.foldl (fun acc p => rotateLeftEdge acc p.1 p.2) U:=by
  classical
  let NT:=negMirror T
  have hNT_bst:NT.IsBST:=negMirror_isBST T hT
  have hNT_ne:NT ≠ .nil:=mt (negMirror_eq_nil_iff T).mp hne
  have hLmRm':-Rm < -Lm:=neg_lt_neg hLmRm
  have hNT_min:∀ yMin:ℝ,NT.minKey? = some yMin → yMin ≤ -Rm:=by
    intro yMin hyMin
    rw [minKey?_negMirror] at hyMin
    cases hmax:T.maxKey? with
    | none => simp [hmax] at hyMin
    | some zMax =>
      simp only [hmax,Option.map_some,Option.some.injEq] at hyMin
      subst hyMin
      exact neg_le_neg (hmaxR zMax hmax)
  have hstep:=pop_step_accounting h_3_1 h_3_2 hLmRm' NT hNT_bst hNT_ne hNT_min
  obtain ⟨⟨_,_,_,hpop_cost_NT,hpop_eq_NT⟩,_⟩:=h_3_2 NT hNT_bst hNT_ne
  obtain ⟨_,⟨_,_,_,hej_cost_T,hej_eq_T⟩⟩:=h_3_2 T hT hne
  have hpop_NT_eq:SplayTree.pop NT = negMirror (SplayTree.eject T):=by
    rw [hpop_eq_NT,hej_eq_T,popCascade_negMirror]
  have hcost_NT_eq:popCost NT = ejectCost T:=by
    rw [hpop_cost_NT,hej_cost_T,leftSpine_negMirror,List.length_map]
  have hproj_W:∀ (B:BinaryTree ℝ),B.IsBST →
      restrictTree (negMirror B) {y:ℝ | y ≤ -Rm} =
        negMirror (restrictTree B {x:ℝ | Rm ≤ x}):=by
    intro B hB
    have hset:({y:ℝ | y ≤ -Rm}:Set ℝ) = {y:ℝ | -y ∈ ({x:ℝ | Rm ≤ x}:Set ℝ)}:=by
      ext y; simp [le_neg]
    rw [hset]
    exact restrictTree_negMirror B _ hB (ordConvex_Ici Rm)
  have hproj_M:∀ (B:BinaryTree ℝ),B.IsBST →
      restrictTree (negMirror B) {y:ℝ | -Rm < y ∧ y < -Lm} =
        negMirror (restrictTree B {x:ℝ | Lm < x ∧ x < Rm}):=by
    intro B hB
    have hset:({y:ℝ | -Rm < y ∧ y < -Lm}:Set ℝ) =
        {y:ℝ | -y ∈ ({x:ℝ | Lm < x ∧ x < Rm}:Set ℝ)}:=by
      ext y; simp [lt_neg,neg_lt,and_comm]
    rw [hset]
    exact restrictTree_negMirror B _ hB (ordConvex_Ioo Lm Rm)
  have hproj_U:∀ (B:BinaryTree ℝ),B.IsBST →
      restrictTree (negMirror B) {y:ℝ | -Lm ≤ y} =
        negMirror (restrictTree B {x:ℝ | x ≤ Lm}):=by
    intro B hB
    have hset:({y:ℝ | -Lm ≤ y}:Set ℝ) = {y:ℝ | -y ∈ ({x:ℝ | x ≤ Lm}:Set ℝ)}:=by
      ext y; simp [neg_le]
    rw [hset]
    exact restrictTree_negMirror B _ hB (ordConvex_Iic Lm)
  have hpot_eq:∀ (B:BinaryTree ℝ),B.IsBST →
      spinePot (-Rm) (-Lm) (negMirror B) = spinePot Lm Rm B:=by
    intro B hB
    unfold spinePot
    dsimp only
    rw [hproj_W B hB,hproj_M B hB,hproj_U B hB,
      leftSpine_negMirror,rightSpine_negMirror,rightSpine_negMirror,leftSpine_negMirror]
    simp only [rightSpineBottomUp,List.length_map,List.length_reverse]
    omega
  obtain ⟨_,_,_,_,_,_,_,hejT_bst,_,_⟩:=eject_spec_poly T hT hne
  have hpot_T:spinePot (-Rm) (-Lm) NT = spinePot Lm Rm T:=hpot_eq T hT
  have hpot_T':spinePot (-Rm) (-Lm) (SplayTree.pop NT) = spinePot Lm Rm (SplayTree.eject T):=by
    rw [hpop_NT_eq]
    exact hpot_eq (SplayTree.eject T) hejT_bst
  have hpairs_L_NT :
      (popCascadePairs NT).filter (fun q => decide (q.1 ≤ -Rm ∧ q.2 ≤ -Rm)) =
        ((ejectCascadePairs T).filter (fun p => decide (Rm ≤ p.1 ∧ Rm ≤ p.2))).map
          (fun p => (-p.1,-p.2)):=by
    rw [popCascadePairs_negMirror,List.filter_map]
    congr 1
    exact List.filter_congr (fun p _ => by simp)
  have hpairs_R_NT :
      (popCascadePairs NT).filter (fun q => decide (-Lm ≤ q.1 ∧ -Lm ≤ q.2)) =
        ((ejectCascadePairs T).filter (fun p => decide (p.1 ≤ Lm ∧ p.2 ≤ Lm))).map
          (fun p => (-p.1,-p.2)):=by
    rw [popCascadePairs_negMirror,List.filter_map]
    congr 1
    exact List.filter_congr (fun p _ => by simp)
  rcases hstep with ⟨h1,h2,h3,h4,h5,h6⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hcost_NT_eq,hpot_T',hpot_T,hpairs_L_NT,List.length_map] at h1
    exact h1
  · rw [hproj_W T hT] at h2
    exact mt (negMirror_eq_nil_iff _).mpr h2
  · rw [hpop_NT_eq,hproj_W (SplayTree.eject T) hejT_bst,hproj_W T hT,
      rightSpine_negMirror,rightSpine_negMirror] at h3
    simpa only [List.length_map,List.length_reverse] using h3
  · rw [hpop_NT_eq,hproj_U (SplayTree.eject T) hejT_bst,hproj_U T hT,
      leftSpine_negMirror,leftSpine_negMirror,hpairs_R_NT] at h4
    simpa only [rightSpineBottomUp,List.length_map,List.length_reverse] using h4
  · intro p hp
    have hq_in:(-p.1,-p.2) ∈
        (popCascadePairs NT).filter (fun q => decide (-Lm ≤ q.1 ∧ -Lm ≤ q.2)):=by
      rw [hpairs_R_NT]
      exact List.mem_map_of_mem hp
    rcases h5 (-p.1,-p.2) hq_in with ⟨hq1,hq2,hqlt⟩
    rw [hproj_U T hT,leftSpine_negMirror] at hq1 hq2
    simp only [rightSpineBottomUp,List.mem_map,List.mem_reverse,neg_inj] at hq1 hq2
    rcases hq1 with ⟨a1,ha1,ha1_eq⟩; subst ha1_eq
    rcases hq2 with ⟨a2,ha2,ha2_eq⟩; subst ha2_eq
    exact ⟨ha1,ha2,neg_lt_neg_iff.mp hqlt⟩
  · rw [hpop_NT_eq,hproj_U (SplayTree.eject T) hejT_bst,hproj_U T hT,
      hpairs_R_NT,List.foldl_map] at h6
    have hfold_neg:∀ (ps:List (ℝ × ℝ)) (acc:BinaryTree ℝ),
        ps.foldl (fun a p => rotateRightEdge a (-p.1) (-p.2)) (negMirror acc) =
          negMirror (ps.foldl (fun a p => rotateLeftEdge a p.1 p.2) acc):=by
      intro ps
      induction ps with
      | nil => intro acc; rfl
      | cons p rest ih =>
        intro acc
        simp only [List.foldl_cons,rotateRightEdge_negMirror]
        exact ih (rotateLeftEdge acc p.1 p.2)
    rw [hfold_neg] at h6
    have h7:=congrArg negMirror h6
    simpa only [negMirror_involutive] using h7
private theorem sum_fin_telescope_nat {m:ℕ} (f:Fin (m + 1) → ℕ) :
    f 0 + ∑ i:Fin m,f i.succ = f (Fin.last m) + ∑ i:Fin m,f i.castSucc:=by
  induction m with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    have h0:(0:Fin (m + 2)) = (0:Fin (m + 1)).castSucc:=rfl
    have hlast:(Fin.last m).succ = Fin.last (m + 1):=rfl
    have hcomm:∀ j:Fin m,j.castSucc.succ = j.succ.castSucc:=fun _ => rfl
    have hih:=ih (fun j => f j.castSucc)
    simp only [h0,← hlast,hcomm] at *
    omega
private theorem sum_fin_telescope_real {m:ℕ} (f:Fin (m + 1) → ℝ) :
    f 0 + ∑ i:Fin m,(f i.succ - f i.castSucc) = f (Fin.last m):=by
  induction m with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h0:(0:Fin (m + 2)) = (0:Fin (m + 1)).castSucc:=rfl
    have hlast:(Fin.last m).succ = Fin.last (m + 1):=rfl
    have hcomm:∀ j:Fin m,j.castSucc.succ = j.succ.castSucc:=fun _ => rfl
    have hih:=ih (fun j => f j.castSucc)
    simp only [hcomm]
    rw [h0,← add_assoc,hih,← hlast]
    ring
private theorem fin_mono_from {m:ℕ} (f:Fin (m + 1) → ℕ) (k:Fin (m + 1))
    (hstep:∀ j:Fin m,k ≤ j.castSucc → f j.castSucc ≤ f j.succ) :
    ∀ t:Fin (m + 1),k ≤ t → f k ≤ f t:=by
  intro t hkt
  obtain ⟨d,hd⟩:∃ d:ℕ,t.val = k.val + d:=Nat.exists_eq_add_of_le (Fin.le_def.mp hkt)
  induction d generalizing t with
  | zero =>
    have ht:t = k:=Fin.ext (by omega)
    subst ht
    exact le_rfl
  | succ d ih =>
    let j:Fin m:=⟨k.val + d,by omega⟩
    have hj_succ:j.succ = t:=Fin.ext (by simp [j,hd,Nat.add_assoc])
    have hkj:k ≤ j.castSucc:=Fin.le_def.mpr (by simp [j])
    calc f k ≤ f j.castSucc:=ih j.castSucc hkj (by simp [j])
      _ ≤ f j.succ:=hstep j hkj
      _ = f t:=by rw [hj_succ]
private theorem asn_isPop_eq {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (i:Fin m) :
    (ops i).isPop = (asn.opsR i).isPop:=by
  have h:=asn.hKind i
  revert h
  cases ops i <;> cases asn.opsR i <;> simp [DequeOp.sameKind,DequeOp.isPop]
private theorem asn_isEject_eq {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (i:Fin m) :
    (ops i).isEject = (asn.opsR i).isEject:=by
  have h:=asn.hKind i
  revert h
  cases ops i <;> cases asn.opsR i <;> simp [DequeOp.sameKind,DequeOp.isEject]
private theorem asn_pop_min_le_Lm {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (i:Fin m)
    (hpop:(asn.opsR i).isPop) (xMin:ℝ)
    (hmin:(asn.treeAt i.castSucc).minKey? = some xMin) :
    xMin ≤ asn.Lm:=by
  classical
  have hmem_list:xMin ∈ popDeletedKeys asn.T0 asn.opsR:=by
    unfold popDeletedKeys
    rw [List.mem_filterMap]
    refine ⟨i,List.mem_finRange i,?_⟩
    simpa [ThreeWayKeyAssignment.treeAt,hpop] using hmin
  have hmem_fin:xMin ∈ (popDeletedKeys asn.T0 asn.opsR).toFinset:=
    List.mem_toFinset.mpr hmem_list
  rw [asn.hPopOrder.2.2] at hmem_fin
  exact (Finset.mem_filter.mp hmem_fin).2
private theorem asn_eject_max_ge_Rm {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (i:Fin m)
    (hej:(asn.opsR i).isEject) (zMax:ℝ)
    (hmax:(asn.treeAt i.castSucc).maxKey? = some zMax) :
    asn.Rm ≤ zMax:=by
  classical
  have hmem_list:zMax ∈ ejectDeletedKeys asn.T0 asn.opsR:=by
    unfold ejectDeletedKeys
    rw [List.mem_filterMap]
    refine ⟨i,List.mem_finRange i,?_⟩
    simpa [ThreeWayKeyAssignment.treeAt,hej] using hmax
  have hmem_fin:zMax ∈ (ejectDeletedKeys asn.T0 asn.opsR).toFinset:=
    List.mem_toFinset.mpr hmem_list
  rw [asn.hEjectOrder.2.2] at hmem_fin
  exact (Finset.mem_filter.mp hmem_fin).2
private theorem mem_ever_of_popCascadePairs {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (t:Fin (m + 1)) {p:ℝ × ℝ}
    (hp:p ∈ popCascadePairs (asn.treeAt t)) :
    p.1 ∈ asn.everPresentKeys ∧ p.2 ∈ asn.everPresentKeys:=by
  classical
  rcases mem_of_mem_adjacentPairs hp with ⟨h1,h2⟩
  have hm1:p.1 ∈ asn.treeAt t:=mem_leftSpine_mem (List.mem_of_mem_tail h1)
  have hm2:p.2 ∈ asn.treeAt t:=mem_leftSpine_mem (List.mem_of_mem_tail h2)
  exact ⟨asn.hActiveSub t ((mem_keyFinset_iff _ _).mpr hm1),
    asn.hActiveSub t ((mem_keyFinset_iff _ _).mpr hm2)⟩
private theorem mem_ever_of_ejectCascadePairs {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (t:Fin (m + 1)) {p:ℝ × ℝ}
    (hp:p ∈ ejectCascadePairs (asn.treeAt t)) :
    p.1 ∈ asn.everPresentKeys ∧ p.2 ∈ asn.everPresentKeys:=by
  classical
  rcases mem_of_mem_adjacentPairs hp with ⟨h1,h2⟩
  have hr1:p.1 ∈ rightSpine (asn.treeAt t):=
    List.mem_reverse.mp (List.mem_of_mem_tail h1)
  have hr2:p.2 ∈ rightSpine (asn.treeAt t):=
    List.mem_reverse.mp (List.mem_of_mem_tail h2)
  have hm1:p.1 ∈ asn.treeAt t:=mem_rightSpine_mem hr1
  have hm2:p.2 ∈ asn.treeAt t:=mem_rightSpine_mem hr2
  exact ⟨asn.hActiveSub t ((mem_keyFinset_iff _ _).mpr hm1),
    asn.hActiveSub t ((mem_keyFinset_iff _ _).mpr hm2)⟩
private theorem asn_popPairs_VL_eq {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (t:Fin (m + 1)) :
    (open Classical in
      (popCascadePairs (asn.treeAt t)).filter (fun p => p.1 ∈ asn.VL ∧ p.2 ∈ asn.VL)) =
    (open Classical in
      (popCascadePairs (asn.treeAt t)).filter (fun p => decide (p.1 ≤ asn.Lm ∧ p.2 ≤ asn.Lm))):=by
  refine List.filter_congr (fun p hp => ?_)
  rcases mem_ever_of_popCascadePairs asn t hp with ⟨he1,he2⟩
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,ThreeWayKeyAssignment.VL,Finset.mem_filter]
  exact ⟨fun ⟨⟨_,h1⟩,⟨_,h2⟩⟩ => ⟨h1,h2⟩,fun ⟨h1,h2⟩ => ⟨⟨he1,h1⟩,⟨he2,h2⟩⟩⟩
private theorem asn_popPairs_VR_eq {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (t:Fin (m + 1)) :
    (open Classical in
      (popCascadePairs (asn.treeAt t)).filter (fun p => p.1 ∈ asn.VR ∧ p.2 ∈ asn.VR)) =
    (open Classical in
      (popCascadePairs (asn.treeAt t)).filter (fun p => decide (asn.Rm ≤ p.1 ∧ asn.Rm ≤ p.2))):=by
  refine List.filter_congr (fun p hp => ?_)
  rcases mem_ever_of_popCascadePairs asn t hp with ⟨he1,he2⟩
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,ThreeWayKeyAssignment.VR,Finset.mem_filter]
  exact ⟨fun ⟨⟨_,h1⟩,⟨_,h2⟩⟩ => ⟨h1,h2⟩,fun ⟨h1,h2⟩ => ⟨⟨he1,h1⟩,⟨he2,h2⟩⟩⟩
private theorem asn_ejPairs_VR_eq {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (t:Fin (m + 1)) :
    (open Classical in
      (ejectCascadePairs (asn.treeAt t)).filter (fun p => p.1 ∈ asn.VR ∧ p.2 ∈ asn.VR)) =
    (open Classical in
      (ejectCascadePairs (asn.treeAt t)).filter (fun p => decide (asn.Rm ≤ p.1 ∧ asn.Rm ≤ p.2))):=by
  refine List.filter_congr (fun p hp => ?_)
  rcases mem_ever_of_ejectCascadePairs asn t hp with ⟨he1,he2⟩
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,ThreeWayKeyAssignment.VR,Finset.mem_filter]
  exact ⟨fun ⟨⟨_,h1⟩,⟨_,h2⟩⟩ => ⟨h1,h2⟩,fun ⟨h1,h2⟩ => ⟨⟨he1,h1⟩,⟨he2,h2⟩⟩⟩
private theorem asn_ejPairs_VL_eq {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (t:Fin (m + 1)) :
    (open Classical in
      (ejectCascadePairs (asn.treeAt t)).filter (fun p => p.1 ∈ asn.VL ∧ p.2 ∈ asn.VL)) =
    (open Classical in
      (ejectCascadePairs (asn.treeAt t)).filter (fun p => decide (p.1 ≤ asn.Lm ∧ p.2 ≤ asn.Lm))):=by
  refine List.filter_congr (fun p hp => ?_)
  rcases mem_ever_of_ejectCascadePairs asn t hp with ⟨he1,he2⟩
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,ThreeWayKeyAssignment.VL,Finset.mem_filter]
  exact ⟨fun ⟨⟨_,h1⟩,⟨_,h2⟩⟩ => ⟨h1,h2⟩,fun ⟨h1,h2⟩ => ⟨⟨he1,h1⟩,⟨he2,h2⟩⟩⟩
private theorem asn_init_pot_le (h_3_1:Ty_lem_3_1)
    {α:Type} [LinearOrder α] {n m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (hn:init.tree.num_nodes = n)
    (asn:ThreeWayKeyAssignment init ops) :
    spinePot asn.Lm asn.Rm asn.T0 ≤ 2 * n:=by
  classical
  have hT0_bst:asn.T0.IsBST:=asn.hBST 0
  have hT0_nodes:asn.T0.num_nodes = n:=by
    have hsh:=congrArg BinaryTree.num_nodes (asn.hShape 0)
    simpa only [dequeSeq_zero,map_num_nodes,hn] using hsh
  let IL:Set ℝ:={x:ℝ | x ≤ asn.Lm}
  let IM:Set ℝ:={x:ℝ | asn.Lm < x ∧ x < asn.Rm}
  let IR:Set ℝ:={x:ℝ | asn.Rm ≤ x}
  obtain ⟨⟨hU_bst,hU_mem⟩,_,_⟩:=
    h_3_1 asn.T0 IL hT0_bst (isLCAClosed_of_ordConvex (ordConvex_Iic asn.Lm) asn.T0)
  obtain ⟨⟨hM_bst,hM_mem⟩,_,_⟩:=
    h_3_1 asn.T0 IM hT0_bst (isLCAClosed_of_ordConvex (ordConvex_Ioo asn.Lm asn.Rm) asn.T0)
  obtain ⟨⟨hW_bst,hW_mem⟩,_,_⟩:=
    h_3_1 asn.T0 IR hT0_bst (isLCAClosed_of_ordConvex (ordConvex_Ici asn.Rm) asn.T0)
  have hU_kf:keyFinset (restrictTree asn.T0 IL) = (keyFinset asn.T0).filter (· ≤ asn.Lm):=by
    ext v; simp [mem_keyFinset_iff,hU_mem,IL]
  have hM_kf:keyFinset (restrictTree asn.T0 IM) =
      (keyFinset asn.T0).filter (fun x => asn.Lm < x ∧ x < asn.Rm):=by
    ext v; simp [mem_keyFinset_iff,hM_mem,IM]
  have hW_kf:keyFinset (restrictTree asn.T0 IR) = (keyFinset asn.T0).filter (asn.Rm ≤ ·):=by
    ext v; simp [mem_keyFinset_iff,hW_mem,IR]
  have hU_n:(restrictTree asn.T0 IL).num_nodes =
      ((keyFinset asn.T0).filter (· ≤ asn.Lm)).card:=by
    rw [← card_keyFinset_of_isBST _ hU_bst,hU_kf]
  have hM_n:(restrictTree asn.T0 IM).num_nodes =
      ((keyFinset asn.T0).filter (fun x => asn.Lm < x ∧ x < asn.Rm)).card:=by
    rw [← card_keyFinset_of_isBST _ hM_bst,hM_kf]
  have hW_n:(restrictTree asn.T0 IR).num_nodes =
      ((keyFinset asn.T0).filter (asn.Rm ≤ ·)).card:=by
    rw [← card_keyFinset_of_isBST _ hW_bst,hW_kf]
  have hdisj_LM:Disjoint ((keyFinset asn.T0).filter (· ≤ asn.Lm))
      ((keyFinset asn.T0).filter (fun x => asn.Lm < x ∧ x < asn.Rm)):=by
    rw [Finset.disjoint_left]
    intro x hxL hxM
    exact not_lt_of_ge (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxM).2.1
  have hdisj_LMR:Disjoint
      (((keyFinset asn.T0).filter (· ≤ asn.Lm)) ∪
        ((keyFinset asn.T0).filter (fun x => asn.Lm < x ∧ x < asn.Rm)))
      ((keyFinset asn.T0).filter (asn.Rm ≤ ·)):=by
    rw [Finset.disjoint_left]
    intro x hxLM hxR
    have hxR':asn.Rm ≤ x:=(Finset.mem_filter.mp hxR).2
    rcases Finset.mem_union.mp hxLM with hxL | hxM
    · exact not_lt_of_ge (le_trans hxR' (Finset.mem_filter.mp hxL).2) asn.hLmRm
    · exact not_lt_of_ge hxR' (Finset.mem_filter.mp hxM).2.2
  have hsub:(((keyFinset asn.T0).filter (· ≤ asn.Lm)) ∪
      ((keyFinset asn.T0).filter (fun x => asn.Lm < x ∧ x < asn.Rm))) ∪
      ((keyFinset asn.T0).filter (asn.Rm ≤ ·)) ⊆ keyFinset asn.T0:=by
    intro x hx
    rcases Finset.mem_union.mp hx with hxLM | hxR
    · rcases Finset.mem_union.mp hxLM with hxL | hxM
      · exact (Finset.mem_filter.mp hxL).1
      · exact (Finset.mem_filter.mp hxM).1
    · exact (Finset.mem_filter.mp hxR).1
  have hsum_n:(restrictTree asn.T0 IL).num_nodes +
      (restrictTree asn.T0 IM).num_nodes +
      (restrictTree asn.T0 IR).num_nodes ≤ n:=by
    rw [hU_n,hM_n,hW_n,← Finset.card_union_of_disjoint hdisj_LM,
      ← Finset.card_union_of_disjoint hdisj_LMR,← hT0_nodes,
      ← card_keyFinset_of_isBST _ hT0_bst]
    exact Finset.card_le_card hsub
  have h1:=leftSpine_length_le_num_nodes (restrictTree asn.T0 IM)
  have h2:=rightSpine_length_le_num_nodes (restrictTree asn.T0 IM)
  have h3:=rightSpine_length_le_num_nodes (restrictTree asn.T0 IL)
  have h4:=leftSpine_length_le_num_nodes (restrictTree asn.T0 IR)
  unfold spinePot
  dsimp only
  change (leftSpine (restrictTree asn.T0 IM)).length +
    (rightSpine (restrictTree asn.T0 IM)).length +
    (rightSpine (restrictTree asn.T0 IL)).length +
    (leftSpine (restrictTree asn.T0 IR)).length ≤ 2 * n
  omega
private theorem push_pot_and_spines {Lm Rm:ℝ} (hLmRm:Lm < Rm)
    (T:BinaryTree ℝ) (q:ℝ) :
    spinePot Lm Rm (SplayTree.push T q) ≤ spinePot Lm Rm T + 2 ∧
    (rightSpine (restrictTree (SplayTree.push T q) {x:ℝ | x ≤ Lm})).length ≤
      (rightSpine (restrictTree T {x:ℝ | x ≤ Lm})).length +
        (open Classical in if q ≤ Lm then 1 else 0) ∧
    (leftSpine (restrictTree (SplayTree.push T q) {x:ℝ | Rm ≤ x})).length ≤
      (leftSpine (restrictTree T {x:ℝ | Rm ≤ x})).length +
        (open Classical in if Rm ≤ q then 1 else 0):=by
  classical
  unfold spinePot
  dsimp only
  rw [restrictTree_push T q {x:ℝ | x ≤ Lm},
    restrictTree_push T q {x:ℝ | Lm < x ∧ x < Rm},
    restrictTree_push T q {x:ℝ | Rm ≤ x}]
  by_cases hqL:q ≤ Lm
  · have hnotM:q ∉ ({x:ℝ | Lm < x ∧ x < Rm}:Set ℝ):=fun h => not_lt_of_ge hqL h.1
    have hnotR:q ∉ ({x:ℝ | Rm ≤ x}:Set ℝ):=
      fun h => not_lt_of_ge (le_trans h hqL) hLmRm
    have hnotR':¬(Rm ≤ q):=hnotR
    have hqL_mem:q ∈ ({x:ℝ | x ≤ Lm}:Set ℝ):=hqL
    simp only [hqL_mem,hqL,hnotM,hnotR,hnotR',↓reduceIte,rightSpine,List.length_cons]
    omega
  · by_cases hqR:Rm ≤ q
    · have hnotL:q ∉ ({x:ℝ | x ≤ Lm}:Set ℝ):=hqL
      have hnotM:q ∉ ({x:ℝ | Lm < x ∧ x < Rm}:Set ℝ):=fun h => not_lt_of_ge hqR h.2
      have hqR_mem:q ∈ ({x:ℝ | Rm ≤ x}:Set ℝ):=hqR
      simp only [hnotL,hqL,hnotM,hqR_mem,hqR,↓reduceIte,leftSpine,
        List.nil_append,List.length_singleton]
      omega
    · have hnotL:q ∉ ({x:ℝ | x ≤ Lm}:Set ℝ):=hqL
      have hnotR:q ∉ ({x:ℝ | Rm ≤ x}:Set ℝ):=hqR
      have hqM:q ∈ ({x:ℝ | Lm < x ∧ x < Rm}:Set ℝ):=⟨lt_of_not_ge hqL,lt_of_not_ge hqR⟩
      simp only [hnotL,hqL,hqM,hnotR,hqR,↓reduceIte,leftSpine,rightSpine,
        List.nil_append,List.length_cons,List.length_nil]
      omega
private theorem inject_pot_and_spines {Lm Rm:ℝ} (hLmRm:Lm < Rm)
    (T:BinaryTree ℝ) (q:ℝ) :
    spinePot Lm Rm (SplayTree.inject T q) ≤ spinePot Lm Rm T + 2 ∧
    (rightSpine (restrictTree (SplayTree.inject T q) {x:ℝ | x ≤ Lm})).length ≤
      (rightSpine (restrictTree T {x:ℝ | x ≤ Lm})).length +
        (open Classical in if q ≤ Lm then 1 else 0) ∧
    (leftSpine (restrictTree (SplayTree.inject T q) {x:ℝ | Rm ≤ x})).length ≤
      (leftSpine (restrictTree T {x:ℝ | Rm ≤ x})).length +
        (open Classical in if Rm ≤ q then 1 else 0):=by
  classical
  unfold spinePot
  dsimp only
  rw [restrictTree_inject T q {x:ℝ | x ≤ Lm},
    restrictTree_inject T q {x:ℝ | Lm < x ∧ x < Rm},
    restrictTree_inject T q {x:ℝ | Rm ≤ x}]
  by_cases hqL:q ≤ Lm
  · have hnotM:q ∉ ({x:ℝ | Lm < x ∧ x < Rm}:Set ℝ):=fun h => not_lt_of_ge hqL h.1
    have hnotR:q ∉ ({x:ℝ | Rm ≤ x}:Set ℝ):=
      fun h => not_lt_of_ge (le_trans h hqL) hLmRm
    have hnotR':¬(Rm ≤ q):=hnotR
    have hqL_mem:q ∈ ({x:ℝ | x ≤ Lm}:Set ℝ):=hqL
    simp only [hqL_mem,hqL,hnotM,hnotR,hnotR',↓reduceIte,rightSpine,List.length_singleton]
    omega
  · by_cases hqR:Rm ≤ q
    · have hnotL:q ∉ ({x:ℝ | x ≤ Lm}:Set ℝ):=hqL
      have hnotM:q ∉ ({x:ℝ | Lm < x ∧ x < Rm}:Set ℝ):=fun h => not_lt_of_ge hqR h.2
      have hqR_mem:q ∈ ({x:ℝ | Rm ≤ x}:Set ℝ):=hqR
      simp only [hnotL,hqL,hnotM,hqR_mem,hqR,↓reduceIte,leftSpine,
        List.length_append,List.length_singleton]
      omega
    · have hnotL:q ∉ ({x:ℝ | x ≤ Lm}:Set ℝ):=hqL
      have hnotR:q ∉ ({x:ℝ | Rm ≤ x}:Set ℝ):=hqR
      have hqM:q ∈ ({x:ℝ | Lm < x ∧ x < Rm}:Set ℝ):=⟨lt_of_not_ge hqL,lt_of_not_ge hqR⟩
      simp only [hnotL,hqL,hqM,hnotR,hqR,↓reduceIte,leftSpine,rightSpine,
        List.length_append,List.length_singleton]
      omega
private noncomputable def countLE (L:ℝ) (T:BinaryTree ℝ):ℕ:=
  open Classical in (T.toKeyList.filter (fun x => decide (x ≤ L))).length
private noncomputable def countGE (R:ℝ) (T:BinaryTree ℝ):ℕ:=
  open Classical in (T.toKeyList.filter (fun x => decide (R ≤ x))).length
private noncomputable def opInsLE (L:ℝ):DequeOp ℝ → ℕ
  | .push q => open Classical in if q ≤ L then 1 else 0
  | .inject q => open Classical in if q ≤ L then 1 else 0
  | _ => 0
private noncomputable def opInsGE (R:ℝ):DequeOp ℝ → ℕ
  | .push q => open Classical in if R ≤ q then 1 else 0
  | .inject q => open Classical in if R ≤ q then 1 else 0
  | _ => 0
private theorem restrictTree_Iic_nodes_le_countLE (h_3_1:Ty_lem_3_1)
    (T:BinaryTree ℝ) (L:ℝ) (hT:T.IsBST) :
    (restrictTree T {x:ℝ | x ≤ L}).num_nodes ≤ countLE L T:=by
  classical
  obtain ⟨⟨hB_bst,hB_mem⟩,_,_⟩:=
    h_3_1 T {x:ℝ | x ≤ L} hT (isLCAClosed_of_ordConvex (ordConvex_Iic L) T)
  rw [← card_keyFinset_of_isBST _ hB_bst]
  have hsub:keyFinset (restrictTree T {x:ℝ | x ≤ L}) ⊆
      (T.toKeyList.filter (fun x => decide (x ≤ L))).toFinset:=by
    intro v hv
    rcases (hB_mem v).mp ((mem_keyFinset_iff _ _).mp hv) with ⟨hvT,hvL⟩
    exact List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨mem_iff_mem_toKeyList.mp hvT,decide_eq_true hvL⟩)
  exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)
private theorem restrictTree_Ici_nodes_le_countGE (h_3_1:Ty_lem_3_1)
    (T:BinaryTree ℝ) (R:ℝ) (hT:T.IsBST) :
    (restrictTree T {x:ℝ | R ≤ x}).num_nodes ≤ countGE R T:=by
  classical
  obtain ⟨⟨hB_bst,hB_mem⟩,_,_⟩:=
    h_3_1 T {x:ℝ | R ≤ x} hT (isLCAClosed_of_ordConvex (ordConvex_Ici R) T)
  rw [← card_keyFinset_of_isBST _ hB_bst]
  have hsub:keyFinset (restrictTree T {x:ℝ | R ≤ x}) ⊆
      (T.toKeyList.filter (fun x => decide (R ≤ x))).toFinset:=by
    intro v hv
    rcases (hB_mem v).mp ((mem_keyFinset_iff _ _).mp hv) with ⟨hvT,hvR⟩
    exact List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨mem_iff_mem_toKeyList.mp hvT,decide_eq_true hvR⟩)
  exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)
private theorem restrictTree_Iic_eq_nil_of_countLE_zero
    (T:BinaryTree ℝ) (L:ℝ) (h:countLE L T = 0) :
    restrictTree T {x:ℝ | x ≤ L} = .nil:=by
  classical
  unfold countLE at h
  have hnil:T.toKeyList.filter (fun x => decide (x ≤ L)) = []:=
    List.length_eq_zero_iff.mp h
  refine restrictTree_eq_nil_of_disjoint T {x:ℝ | x ≤ L} (fun x hx hxL => ?_)
  have hx_in:x ∈ T.toKeyList.filter (fun y => decide (y ≤ L)):=
    List.mem_filter.mpr ⟨mem_iff_mem_toKeyList.mp hx,decide_eq_true hxL⟩
  rw [hnil] at hx_in
  simp at hx_in
private theorem restrictTree_Ici_eq_nil_of_countGE_zero
    (T:BinaryTree ℝ) (R:ℝ) (h:countGE R T = 0) :
    restrictTree T {x:ℝ | R ≤ x} = .nil:=by
  classical
  unfold countGE at h
  have hnil:T.toKeyList.filter (fun x => decide (R ≤ x)) = []:=
    List.length_eq_zero_iff.mp h
  refine restrictTree_eq_nil_of_disjoint T {x:ℝ | R ≤ x} (fun x hx hxR => ?_)
  have hx_in:x ∈ T.toKeyList.filter (fun y => decide (R ≤ y)):=
    List.mem_filter.mpr ⟨mem_iff_mem_toKeyList.mp hx,decide_eq_true hxR⟩
  rw [hnil] at hx_in
  simp at hx_in
private theorem asn_countLE_step {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (i:Fin m) :
    countLE asn.Lm (asn.treeAt i.succ) + (if (asn.opsR i).isPop then 1 else 0) =
      countLE asn.Lm (asn.treeAt i.castSucc) + opInsLE asn.Lm (asn.opsR i):=by
  classical
  have hstep_eq:asn.treeAt i.succ = (asn.opsR i).step (asn.treeAt i.castSucc):=
    dequeSeq_step asn.T0 asn.opsR i
  have hbst:(asn.treeAt i.castSucc).IsBST:=asn.hBST i.castSucc
  have hval:=asn.hValidR i
  change (asn.opsR i).Valid (asn.treeAt i.castSucc) at hval
  cases hop:asn.opsR i with
  | push q =>
    rw [hop] at hstep_eq
    simp only [DequeOp.step,SplayTree.push,DequeOp.isPop,Bool.false_eq_true,↓reduceIte,
      opInsLE,countLE,hstep_eq,toKeyList,List.nil_append]
    by_cases hq:q ≤ asn.Lm <;> simp [hq]
  | inject q =>
    rw [hop] at hstep_eq
    simp only [DequeOp.step,SplayTree.inject,DequeOp.isPop,Bool.false_eq_true,↓reduceIte,
      opInsLE,countLE,hstep_eq,toKeyList,List.append_nil,List.filter_append,List.filter_cons,
      List.filter_nil,List.length_append]
    by_cases hq:q ≤ asn.Lm <;> simp [hq]
  | pop =>
    rw [hop] at hstep_eq hval
    have hne:asn.treeAt i.castSucc ≠ .nil:=hval
    obtain ⟨xMin,hxMin,_,_,_,_,htkl,_,_,_⟩:=pop_spec_poly (asn.treeAt i.castSucc) hbst hne
    have hxL:xMin ≤ asn.Lm:=
      asn_pop_min_le_Lm asn i (by simp [hop,DequeOp.isPop]) xMin hxMin
    simp only [DequeOp.step] at hstep_eq
    simp only [DequeOp.isPop,↓reduceIte,opInsLE,countLE]
    rw [htkl,← hstep_eq]
    simp only [List.filter_cons,hxL,decide_true,↓reduceIte,List.length_cons]
  | eject =>
    rw [hop] at hstep_eq hval
    have hne:asn.treeAt i.castSucc ≠ .nil:=hval
    obtain ⟨zMax,hzMax,_,_,_,_,htkl,_,_,_⟩:=
      eject_spec_poly (asn.treeAt i.castSucc) hbst hne
    have hzR:asn.Rm ≤ zMax:=
      asn_eject_max_ge_Rm asn i (by simp [hop,DequeOp.isEject]) zMax hzMax
    have hnotL:¬(zMax ≤ asn.Lm):=
      fun h => not_lt_of_ge (le_trans hzR h) asn.hLmRm
    simp only [DequeOp.step] at hstep_eq
    simp only [DequeOp.isPop,Bool.false_eq_true,↓reduceIte,opInsLE,countLE]
    rw [htkl,← hstep_eq]
    simp [List.filter_append,hnotL]
private theorem asn_countGE_step {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) (i:Fin m) :
    countGE asn.Rm (asn.treeAt i.succ) + (if (asn.opsR i).isEject then 1 else 0) =
      countGE asn.Rm (asn.treeAt i.castSucc) + opInsGE asn.Rm (asn.opsR i):=by
  classical
  have hstep_eq:asn.treeAt i.succ = (asn.opsR i).step (asn.treeAt i.castSucc):=
    dequeSeq_step asn.T0 asn.opsR i
  have hbst:(asn.treeAt i.castSucc).IsBST:=asn.hBST i.castSucc
  have hval:=asn.hValidR i
  change (asn.opsR i).Valid (asn.treeAt i.castSucc) at hval
  cases hop:asn.opsR i with
  | push q =>
    rw [hop] at hstep_eq
    simp only [DequeOp.step,SplayTree.push,DequeOp.isEject,Bool.false_eq_true,↓reduceIte,
      opInsGE,countGE,hstep_eq,toKeyList,List.nil_append]
    by_cases hq:asn.Rm ≤ q <;> simp [hq]
  | inject q =>
    rw [hop] at hstep_eq
    simp only [DequeOp.step,SplayTree.inject,DequeOp.isEject,Bool.false_eq_true,↓reduceIte,
      opInsGE,countGE,hstep_eq,toKeyList,List.append_nil,List.filter_append,List.filter_cons,
      List.filter_nil,List.length_append]
    by_cases hq:asn.Rm ≤ q <;> simp [hq]
  | pop =>
    rw [hop] at hstep_eq hval
    have hne:asn.treeAt i.castSucc ≠ .nil:=hval
    obtain ⟨xMin,hxMin,_,_,_,_,htkl,_,_,_⟩:=pop_spec_poly (asn.treeAt i.castSucc) hbst hne
    have hxL:xMin ≤ asn.Lm:=
      asn_pop_min_le_Lm asn i (by simp [hop,DequeOp.isPop]) xMin hxMin
    have hnotR:¬(asn.Rm ≤ xMin):=
      fun h => not_lt_of_ge (le_trans h hxL) asn.hLmRm
    simp only [DequeOp.step] at hstep_eq
    simp only [DequeOp.isEject,Bool.false_eq_true,↓reduceIte,opInsGE,countGE]
    rw [htkl,← hstep_eq]
    simp [hnotR]
  | eject =>
    rw [hop] at hstep_eq hval
    have hne:asn.treeAt i.castSucc ≠ .nil:=hval
    obtain ⟨zMax,hzMax,_,_,_,_,htkl,_,_,_⟩:=
      eject_spec_poly (asn.treeAt i.castSucc) hbst hne
    have hzR:asn.Rm ≤ zMax:=
      asn_eject_max_ge_Rm asn i (by simp [hop,DequeOp.isEject]) zMax hzMax
    simp only [DequeOp.step] at hstep_eq
    simp only [DequeOp.isEject,↓reduceIte,opInsGE,countGE]
    rw [htkl,← hstep_eq]
    simp only [List.filter_append,List.filter_cons,List.filter_nil,
      hzR,decide_true,↓reduceIte,List.length_append,List.length_singleton]
private theorem asn_countLE_last_zero {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) :
    countLE asn.Lm (asn.treeAt (Fin.last m)) = 0:=by
  classical
  unfold countLE
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro x hx
  simp only [decide_eq_true_eq]
  intro hxL
  have hmem:x ∈ keyFinset (dequeSeq asn.T0 asn.opsR (Fin.last m)):=
    (mem_keyFinset_iff _ _).mpr (mem_iff_mem_toKeyList.mpr hx)
  rw [asn.hSurviving] at hmem
  exact not_lt_of_ge hxL (Finset.mem_filter.mp hmem).2.1
private theorem asn_countGE_last_zero {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) :
    countGE asn.Rm (asn.treeAt (Fin.last m)) = 0:=by
  classical
  unfold countGE
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro x hx
  simp only [decide_eq_true_eq]
  intro hxR
  have hmem:x ∈ keyFinset (dequeSeq asn.T0 asn.opsR (Fin.last m)):=
    (mem_keyFinset_iff _ _).mpr (mem_iff_mem_toKeyList.mpr hx)
  rw [asn.hSurviving] at hmem
  exact not_lt_of_ge hxR (Finset.mem_filter.mp hmem).2.2
private theorem asn_total_countLE {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) :
    countLE asn.Lm (asn.treeAt 0) + ∑ i:Fin m,opInsLE asn.Lm (asn.opsR i) =
      popCount ops:=by
  have hsum:=Finset.sum_congr (rfl:(Finset.univ:Finset (Fin m)) = Finset.univ)
    (fun i _ => asn_countLE_step asn i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  have htel:=sum_fin_telescope_nat (fun t => countLE asn.Lm (asn.treeAt t))
  have hlast:=asn_countLE_last_zero asn
  have hpop_sum:∑ i:Fin m,(if (asn.opsR i).isPop then 1 else 0) = popCount ops:=by
    simp only [popCount,Finset.card_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [asn_isPop_eq asn i]
  omega
private theorem asn_total_countGE {α:Type} [LinearOrder α] {m:ℕ}
    {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops) :
    countGE asn.Rm (asn.treeAt 0) + ∑ i:Fin m,opInsGE asn.Rm (asn.opsR i) =
      ejectCount ops:=by
  have hsum:=Finset.sum_congr (rfl:(Finset.univ:Finset (Fin m)) = Finset.univ)
    (fun i _ => asn_countGE_step asn i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  have htel:=sum_fin_telescope_nat (fun t => countGE asn.Rm (asn.treeAt t))
  have hlast:=asn_countGE_last_zero asn
  have hej_sum:∑ i:Fin m,(if (asn.opsR i).isEject then 1 else 0) = ejectCount ops:=by
    simp only [ejectCount,Finset.card_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [asn_isEject_eq asn i]
  omega
theorem lem_3_4_spine_accounting (h_3_1:Ty_lem_3_1) (h_3_2:Ty_lem_3_2)
    {α:Type} [LinearOrder α] (n m:ℕ)
    (init:BST α) (ops:Fin m → DequeOp α)
    (hn:init.tree.num_nodes = n) (hValid:ValidDequeSeq init.tree ops)
    (asn:ThreeWayKeyAssignment init ops) :
    dequeSequenceCost init.tree ops ≤
      2 * (asn.cPopU:ℝ) + 2 * (asn.cEjectW:ℝ) + 9 * ((n:ℝ) + (m:ℝ)) ∧
    asn.ejectInducedLeftRotsOnU ≤ 2 * popCount ops - 2 ∧
    asn.popInducedRightRotsOnW ≤ 2 * ejectCount ops - 2 ∧
    (∀ i:Fin m,(asn.opsR i).isEject →
      let pairs:=(open Classical in
        (ejectCascadePairs (asn.treeAt i.castSucc)).filter
          (fun p => p.1 ∈ asn.VL ∧ p.2 ∈ asn.VL))
      (∀ p ∈ pairs,p.1 ∈ rightSpine (asn.U i.castSucc) ∧
        p.2 ∈ rightSpine (asn.U i.castSucc) ∧ p.2 < p.1) ∧
      asn.U i.succ = pairs.foldl (fun acc p => rotateLeftEdge acc p.1 p.2) (asn.U i.castSucc)) ∧
    (∀ i:Fin m,(asn.opsR i).isPop →
      let pairs:=(open Classical in
        (popCascadePairs (asn.treeAt i.castSucc)).filter
          (fun p => p.1 ∈ asn.VR ∧ p.2 ∈ asn.VR))
      (∀ p ∈ pairs,p.1 ∈ leftSpine (asn.W i.castSucc) ∧
        p.2 ∈ leftSpine (asn.W i.castSucc) ∧ p.1 < p.2) ∧
      asn.W i.succ = pairs.foldl (fun acc p => rotateRightEdge acc p.1 p.2) (asn.W i.castSucc)):=by
  let _:=hValid
  classical
  let cPopStep:Fin m → ℕ:=fun i =>
    if (asn.opsR i).isPop then
      ((popCascadePairs (asn.treeAt i.castSucc)).filter
        (fun p => p.1 ∈ asn.VL ∧ p.2 ∈ asn.VL)).length
    else 0
  let cEjStep:Fin m → ℕ:=fun i =>
    if (asn.opsR i).isEject then
      ((ejectCascadePairs (asn.treeAt i.castSucc)).filter
        (fun p => p.1 ∈ asn.VR ∧ p.2 ∈ asn.VR)).length
    else 0
  let ejOnUStep:Fin m → ℕ:=fun i =>
    if (asn.opsR i).isEject then
      ((ejectCascadePairs (asn.treeAt i.castSucc)).filter
        (fun p => p.1 ∈ asn.VL ∧ p.2 ∈ asn.VL)).length
    else 0
  let popOnWStep:Fin m → ℕ:=fun i =>
    if (asn.opsR i).isPop then
      ((popCascadePairs (asn.treeAt i.castSucc)).filter
        (fun p => p.1 ∈ asn.VR ∧ p.2 ∈ asn.VR)).length
    else 0
  have hstep_cost:∀ i:Fin m,
      (asn.opsR i).cost (asn.treeAt i.castSucc) +
        2 * (spinePot asn.Lm asn.Rm (asn.treeAt i.succ):ℝ) -
        2 * (spinePot asn.Lm asn.Rm (asn.treeAt i.castSucc):ℝ) ≤
      2 * (cPopStep i:ℝ) + 2 * (cEjStep i:ℝ) + 9:=by
    intro i
    have hstep_eq:asn.treeAt i.succ = (asn.opsR i).step (asn.treeAt i.castSucc):=
      dequeSeq_step asn.T0 asn.opsR i
    have hbst:(asn.treeAt i.castSucc).IsBST:=asn.hBST i.castSucc
    have hval:(asn.opsR i).Valid (asn.treeAt i.castSucc):=asn.hValidR i
    cases hop:asn.opsR i with
    | push q =>
      rw [hop] at hstep_eq
      have hpot:=(push_pot_and_spines asn.hLmRm (asn.treeAt i.castSucc) q).1
      have hpot_r:(spinePot asn.Lm asn.Rm (SplayTree.push (asn.treeAt i.castSucc) q):ℝ) ≤
          (spinePot asn.Lm asn.Rm (asn.treeAt i.castSucc):ℝ) + 2:=by exact_mod_cast hpot
      simp only [cPopStep,cEjStep,hop,DequeOp.isPop,DequeOp.isEject,
        Bool.false_eq_true,↓reduceIte,Nat.cast_zero,DequeOp.cost,hstep_eq,DequeOp.step]
      linarith
    | inject q =>
      rw [hop] at hstep_eq
      have hpot:=(inject_pot_and_spines asn.hLmRm (asn.treeAt i.castSucc) q).1
      have hpot_r:(spinePot asn.Lm asn.Rm (SplayTree.inject (asn.treeAt i.castSucc) q):ℝ) ≤
          (spinePot asn.Lm asn.Rm (asn.treeAt i.castSucc):ℝ) + 2:=by exact_mod_cast hpot
      simp only [cPopStep,cEjStep,hop,DequeOp.isPop,DequeOp.isEject,
        Bool.false_eq_true,↓reduceIte,Nat.cast_zero,DequeOp.cost,hstep_eq,DequeOp.step]
      linarith
    | pop =>
      rw [hop] at hstep_eq hval
      have hmin:∀ xMin:ℝ,(asn.treeAt i.castSucc).minKey? = some xMin → xMin ≤ asn.Lm:=
        fun xMin hx => asn_pop_min_le_Lm asn i (by simp [hop,DequeOp.isPop]) xMin hx
      have hacc:=(pop_step_accounting h_3_1 h_3_2 asn.hLmRm
        (asn.treeAt i.castSucc) hbst hval hmin).1
      have hpairs_eq :
          ((popCascadePairs (asn.treeAt i.castSucc)).filter
            (fun p => p.1 ∈ asn.VL ∧ p.2 ∈ asn.VL)).length =
          ((popCascadePairs (asn.treeAt i.castSucc)).filter
            (fun p => decide (p.1 ≤ asn.Lm ∧ p.2 ≤ asn.Lm))).length:=
        congrArg List.length (asn_popPairs_VL_eq asn i.castSucc)
      simp only [cPopStep,cEjStep,hop,DequeOp.isPop,DequeOp.isEject,
        Bool.false_eq_true,↓reduceIte,Nat.cast_zero,DequeOp.cost,hstep_eq,DequeOp.step,
        hpairs_eq]
      linarith
    | eject =>
      rw [hop] at hstep_eq hval
      have hmax:∀ zMax:ℝ,(asn.treeAt i.castSucc).maxKey? = some zMax → asn.Rm ≤ zMax:=
        fun zMax hz => asn_eject_max_ge_Rm asn i (by simp [hop,DequeOp.isEject]) zMax hz
      have hacc:=(eject_step_accounting h_3_1 h_3_2 asn.hLmRm
        (asn.treeAt i.castSucc) hbst hval hmax).1
      have hpairs_eq :
          ((ejectCascadePairs (asn.treeAt i.castSucc)).filter
            (fun p => p.1 ∈ asn.VR ∧ p.2 ∈ asn.VR)).length =
          ((ejectCascadePairs (asn.treeAt i.castSucc)).filter
            (fun p => decide (asn.Rm ≤ p.1 ∧ asn.Rm ≤ p.2))).length:=
        congrArg List.length (asn_ejPairs_VR_eq asn i.castSucc)
      simp only [cPopStep,cEjStep,hop,DequeOp.isPop,DequeOp.isEject,
        Bool.false_eq_true,↓reduceIte,Nat.cast_zero,DequeOp.cost,hstep_eq,DequeOp.step,
        hpairs_eq]
      linarith
  have hpart1:dequeSequenceCost init.tree ops ≤
      2 * (asn.cPopU:ℝ) + 2 * (asn.cEjectW:ℝ) + 9 * ((n:ℝ) + (m:ℝ)):=by
    rw [← asn.hCost]
    have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hstep_cost i)
    have hlhs:∑ i:Fin m,
        ((asn.opsR i).cost (asn.treeAt i.castSucc) +
          2 * (spinePot asn.Lm asn.Rm (asn.treeAt i.succ):ℝ) -
          2 * (spinePot asn.Lm asn.Rm (asn.treeAt i.castSucc):ℝ)) =
        dequeSequenceCost asn.T0 asn.opsR +
          (2 * (spinePot asn.Lm asn.Rm (asn.treeAt (Fin.last m)):ℝ) -
            2 * (spinePot asn.Lm asn.Rm asn.T0:ℝ)):=by
      have htel:=sum_fin_telescope_real
        (fun t => 2 * (spinePot asn.Lm asn.Rm (asn.treeAt t):ℝ))
      have hcost_def:dequeSequenceCost asn.T0 asn.opsR =
          ∑ i:Fin m,(asn.opsR i).cost (asn.treeAt i.castSucc):=rfl
      have hsplit:∑ i:Fin m,
          ((asn.opsR i).cost (asn.treeAt i.castSucc) +
            2 * (spinePot asn.Lm asn.Rm (asn.treeAt i.succ):ℝ) -
            2 * (spinePot asn.Lm asn.Rm (asn.treeAt i.castSucc):ℝ)) =
          (∑ i:Fin m,(asn.opsR i).cost (asn.treeAt i.castSucc)) +
          ∑ i:Fin m,
            (2 * (spinePot asn.Lm asn.Rm (asn.treeAt i.succ):ℝ) -
              2 * (spinePot asn.Lm asn.Rm (asn.treeAt i.castSucc):ℝ)):=by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      have h0_eq:asn.treeAt 0 = asn.T0:=rfl
      rw [hsplit,← hcost_def]
      rw [h0_eq] at htel
      linarith
    have hrhs:∑ i:Fin m,(2 * (cPopStep i:ℝ) + 2 * (cEjStep i:ℝ) + 9) =
        2 * (asn.cPopU:ℝ) + 2 * (asn.cEjectW:ℝ) + 9 * (m:ℝ):=by
      have hcPop_eq:(asn.cPopU:ℝ) = ∑ i:Fin m,(cPopStep i:ℝ):=by
        unfold ThreeWayKeyAssignment.cPopU
        push_cast
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [cPopStep]
        split_ifs <;> simp
      have hcEj_eq:(asn.cEjectW:ℝ) = ∑ i:Fin m,(cEjStep i:ℝ):=by
        unfold ThreeWayKeyAssignment.cEjectW
        push_cast
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [cEjStep]
        split_ifs <;> simp
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        ← Finset.mul_sum,← Finset.mul_sum,hcPop_eq,hcEj_eq]
      simp [Finset.card_univ,Fintype.card_fin,mul_comm]
    have hpot0:(spinePot asn.Lm asn.Rm asn.T0:ℝ) ≤ 2 * (n:ℝ):=by
      exact_mod_cast asn_init_pot_le h_3_1 hn asn
    have hpot_last:(0:ℝ) ≤ (spinePot asn.Lm asn.Rm (asn.treeAt (Fin.last m)):ℝ):=
      Nat.cast_nonneg _
    have hn_nonneg:(0:ℝ) ≤ (n:ℝ):=Nat.cast_nonneg _
    linarith
  have hpart2_ej_struct:∀ i:Fin m,(asn.opsR i).isEject →
      let pairs:=(ejectCascadePairs (asn.treeAt i.castSucc)).filter
        (fun p => p.1 ∈ asn.VL ∧ p.2 ∈ asn.VL)
      (∀ p ∈ pairs,p.1 ∈ rightSpine (asn.U i.castSucc) ∧
        p.2 ∈ rightSpine (asn.U i.castSucc) ∧ p.2 < p.1) ∧
      asn.U i.succ = pairs.foldl (fun acc p => rotateLeftEdge acc p.1 p.2) (asn.U i.castSucc):=by
    intro i hej
    have hstep_eq:asn.treeAt i.succ = (asn.opsR i).step (asn.treeAt i.castSucc):=
      dequeSeq_step asn.T0 asn.opsR i
    have hbst:(asn.treeAt i.castSucc).IsBST:=asn.hBST i.castSucc
    have hval:(asn.opsR i).Valid (asn.treeAt i.castSucc):=asn.hValidR i
    cases hop:asn.opsR i with
    | push _ => simp [hop,DequeOp.isEject] at hej
    | inject _ => simp [hop,DequeOp.isEject] at hej
    | pop => simp [hop,DequeOp.isEject] at hej
    | eject =>
      rw [hop] at hstep_eq hval
      have hmax:∀ zMax:ℝ,(asn.treeAt i.castSucc).maxKey? = some zMax → asn.Rm ≤ zMax:=
        fun zMax hz => asn_eject_max_ge_Rm asn i hej zMax hz
      obtain ⟨_,_,_,_,h5,h6⟩:=eject_step_accounting h_3_1 h_3_2 asn.hLmRm
        (asn.treeAt i.castSucc) hbst hval hmax
      have hpairs_eq :
          (ejectCascadePairs (asn.treeAt i.castSucc)).filter
            (fun p => p.1 ∈ asn.VL ∧ p.2 ∈ asn.VL) =
          (ejectCascadePairs (asn.treeAt i.castSucc)).filter
            (fun p => decide (p.1 ≤ asn.Lm ∧ p.2 ≤ asn.Lm)):=
        asn_ejPairs_VL_eq asn i.castSucc
      dsimp only
      rw [hpairs_eq]
      refine ⟨h5,?_⟩
      unfold ThreeWayKeyAssignment.U
      rw [hstep_eq]
      exact h6
  have hpart2_pop_struct:∀ i:Fin m,(asn.opsR i).isPop →
      let pairs:=(popCascadePairs (asn.treeAt i.castSucc)).filter
        (fun p => p.1 ∈ asn.VR ∧ p.2 ∈ asn.VR)
      (∀ p ∈ pairs,p.1 ∈ leftSpine (asn.W i.castSucc) ∧
        p.2 ∈ leftSpine (asn.W i.castSucc) ∧ p.1 < p.2) ∧
      asn.W i.succ = pairs.foldl (fun acc p => rotateRightEdge acc p.1 p.2) (asn.W i.castSucc):=by
    intro i hpop
    have hstep_eq:asn.treeAt i.succ = (asn.opsR i).step (asn.treeAt i.castSucc):=
      dequeSeq_step asn.T0 asn.opsR i
    have hbst:(asn.treeAt i.castSucc).IsBST:=asn.hBST i.castSucc
    have hval:(asn.opsR i).Valid (asn.treeAt i.castSucc):=asn.hValidR i
    cases hop:asn.opsR i with
    | push _ => simp [hop,DequeOp.isPop] at hpop
    | inject _ => simp [hop,DequeOp.isPop] at hpop
    | eject => simp [hop,DequeOp.isPop] at hpop
    | pop =>
      rw [hop] at hstep_eq hval
      have hmin:∀ xMin:ℝ,(asn.treeAt i.castSucc).minKey? = some xMin → xMin ≤ asn.Lm:=
        fun xMin hx => asn_pop_min_le_Lm asn i hpop xMin hx
      obtain ⟨_,_,_,_,h5,h6⟩:=pop_step_accounting h_3_1 h_3_2 asn.hLmRm
        (asn.treeAt i.castSucc) hbst hval hmin
      have hpairs_eq :
          (popCascadePairs (asn.treeAt i.castSucc)).filter
            (fun p => p.1 ∈ asn.VR ∧ p.2 ∈ asn.VR) =
          (popCascadePairs (asn.treeAt i.castSucc)).filter
            (fun p => decide (asn.Rm ≤ p.1 ∧ asn.Rm ≤ p.2)):=
        asn_popPairs_VR_eq asn i.castSucc
      dsimp only
      rw [hpairs_eq]
      refine ⟨h5,?_⟩
      unfold ThreeWayKeyAssignment.W
      rw [hstep_eq]
      exact h6
  have hrsU_step:∀ i:Fin m,
      (rightSpine (asn.U i.succ)).length + ejOnUStep i ≤
        (rightSpine (asn.U i.castSucc)).length + opInsLE asn.Lm (asn.opsR i) +
          (if (asn.opsR i).isPop then 1 else 0):=by
    intro i
    have hstep_eq:asn.treeAt i.succ = (asn.opsR i).step (asn.treeAt i.castSucc):=
      dequeSeq_step asn.T0 asn.opsR i
    have hbst:(asn.treeAt i.castSucc).IsBST:=asn.hBST i.castSucc
    have hval:(asn.opsR i).Valid (asn.treeAt i.castSucc):=asn.hValidR i
    unfold ThreeWayKeyAssignment.U
    cases hop:asn.opsR i with
    | push q =>
      rw [hop] at hstep_eq
      have h:=(push_pot_and_spines asn.hLmRm (asn.treeAt i.castSucc) q).2.1
      simp only [ejOnUStep,hop,DequeOp.isEject,DequeOp.isPop,Bool.false_eq_true,
        ↓reduceIte,opInsLE,hstep_eq,DequeOp.step]
      omega
    | inject q =>
      rw [hop] at hstep_eq
      have h:=(inject_pot_and_spines asn.hLmRm (asn.treeAt i.castSucc) q).2.1
      simp only [ejOnUStep,hop,DequeOp.isEject,DequeOp.isPop,Bool.false_eq_true,
        ↓reduceIte,opInsLE,hstep_eq,DequeOp.step]
      omega
    | pop =>
      rw [hop] at hstep_eq hval
      have hmin:∀ xMin:ℝ,(asn.treeAt i.castSucc).minKey? = some xMin → xMin ≤ asn.Lm:=
        fun xMin hx => asn_pop_min_le_Lm asn i (by simp [hop,DequeOp.isPop]) xMin hx
      have h:=(pop_step_accounting h_3_1 h_3_2 asn.hLmRm
        (asn.treeAt i.castSucc) hbst hval hmin).2.2.1
      simp only [ejOnUStep,hop,DequeOp.isEject,DequeOp.isPop,Bool.false_eq_true,
        ↓reduceIte,opInsLE,hstep_eq,DequeOp.step]
      omega
    | eject =>
      rw [hop] at hstep_eq hval
      have hmax:∀ zMax:ℝ,(asn.treeAt i.castSucc).maxKey? = some zMax → asn.Rm ≤ zMax:=
        fun zMax hz => asn_eject_max_ge_Rm asn i (by simp [hop,DequeOp.isEject]) zMax hz
      have h:=(eject_step_accounting h_3_1 h_3_2 asn.hLmRm
        (asn.treeAt i.castSucc) hbst hval hmax).2.2.2.1
      have hpairs_eq :
          ((ejectCascadePairs (asn.treeAt i.castSucc)).filter
            (fun p => p.1 ∈ asn.VL ∧ p.2 ∈ asn.VL)).length =
          ((ejectCascadePairs (asn.treeAt i.castSucc)).filter
            (fun p => decide (p.1 ≤ asn.Lm ∧ p.2 ≤ asn.Lm))).length:=
        congrArg List.length (asn_ejPairs_VL_eq asn i.castSucc)
      simp only [ejOnUStep,hop,DequeOp.isEject,DequeOp.isPop,Bool.false_eq_true,
        ↓reduceIte,opInsLE,hstep_eq,DequeOp.step,hpairs_eq]
      omega
  have hlsW_step:∀ i:Fin m,
      (leftSpine (asn.W i.succ)).length + popOnWStep i ≤
        (leftSpine (asn.W i.castSucc)).length + opInsGE asn.Rm (asn.opsR i) +
          (if (asn.opsR i).isEject then 1 else 0):=by
    intro i
    have hstep_eq:asn.treeAt i.succ = (asn.opsR i).step (asn.treeAt i.castSucc):=
      dequeSeq_step asn.T0 asn.opsR i
    have hbst:(asn.treeAt i.castSucc).IsBST:=asn.hBST i.castSucc
    have hval:(asn.opsR i).Valid (asn.treeAt i.castSucc):=asn.hValidR i
    unfold ThreeWayKeyAssignment.W
    cases hop:asn.opsR i with
    | push q =>
      rw [hop] at hstep_eq
      have h:=(push_pot_and_spines asn.hLmRm (asn.treeAt i.castSucc) q).2.2
      simp only [popOnWStep,hop,DequeOp.isPop,DequeOp.isEject,Bool.false_eq_true,
        ↓reduceIte,opInsGE,hstep_eq,DequeOp.step]
      omega
    | inject q =>
      rw [hop] at hstep_eq
      have h:=(inject_pot_and_spines asn.hLmRm (asn.treeAt i.castSucc) q).2.2
      simp only [popOnWStep,hop,DequeOp.isPop,DequeOp.isEject,Bool.false_eq_true,
        ↓reduceIte,opInsGE,hstep_eq,DequeOp.step]
      omega
    | pop =>
      rw [hop] at hstep_eq hval
      have hmin:∀ xMin:ℝ,(asn.treeAt i.castSucc).minKey? = some xMin → xMin ≤ asn.Lm:=
        fun xMin hx => asn_pop_min_le_Lm asn i (by simp [hop,DequeOp.isPop]) xMin hx
      have h:=(pop_step_accounting h_3_1 h_3_2 asn.hLmRm
        (asn.treeAt i.castSucc) hbst hval hmin).2.2.2.1
      have hpairs_eq :
          ((popCascadePairs (asn.treeAt i.castSucc)).filter
            (fun p => p.1 ∈ asn.VR ∧ p.2 ∈ asn.VR)).length =
          ((popCascadePairs (asn.treeAt i.castSucc)).filter
            (fun p => decide (asn.Rm ≤ p.1 ∧ asn.Rm ≤ p.2))).length:=
        congrArg List.length (asn_popPairs_VR_eq asn i.castSucc)
      simp only [popOnWStep,hop,DequeOp.isPop,DequeOp.isEject,Bool.false_eq_true,
        ↓reduceIte,opInsGE,hstep_eq,DequeOp.step,hpairs_eq]
      omega
    | eject =>
      rw [hop] at hstep_eq hval
      have hmax:∀ zMax:ℝ,(asn.treeAt i.castSucc).maxKey? = some zMax → asn.Rm ≤ zMax:=
        fun zMax hz => asn_eject_max_ge_Rm asn i (by simp [hop,DequeOp.isEject]) zMax hz
      have h:=(eject_step_accounting h_3_1 h_3_2 asn.hLmRm
        (asn.treeAt i.castSucc) hbst hval hmax).2.2.1
      simp only [popOnWStep,hop,DequeOp.isPop,DequeOp.isEject,Bool.false_eq_true,
        ↓reduceIte,opInsGE,hstep_eq,DequeOp.step]
      omega
  have hejOnU_eq:asn.ejectInducedLeftRotsOnU = ∑ i:Fin m,ejOnUStep i:=rfl
  have hrsU0_le:(rightSpine (asn.U 0)).length ≤ countLE asn.Lm (asn.treeAt 0):=
    le_trans (rightSpine_length_le_num_nodes _)
      (restrictTree_Iic_nodes_le_countLE h_3_1 (asn.treeAt 0) asn.Lm (asn.hBST 0))
  have htotLE:=asn_total_countLE asn
  have hpart2a:asn.ejectInducedLeftRotsOnU ≤ 2 * popCount ops - 2:=by
    rw [hejOnU_eq]
    let PopIdx:Finset (Fin m):=Finset.univ.filter (fun i => (asn.opsR i).isPop)
    have hPopIdx_card:PopIdx.card = popCount ops:=by
      simp only [PopIdx,popCount]
      congr 1
      ext i
      simp [asn_isPop_eq asn i]
    by_cases hPop_empty:PopIdx = ∅
    · have hdL0:popCount ops = 0:=by
        rw [← hPopIdx_card,hPop_empty,Finset.card_empty]
      have hpop_sum0:∑ i:Fin m,(if (asn.opsR i).isPop then 1 else 0) = 0:=by
        rw [← Finset.card_filter]
        change PopIdx.card = 0
        rw [hPopIdx_card,hdL0]
      have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hrsU_step i)
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
        hpop_sum0] at hsum
      have htel:=sum_fin_telescope_nat (fun t => (rightSpine (asn.U t)).length)
      omega
    · have hPop_ne:PopIdx.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hPop_empty
      let iStar:Fin m:=PopIdx.max' hPop_ne
      have hiStar_mem:iStar ∈ PopIdx:=Finset.max'_mem PopIdx hPop_ne
      have hiStar_pop:(asn.opsR iStar).isPop = true:=(Finset.mem_filter.mp hiStar_mem).2
      have hno_pop_after:∀ j:Fin m,iStar.succ ≤ j.castSucc → (asn.opsR j).isPop = false:=by
        intro j hle
        have hlt:iStar < j:=Fin.lt_def.mpr (Fin.le_def.mp hle)
        by_contra htr
        simp only [Bool.not_eq_false] at htr
        have hj_in:j ∈ PopIdx:=Finset.mem_filter.mpr ⟨Finset.mem_univ j,htr⟩
        exact not_lt_of_ge (Finset.le_max' PopIdx j hj_in) hlt
      have hmono:∀ j:Fin m,iStar.succ ≤ j.castSucc →
          countLE asn.Lm (asn.treeAt j.castSucc) ≤ countLE asn.Lm (asn.treeAt j.succ):=by
        intro j hle
        have hstep_c:=asn_countLE_step asn j
        have hnp:=hno_pop_after j hle
        rw [hnp] at hstep_c
        simp only [Bool.false_eq_true,↓reduceIte] at hstep_c
        omega
      have hc_zero_after:countLE asn.Lm (asn.treeAt iStar.succ) = 0:=by
        have hle:=fin_mono_from (fun t => countLE asn.Lm (asn.treeAt t)) iStar.succ hmono
          (Fin.last m) (Fin.le_last _)
        have hlast:=asn_countLE_last_zero asn
        omega
      have hU_succ_nil:asn.U iStar.succ = .nil:=
        restrictTree_Iic_eq_nil_of_countLE_zero _ _ hc_zero_after
      have hU_cs_ne:asn.U iStar.castSucc ≠ .nil:=by
        have hbst:(asn.treeAt iStar.castSucc).IsBST:=asn.hBST iStar.castSucc
        have hval:(asn.opsR iStar).Valid (asn.treeAt iStar.castSucc):=asn.hValidR iStar
        cases hop:asn.opsR iStar with
        | push _ => simp [hop,DequeOp.isPop] at hiStar_pop
        | inject _ => simp [hop,DequeOp.isPop] at hiStar_pop
        | eject => simp [hop,DequeOp.isPop] at hiStar_pop
        | pop =>
          rw [hop] at hval
          have hmin:∀ xMin:ℝ,(asn.treeAt iStar.castSucc).minKey? = some xMin → xMin ≤ asn.Lm:=
            fun xMin hx => asn_pop_min_le_Lm asn iStar hiStar_pop xMin hx
          exact (pop_step_accounting h_3_1 h_3_2 asn.hLmRm
            (asn.treeAt iStar.castSucc) hbst hval hmin).2.1
      have hrs_cs_pos:1 ≤ (rightSpine (asn.U iStar.castSucc)).length:=by
        have hne_list:rightSpine (asn.U iStar.castSucc) ≠ []:=
          mt (rightSpine_eq_nil_iff _).mp hU_cs_ne
        exact Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr hne_list)
      have hrs_succ_zero:(rightSpine (asn.U iStar.succ)).length = 0:=by
        simp [hU_succ_nil,rightSpine]
      have hstar_step :
          (rightSpine (asn.U iStar.succ)).length + ejOnUStep iStar + 1 ≤
            (rightSpine (asn.U iStar.castSucc)).length + opInsLE asn.Lm (asn.opsR iStar):=by
        have h0:ejOnUStep iStar = 0:=by
          cases hop:asn.opsR iStar <;>
            simp [ejOnUStep,hop,DequeOp.isPop,DequeOp.isEject] at hiStar_pop ⊢
        omega
      have hrsU_step':∀ i:Fin m,
          (rightSpine (asn.U i.succ)).length + ejOnUStep i + (if i = iStar then 1 else 0) ≤
            (rightSpine (asn.U i.castSucc)).length + opInsLE asn.Lm (asn.opsR i) +
              (if (asn.opsR i).isPop ∧ i ≠ iStar then 1 else 0):=by
        intro i
        by_cases hi:i = iStar
        · subst hi
          simp only [↓reduceIte,ne_eq,not_true_eq_false,and_false]
          omega
        · have h:=hrsU_step i
          simp only [hi,↓reduceIte,ne_eq,not_false_eq_true,and_true]
          exact h
      have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hrsU_step' i)
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
      have hsum_iStar:∑ i:Fin m,(if i = iStar then 1 else 0) = 1:=by
        simp [Finset.mem_univ]
      have hsum_pop_minus :
          ∑ i:Fin m,(if (asn.opsR i).isPop ∧ i ≠ iStar then 1 else 0) + 1 = popCount ops:=by
        have hfilt_eq:Finset.univ.filter (fun i:Fin m => (asn.opsR i).isPop ∧ i ≠ iStar) =
            PopIdx.erase iStar:=by
          ext i; simp [PopIdx,and_comm]
        rw [← Finset.card_filter,hfilt_eq,Finset.card_erase_add_one hiStar_mem,hPopIdx_card]
      have htel:=sum_fin_telescope_nat (fun t => (rightSpine (asn.U t)).length)
      omega
  have hpopOnW_eq:asn.popInducedRightRotsOnW = ∑ i:Fin m,popOnWStep i:=rfl
  have hlsW0_le:(leftSpine (asn.W 0)).length ≤ countGE asn.Rm (asn.treeAt 0):=
    le_trans (leftSpine_length_le_num_nodes _)
      (restrictTree_Ici_nodes_le_countGE h_3_1 (asn.treeAt 0) asn.Rm (asn.hBST 0))
  have htotGE:=asn_total_countGE asn
  have hpart2b:asn.popInducedRightRotsOnW ≤ 2 * ejectCount ops - 2:=by
    rw [hpopOnW_eq]
    let EjIdx:Finset (Fin m):=Finset.univ.filter (fun i => (asn.opsR i).isEject)
    have hEjIdx_card:EjIdx.card = ejectCount ops:=by
      simp only [EjIdx,ejectCount]
      congr 1
      ext i
      simp [asn_isEject_eq asn i]
    by_cases hEj_empty:EjIdx = ∅
    · have hdR0:ejectCount ops = 0:=by
        rw [← hEjIdx_card,hEj_empty,Finset.card_empty]
      have hej_sum0:∑ i:Fin m,(if (asn.opsR i).isEject then 1 else 0) = 0:=by
        rw [← Finset.card_filter]
        change EjIdx.card = 0
        rw [hEjIdx_card,hdR0]
      have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hlsW_step i)
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
        hej_sum0] at hsum
      have htel:=sum_fin_telescope_nat (fun t => (leftSpine (asn.W t)).length)
      omega
    · have hEj_ne:EjIdx.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hEj_empty
      let jStar:Fin m:=EjIdx.max' hEj_ne
      have hjStar_mem:jStar ∈ EjIdx:=Finset.max'_mem EjIdx hEj_ne
      have hjStar_ej:(asn.opsR jStar).isEject = true:=(Finset.mem_filter.mp hjStar_mem).2
      have hno_ej_after:∀ j:Fin m,jStar.succ ≤ j.castSucc → (asn.opsR j).isEject = false:=by
        intro j hle
        have hlt:jStar < j:=Fin.lt_def.mpr (Fin.le_def.mp hle)
        by_contra htr
        simp only [Bool.not_eq_false] at htr
        have hj_in:j ∈ EjIdx:=Finset.mem_filter.mpr ⟨Finset.mem_univ j,htr⟩
        exact not_lt_of_ge (Finset.le_max' EjIdx j hj_in) hlt
      have hmono:∀ j:Fin m,jStar.succ ≤ j.castSucc →
          countGE asn.Rm (asn.treeAt j.castSucc) ≤ countGE asn.Rm (asn.treeAt j.succ):=by
        intro j hle
        have hstep_c:=asn_countGE_step asn j
        have hne_ej:=hno_ej_after j hle
        rw [hne_ej] at hstep_c
        simp only [Bool.false_eq_true,↓reduceIte] at hstep_c
        omega
      have hc_zero_after:countGE asn.Rm (asn.treeAt jStar.succ) = 0:=by
        have hle:=fin_mono_from (fun t => countGE asn.Rm (asn.treeAt t)) jStar.succ hmono
          (Fin.last m) (Fin.le_last _)
        have hlast:=asn_countGE_last_zero asn
        omega
      have hW_succ_nil:asn.W jStar.succ = .nil:=
        restrictTree_Ici_eq_nil_of_countGE_zero _ _ hc_zero_after
      have hW_cs_ne:asn.W jStar.castSucc ≠ .nil:=by
        have hbst:(asn.treeAt jStar.castSucc).IsBST:=asn.hBST jStar.castSucc
        have hval:(asn.opsR jStar).Valid (asn.treeAt jStar.castSucc):=asn.hValidR jStar
        cases hop:asn.opsR jStar with
        | push _ => simp [hop,DequeOp.isEject] at hjStar_ej
        | inject _ => simp [hop,DequeOp.isEject] at hjStar_ej
        | pop => simp [hop,DequeOp.isEject] at hjStar_ej
        | eject =>
          rw [hop] at hval
          have hmax:∀ zMax:ℝ,(asn.treeAt jStar.castSucc).maxKey? = some zMax → asn.Rm ≤ zMax:=
            fun zMax hz => asn_eject_max_ge_Rm asn jStar hjStar_ej zMax hz
          exact (eject_step_accounting h_3_1 h_3_2 asn.hLmRm
            (asn.treeAt jStar.castSucc) hbst hval hmax).2.1
      have hls_cs_pos:1 ≤ (leftSpine (asn.W jStar.castSucc)).length:=by
        have hne_list:leftSpine (asn.W jStar.castSucc) ≠ []:=
          mt (leftSpine_eq_nil_iff _).mp hW_cs_ne
        exact Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr hne_list)
      have hls_succ_zero:(leftSpine (asn.W jStar.succ)).length = 0:=by
        simp [hW_succ_nil,leftSpine]
      have hstar_step :
          (leftSpine (asn.W jStar.succ)).length + popOnWStep jStar + 1 ≤
            (leftSpine (asn.W jStar.castSucc)).length + opInsGE asn.Rm (asn.opsR jStar):=by
        have h0:popOnWStep jStar = 0:=by
          cases hop:asn.opsR jStar <;>
            simp [popOnWStep,hop,DequeOp.isPop,DequeOp.isEject] at hjStar_ej ⊢
        omega
      have hlsW_step':∀ i:Fin m,
          (leftSpine (asn.W i.succ)).length + popOnWStep i + (if i = jStar then 1 else 0) ≤
            (leftSpine (asn.W i.castSucc)).length + opInsGE asn.Rm (asn.opsR i) +
              (if (asn.opsR i).isEject ∧ i ≠ jStar then 1 else 0):=by
        intro i
        by_cases hi:i = jStar
        · subst hi
          simp only [↓reduceIte,ne_eq,not_true_eq_false,and_false]
          omega
        · have h:=hlsW_step i
          simp only [hi,↓reduceIte,ne_eq,not_false_eq_true,and_true]
          exact h
      have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hlsW_step' i)
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
      have hsum_jStar:∑ i:Fin m,(if i = jStar then 1 else 0) = 1:=by
        simp [Finset.mem_univ]
      have hsum_ej_minus :
          ∑ i:Fin m,(if (asn.opsR i).isEject ∧ i ≠ jStar then 1 else 0) + 1 = ejectCount ops:=by
        have hfilt_eq:Finset.univ.filter (fun i:Fin m => (asn.opsR i).isEject ∧ i ≠ jStar) =
            EjIdx.erase jStar:=by
          ext i; simp [EjIdx,and_comm]
        rw [← Finset.card_filter,hfilt_eq,Finset.card_erase_add_one hjStar_mem,hEjIdx_card]
      have htel:=sum_fin_telescope_nat (fun t => (leftSpine (asn.W t)).length)
      omega
  exact ⟨hpart1,hpart2a,hpart2b,hpart2_ej_struct,hpart2_pop_struct⟩
end Solution.KeyAssignmentSpine
end
/- BEGIN source module Splay.CompilerPinnedCosts -/
section
variable {α β γ:Type _}
namespace DequeSplay.RightCompiler.Pinned
open SplayTree
open Solution.EmptyingMod1.EmptyingSimInternal
open Solution.KeyAssignmentSpine Solution.BSTProjections
abbrev NativeArmBound:Prop:=
  ∀ {α:Type} [LinearOrder α] {m:Nat} {init:BST α} {ops:Fin m → DequeOp α}
    (asn:ThreeWayKeyAssignment init ops),
    ∃w,NativeRun .nil w .nil ∧ w.length≤29*popCount ops ∧
      asn.cPopU≤ nativeCost .nil w ∧ ∀x,Op.pushMax x∉w
theorem two_words_of_arm (arm:NativeArmBound) {α:Type} [LinearOrder α]
    {m:Nat} (init:BST α) (ops:Fin m→ DequeOp α)
    (valid:ValidDequeSeq init.tree ops) :
    ∃wl wr,NativeRun .nil wl .nil ∧ NativeRun .nil wr .nil ∧
      (∀x,Op.pushMax x∉wl) ∧ (∀x,Op.pushMax x∉wr) ∧
      wl.length≤29*popCount ops ∧ wr.length≤29*ejectCount ops ∧
      dequeSequenceCost init.tree ops ≤
        2*(nativeCost .nil wl:ℝ)+2*(nativeCost .nil wr:ℝ)+
          9*((init.tree.num_nodes:ℝ)+(m:ℝ)):=by
  obtain ⟨asn,_⟩:=lem_3_3_nested_keys init ops valid
  obtain ⟨wl,runL,lenL,paidL,minL⟩:=arm asn
  obtain ⟨mirrored,opsR,asnR,_,countR,paidR⟩:=PinnedDual.assignment init ops asn valid
  obtain ⟨wr,runR,lenR,feeR,minR⟩:=arm asnR
  rw [countR] at lenR
  rw [paidR] at feeR
  have done:=(lem_3_4_spine_accounting
    (@lem_3_1_bst_projection) (@lem_3_2_cascade_equiv)
    init.tree.num_nodes m init ops rfl valid asn).1
  have hl:(asn.cPopU:ℝ)≤(nativeCost .nil wl:ℝ):=by exact_mod_cast paidL
  have hr:(asn.cEjectW:ℝ)≤(nativeCost .nil wr:ℝ):=by exact_mod_cast feeR
  exact ⟨wl,wr,runL,runR,minL,minR,lenL,lenR,by linarith⟩
end DequeSplay.RightCompiler.Pinned
end
/- BEGIN source module Splay.CompilerPinnedDeque -/
section
variable {α β γ:Type _}
namespace DequeSplay.RightCompiler.Pinned
open SplayTree Solution.BSTProjections
theorem native_arm:NativeArmBound:=fun asn=> arm (@lem_3_2_cascade_equiv) asn
theorem physical_deque_words {α:Type} [LinearOrder α] {m:Nat}
    (init:BST α) (ops:Fin m→ DequeOp α) (valid:ValidDequeSeq init.tree ops) :
    ∃wl wr,NativeRun .nil wl .nil ∧ NativeRun .nil wr .nil ∧
      (∀x,Op.pushMax x∉wl) ∧ (∀x,Op.pushMax x∉wr) ∧
      wl.length≤29*popCount ops ∧ wr.length≤29*ejectCount ops ∧
      dequeSequenceCost init.tree ops ≤
        2*(nativeCost .nil wl:ℝ)+2*(nativeCost .nil wr:ℝ)+
          9*((init.tree.num_nodes:ℝ)+(m:ℝ)):=
  two_words_of_arm native_arm init ops valid
end DequeSplay.RightCompiler.Pinned
end
/- BEGIN source module Splay.LinearTransfer -/
section
variable {α β γ:Type _}
namespace DequeSplay.RightCompiler.Pinned
open SplayTree
theorem linear_by_deletions {C:Nat} (native:∀ H:Trace,H.cost ≤ C*H.n)
    {α:Type} [LinearOrder α] {m:Nat} (init:BST α) (ops:Fin m → DequeOp α)
    (valid:ValidDequeSeq init.tree ops) :
    dequeSequenceCost init.tree ops ≤ 9*((init.tree.num_nodes:ℝ)+(m:ℝ)) +
      (58*(C:ℝ))*((popCount ops:ℝ)+(ejectCount ops:ℝ)):=by
  obtain ⟨wl,wr,rl,rr,_,_,ll,lr,account⟩:=physical_deque_words init ops valid
  have word (w:List Op) (run:NativeRun .nil w .nil) :
      nativeCost .nil w ≤ C*w.length:=by
    have fee:=native (DeathClock.lift run)
    rwa [DeathClock.lift_cost,DeathClock.lift_length] at fee
  have pl:(nativeCost .nil wl:ℝ) ≤ (C:ℝ)*(29*(popCount ops:ℝ)):=by
    exact_mod_cast (word _ rl).trans (Nat.mul_le_mul_left C ll)
  have pr:(nativeCost .nil wr:ℝ) ≤ (C:ℝ)*(29*(ejectCount ops:ℝ)):=by
    exact_mod_cast (word _ rr).trans (Nat.mul_le_mul_left C lr)
  linarith
theorem linear_of_native
    (native:∃ C:Nat,∀ H:Trace,H.cost ≤ C*H.n) :
    ∃ C:ℝ,0< C ∧ ∀ {α:Type} [LinearOrder α] (n m:Nat)
      (init:BST α) (ops:Fin m → DequeOp α),
      init.tree.num_nodes=n → ValidDequeSeq init.tree ops →
      dequeSequenceCost init.tree ops ≤ C*((n:ℝ)+(m:ℝ)):=by
  obtain ⟨C,bound⟩:=native
  refine ⟨9+58*(C:ℝ),by positivity,?_⟩
  intro α inst n m init ops nodes valid
  have fee:=linear_by_deletions bound init ops valid
  rw [nodes] at fee
  have count:(popCount ops:ℝ)+(ejectCount ops:ℝ) ≤ (m:ℝ):=by
    exact_mod_cast Solution.EmptyingMod1.EmptyingSimInternal.popCount_add_ejectCount_le ops
  have total:(popCount ops:ℝ)+(ejectCount ops:ℝ) ≤ (n:ℝ)+(m:ℝ):=
    count.trans (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  linarith [mul_le_mul_of_nonneg_left total (by positivity:(0:ℝ) ≤ 58*(C:ℝ))]
end DequeSplay.RightCompiler.Pinned
end
/- BEGIN source module Splay.LinearDeque -/
section
variable {α β γ:Type _}
/- The deque conjecture for ordinary bottom-up Splay. The constant is
uniform over all ordered key types, initial tree shapes and operation words.
The input definitions are those in the pinned MWYZ Challenge.MainDefinitions. -/
namespace DequeSplay
open SplayTree
theorem ordinary_deque_linear :
    ∃ C:ℝ,0< C ∧ ∀ {α:Type} [LinearOrder α] (n m:Nat)
      (init:BST α) (ops:Fin m → DequeOp α),
      init.tree.num_nodes=n → ValidDequeSeq init.tree ops →
      dequeSequenceCost init.tree ops ≤ C*((n:ℝ)+(m:ℝ)):=
  RightCompiler.Pinned.linear_of_native Trace.native_linear
end DequeSplay
end


namespace DequeBridge
open TCS500.Full.D
def toBinary : SearchTree → BinaryTree Int
  | .nil => .nil
  | .node l x r => .node x (toBinary l) (toBinary r)
end DequeBridge

namespace DequeBridge
open TCS500.Full.D TCS500.Full.D.SearchTree
open SplayTree

private theorem node_pairwise {l r : SearchTree} {k : Int}
    (hs : (node l k r).inorder.Pairwise (· < ·)) :
    l.inorder.Pairwise (· < ·) ∧ r.inorder.Pairwise (· < ·) ∧
    (∀ x ∈ l.inorder, x < k) ∧ (∀ x ∈ r.inorder, k < x) := by
  simp [inorder, List.pairwise_append, List.append_assoc] at hs
  aesop

theorem sorted_left {l r : SearchTree} {k : Int}
    (hs : (node l k r).inorder.Pairwise (· < ·)) :
    l.inorder.Pairwise (· < ·) := (node_pairwise hs).1
theorem sorted_right {l r : SearchTree} {k : Int}
    (hs : (node l k r).inorder.Pairwise (· < ·)) :
    r.inorder.Pairwise (· < ·) := (node_pairwise hs).2.1
theorem left_lt {l r : SearchTree} {k x : Int}
    (hs : (node l k r).inorder.Pairwise (· < ·)) (hx : x ∈ l.inorder) :
    x < k := (node_pairwise hs).2.2.1 x hx
theorem right_gt {l r : SearchTree} {k x : Int}
    (hs : (node l k r).inorder.Pairwise (· < ·)) (hx : x ∈ r.inorder) :
    k < x := (node_pairwise hs).2.2.2 x hx

private theorem mem_root (l r : SearchTree) (k : Int) : k ∈ (node l k r).inorder := by
  simp [inorder]
private theorem mem_l {l r : SearchTree} {k x : Int} (h : x ∈ l.inorder) :
    x ∈ (node l k r).inorder := by simp [inorder, h]
private theorem mem_r {l r : SearchTree} {k x : Int} (h : x ∈ r.inorder) :
    x ∈ (node l k r).inorder := by simp [inorder, h]

theorem mem_toBinary {x : Int} {t : SearchTree} :
    x ∈ toBinary t ↔ x ∈ t.inorder := by
  induction t with
  | nil =>
    constructor
    · intro h
      cases h
    · simp [inorder]
  | node l k r il ir =>
    change BinaryTree.Mem x (.node k (toBinary l) (toBinary r)) ↔ _
    simp only [inorder, List.mem_append, List.mem_singleton]
    constructor
    · intro h
      cases h with
      | here => exact Or.inl (Or.inr rfl)
      | left hl => exact Or.inl (Or.inl (il.mp hl))
      | right hr => exact Or.inr (ir.mp hr)
    · rintro ((hl | rfl) | hr)
      · exact .left (il.mpr hl)
      · exact .here
      · exact .right (ir.mpr hr)

theorem nodes_toBinary (t : SearchTree) :
    (toBinary t).num_nodes = t.inorder.length := by
  induction t with
  | nil => rfl
  | node l k r il ir =>
    simp [toBinary, BinaryTree.num_nodes, inorder, il, ir, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc]

private theorem aux_bst (t : SearchTree) (lb ub : Option Int)
    (hs : t.inorder.Pairwise (· < ·))
    (hlo : ∀ x ∈ t.inorder, lb.elim True (· < x))
    (hhi : ∀ x ∈ t.inorder, ub.elim True (x < ·)) :
    (toBinary t).IsBSTAux lb ub := by
  induction t generalizing lb ub with
  | nil => exact .nil .. 
  | node l k r il ir =>
    exact .node (hlo k (mem_root l r k)) (hhi k (mem_root l r k))
      (il _ _ (sorted_left hs) (fun x hx => hlo x (mem_l hx)) (fun _ hx => left_lt hs hx))
      (ir _ _ (sorted_right hs) (fun _ hx => right_gt hs hx) (fun x hx => hhi x (mem_r hx)))

theorem initial_bst {t : SearchTree} (hs : t.inorder.Pairwise (· < ·)) :
    (toBinary t).IsBST := aux_bst t none none hs (by simp) (by simp)

private theorem put_inorder {t u : SearchTree} (h : t.inorder = u.inorder) (c : Ctx) :
    (c.put t).inorder = (c.put u).inorder := by
  induction c with
  | hole => exact h
  | left c p r ih => simp only [Ctx.put, inorder, ih]
  | right l p c ih => simp only [Ctx.put, inorder, ih]

theorem lift_inorder {x : Int} {t u : SearchTree} {a : Nat} (h : Lift x t a u) :
    t.inorder = u.inorder := by
  cases h <;> first | (apply put_inorder; simp [inorder, List.append_assoc]) |
    simp [inorder, List.append_assoc]

theorem serve_inorder {x : Int} {t u : SearchTree} {a : Nat} (h : Serve x t a u) :
    t.inorder = u.inorder := by
  induction h with
  | done => rfl
  | more step _ ih => exact (lift_inorder step).trans ih

theorem deque_sorted {t u : SearchTree} {c : Nat} (h : Deque t c u)
    (hs : t.inorder.Pairwise (· < ·)) : u.inorder.Pairwise (· < ·) := by
  cases h with
  | insMin x h => simpa [inorder, hs] using h
  | insMax x h => simpa [inorder, List.pairwise_append, hs] using h
  | delMin he h => rw [serve_inorder h] at hs; exact sorted_right hs
  | delMax he h => rw [serve_inorder h] at hs; exact sorted_left hs


private theorem mem_node_split {l r : SearchTree} {k x : Int} :
    x ∈ (node l k r).inorder ↔ x ∈ l.inorder ∨ x = k ∨ x ∈ r.inorder := by
  simp [inorder]

private theorem min_descent {t : SearchTree} {x : Int} (hs : t.inorder.Pairwise (· < ·))
    (hm : x ∈ t.inorder) (he : ∀ y ∈ t.inorder, x ≤ y) :
    (toBinary t).minKey? = some x ∧ ∀ acc : List (Frame Int),
      ∃ l r p, descend.go x (toBinary t) acc = (.node x l r, p) ∧
        p.length = t.leftDepth + acc.length := by
  induction t with
  | nil => simp [inorder] at hm
  | node l k r il ir =>
    cases l with
    | nil =>
      have hxk : x = k := by
        by_contra h
        have hr : x ∈ r.inorder := by simpa [inorder, h] using hm
        exact (not_lt_of_ge (he k (mem_root .nil r k))) (right_gt hs hr)
      subst k
      exact ⟨rfl, fun acc => ⟨.nil, toBinary r, acc, by simp [toBinary, descend.go], by simp [leftDepth]⟩⟩
    | node ll y lr =>
      have hk : x < k := lt_of_le_of_lt (he y (mem_l (mem_root ll lr y)))
        (left_lt hs (mem_root ll lr y))
      have hl : x ∈ (node ll y lr).inorder := by
        rcases mem_node_split.mp hm with h | h | h
        · exact h
        · omega
        · have := right_gt hs h
          omega
      obtain ⟨mk, dep⟩ := il (sorted_left hs) hl (fun z hz => he z (mem_l hz))
      constructor
      · change (BinaryTree.node k (toBinary (node ll y lr)) (toBinary r)).minKey? = some x
        rw [BinaryTree.minKey?, mk]
      · intro acc
        obtain ⟨l', r', p, eqp, len⟩ :=
          dep ({dir := .L, key := k, sibling := toBinary r} :: acc)
        refine ⟨l', r', p, ?_, ?_⟩
        · change descend.go x (.node k (toBinary (node ll y lr)) (toBinary r)) acc = _
          rwa [descend.go, if_neg (ne_of_lt hk), if_pos hk]
        · simpa [leftDepth, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using len

theorem min_facts {t : SearchTree} {x : Int} (hs : t.inorder.Pairwise (· < ·))
    (hm : x ∈ t.inorder) (he : ∀ y ∈ t.inorder, x ≤ y) :
    (toBinary t).minKey? = some x ∧ splay.cost (toBinary t) x = (t.leftDepth : ℝ) := by
  obtain ⟨key, dep⟩ := min_descent hs hm he
  obtain ⟨l, r, p, eqp, len⟩ := dep []
  exact ⟨key, by simp [splay.cost, descend, eqp, len]⟩

private theorem max_descent {t : SearchTree} {x : Int} (hs : t.inorder.Pairwise (· < ·))
    (hm : x ∈ t.inorder) (he : ∀ y ∈ t.inorder, y ≤ x) :
    (toBinary t).maxKey? = some x ∧ ∀ acc : List (Frame Int),
      ∃ l r p, descend.go x (toBinary t) acc = (.node x l r, p) ∧
        p.length = t.rightDepth + acc.length := by
  induction t with
  | nil => simp [inorder] at hm
  | node l k r il ir =>
    cases r with
    | nil =>
      have hxk : x = k := by
        by_contra h
        have hl : x ∈ l.inorder := by simpa [inorder, h] using hm
        exact (not_lt_of_ge (he k (mem_root l .nil k))) (left_lt hs hl)
      subst k
      exact ⟨rfl, fun acc => ⟨toBinary l, .nil, acc, by simp [toBinary, descend.go], by simp [rightDepth]⟩⟩
    | node rl y rr =>
      have hk : k < x := lt_of_lt_of_le (right_gt hs (mem_root rl rr y))
        (he y (mem_r (mem_root rl rr y)))
      have hr : x ∈ (node rl y rr).inorder := by
        rcases mem_node_split.mp hm with h | h | h
        · have := left_lt hs h
          omega
        · omega
        · exact h
      obtain ⟨mk, dep⟩ := ir (sorted_right hs) hr (fun z hz => he z (mem_r hz))
      constructor
      · change (BinaryTree.node k (toBinary l) (toBinary (node rl y rr))).maxKey? = some x
        rw [BinaryTree.maxKey?, mk]
      · intro acc
        obtain ⟨l', r', p, eqp, len⟩ :=
          dep ({dir := .R, key := k, sibling := toBinary l} :: acc)
        refine ⟨l', r', p, ?_, ?_⟩
        · change descend.go x (.node k (toBinary l) (toBinary (node rl y rr))) acc = _
          rwa [descend.go, if_neg (ne_of_gt hk), if_neg (not_lt_of_ge hk.le)]
        · simpa [rightDepth, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using len

theorem max_facts {t : SearchTree} {x : Int} (hs : t.inorder.Pairwise (· < ·))
    (hm : x ∈ t.inorder) (he : ∀ y ∈ t.inorder, y ≤ x) :
    (toBinary t).maxKey? = some x ∧ splay.cost (toBinary t) x = (t.rightDepth : ℝ) := by
  obtain ⟨key, dep⟩ := max_descent hs hm he
  obtain ⟨l, r, p, eqp, len⟩ := dep []
  exact ⟨key, by simp [splay.cost, descend, eqp, len]⟩
end DequeBridge

namespace DequeBridge
open TCS500.Full.D TCS500.Full.D.SearchTree SplayTree

/-- Turn an Atlas hole context into the parent frames, deepest first. -/
private def framesFrom : Ctx → List (Frame Int) → List (Frame Int)
  | .hole, tail => tail
  | .left c k r, tail => framesFrom c (⟨.L, k, toBinary r⟩ :: tail)
  | .right l k c, tail => framesFrom c (⟨.R, k, toBinary l⟩ :: tail)

private theorem ctxMem (c : Ctx) {t : SearchTree} {x : Int} (hx : x ∈ t.inorder) :
    x ∈ (c.put t).inorder := by
  induction c with
  | hole => exact hx
  | left c k r ih => simp [Ctx.put, inorder, ih]
  | right l k c ih => simp [Ctx.put, inorder, ih]

private theorem ctxOrdered (c : Ctx) {t : SearchTree}
    (h : (c.put t).inorder.Pairwise (· < ·)) : t.inorder.Pairwise (· < ·) := by
  induction c with
  | hole => exact h
  | left c k r ih => exact ih (sorted_left h)
  | right l k c ih => exact ih (sorted_right h)

private theorem descendCtx (c : Ctx) (t : SearchTree) (x : Int)
    (hx : x ∈ t.inorder) (h : (c.put t).inorder.Pairwise (· < ·))
    (acc : List (Frame Int)) :
    descend.go x (toBinary (c.put t)) acc = descend.go x (toBinary t) (framesFrom c acc) := by
  induction c generalizing acc with
  | hole => rfl
  | left c k r ih =>
    have hlt : x < k := left_lt h (ctxMem c hx)
    simpa only [Ctx.put, toBinary, descend.go, if_neg (ne_of_lt hlt), if_pos hlt, framesFrom]
      using ih (sorted_left h) (⟨.L, k, toBinary r⟩ :: acc)
  | right l k c ih =>
    have hgt : k < x := right_gt h (ctxMem c hx)
    simpa only [Ctx.put, toBinary, descend.go, if_neg (ne_of_gt hgt), if_neg (not_lt.mpr hgt.le),
      framesFrom] using ih (sorted_right h) (⟨.R, k, toBinary l⟩ :: acc)

/-- Expose the two innermost frames separately from the untouched outer context. -/
private theorem atFocus (c d : Ctx) (l : SearchTree) (x : Int) (r : SearchTree)
    (ord : (c.put (d.put (.node l x r))).inorder.Pairwise (· < ·)) :
    splay (toBinary (c.put (d.put (.node l x r)))) x =
      splayUp (toBinary (.node l x r)) (framesFrom d (framesFrom c [])) ∧
    splay.cost (toBinary (c.put (d.put (.node l x r)))) x =
      ((framesFrom d (framesFrom c [])).length : ℝ) := by
  have hx : x ∈ (node l x r).inorder := by simp [inorder]
  have hd : descend (toBinary (c.put (d.put (.node l x r)))) x =
      (toBinary (.node l x r), framesFrom d (framesFrom c [])) := by
    unfold descend
    rw [descendCtx c _ _ (ctxMem d hx) ord, descendCtx d _ _ hx (ctxOrdered c ord)]
    simp [toBinary, descend.go]
  simp [splay, splay.cost, hd, toBinary]

private theorem lift_correct {x : Int} {t u : SearchTree} {a : Nat}
    (h : Lift x t a u) (ord : t.inorder.Pairwise (· < ·)) :
    splay (toBinary t) x = splay (toBinary u) x ∧
    splay.cost (toBinary t) x = (a : ℝ) + splay.cost (toBinary u) x := by
  have ord' : u.inorder.Pairwise (· < ·) := lift_inorder h ▸ ord
  cases h with
  | zigR a b d y =>
    have A := atFocus .hole (.left .hole y d) a x b ord
    have B := atFocus .hole .hole a x (node b y d) ord'
    simp only [Ctx.put] at A B
    rw [A.1, A.2, B.1, B.2]
    exact ⟨rfl, by norm_num [framesFrom]⟩
  | zigL a b d y =>
    have A := atFocus .hole (.right a y .hole) b x d ord
    have B := atFocus .hole .hole (node a y b) x d ord'
    simp only [Ctx.put] at A B
    rw [A.1, A.2, B.1, B.2]
    exact ⟨rfl, by norm_num [framesFrom]⟩
  | ll c a b h d y z =>
    have A := atFocus c (.left (.left .hole y h) z d) a x b ord
    have B := atFocus c .hole a x (node b y (node h z d)) ord'
    simp only [Ctx.put] at A B
    rw [A.1, A.2, B.1, B.2]
    exact ⟨rfl, by simp [framesFrom]; ring⟩
  | rr c a b h d y z =>
    have A := atFocus c (.right a z (.right b y .hole)) h x d ord
    have B := atFocus c .hole (node (node a z b) y h) x d ord'
    simp only [Ctx.put] at A B
    rw [A.1, A.2, B.1, B.2]
    exact ⟨rfl, by simp [framesFrom]; ring⟩
  | lr c a b h d y z =>
    have A := atFocus c (.left (.right a y .hole) z d) b x h ord
    have B := atFocus c .hole (node a y b) x (node h z d) ord'
    simp only [Ctx.put] at A B
    rw [A.1, A.2, B.1, B.2]
    exact ⟨rfl, by simp [framesFrom]; ring⟩
  | rl c a b h d y z =>
    have A := atFocus c (.right a z (.left .hole y d)) b x h ord
    have B := atFocus c .hole (node a z b) x (node h y d) ord'
    simp only [Ctx.put] at A B
    rw [A.1, A.2, B.1, B.2]
    exact ⟨rfl, by simp [framesFrom]; ring⟩

theorem serve_correct {x : Int} {t v : SearchTree} {a : Nat}
    (h : Serve x t a v) (ord : t.inorder.Pairwise (· < ·)) :
    splay (toBinary t) x = toBinary v ∧ splay.cost (toBinary t) x = (a : ℝ) := by
  induction h with
  | done t ht =>
    obtain ⟨l, r, rfl⟩ := ht
    simpa [Ctx.put, framesFrom, splayUp] using atFocus .hole .hole l x r ord
  | more hl hs ih =>
    obtain ⟨same, cost⟩ := lift_correct hl ord
    obtain ⟨finalTree, total⟩ := ih (lift_inorder hl ▸ ord)
    exact ⟨same.trans finalTree, by rw [cost, total, Nat.cast_add]⟩

end DequeBridge

namespace DequeBridge
open TCS500.Full.D TCS500.Full.D.SearchTree SplayTree

private theorem state_succ {m : Nat} (t : BinaryTree Int) (ops : Fin m → DequeOp Int)
    (i : Fin m) :
    dequeSeq t ops i.succ = (ops i).step (dequeSeq t ops i.castSucc) := by
  simp [dequeSeq, Fin.val_succ, i.isLt]

private theorem state_cons {m : Nat} (t : BinaryTree Int) (op : DequeOp Int)
    (ops : Fin m → DequeOp Int) (i : Fin (m + 1)) :
    dequeSeq t (Fin.cons op ops) i.succ = dequeSeq (op.step t) ops i := by
  induction i using Fin.induction with
  | zero => exact state_succ t (Fin.cons op ops) 0
  | succ j ih =>
    rw [state_succ t _ j.succ, state_succ (op.step t) _ j]
    change (ops j).step (dequeSeq t (Fin.cons op ops) j.castSucc.succ) = _
    rw [ih]

private theorem valid_cons {m : Nat} {t : BinaryTree Int} {op : DequeOp Int}
    {ops : Fin m → DequeOp Int} (hop : op.Valid t)
    (hops : ValidDequeSeq (op.step t) ops) : ValidDequeSeq t (Fin.cons op ops) := by
  intro i
  refine Fin.cases hop (fun j => ?_) i
  change (ops j).Valid (dequeSeq t (Fin.cons op ops) j.castSucc.succ)
  rw [state_cons]
  exact hops j

private theorem cost_cons {m : Nat} (t : BinaryTree Int) (op : DequeOp Int)
    (ops : Fin m → DequeOp Int) :
    dequeSequenceCost t (Fin.cons op ops) = op.cost t + dequeSequenceCost (op.step t) ops := by
  unfold dequeSequenceCost
  rw [Fin.sum_univ_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (ops i).cost (dequeSeq t (Fin.cons op ops) i.castSucc.succ) = _
  rw [state_cons]

private theorem translate_work
    (hstep : ∀ {t u : SearchTree} {a : Nat}, t.inorder.Pairwise (· < ·) → Deque t a u →
      u.inorder.Pairwise (· < ·) ∧ ∃ op : DequeOp Int, op.Valid (toBinary t) ∧
        op.step (toBinary t) = toBinary u ∧ (a : ℝ) ≤ 1 + 2 * op.cost (toBinary t))
    {t : SearchTree} {m w : Nat} (hw : Work t m w) (ht : t.inorder.Pairwise (· < ·)) :
    ∃ ops : Fin m → DequeOp Int, ValidDequeSeq (toBinary t) ops ∧
      (w : ℝ) ≤ m + 2 * dequeSequenceCost (toBinary t) ops := by
  induction hw with
  | nil => exact ⟨Fin.elim0, fun i => i.elim0, by simp [dequeSequenceCost]⟩
  | @step t u a m b hdeq _ ih =>
    obtain ⟨hu, op, hv, he, ha⟩ := hstep ht hdeq
    obtain ⟨ops, hvs, hb⟩ := ih hu
    refine ⟨Fin.cons op ops, valid_cons hv (he.symm ▸ hvs), ?_⟩
    rw [cost_cons, he]
    push_cast
    linarith

theorem transfer (hmodel : DequeBridgeRotationBound)
    (hbst : ∀ t : SearchTree, t.inorder.Pairwise (· < ·) → (toBinary t).IsBST)
    (hsize : ∀ t : SearchTree, (toBinary t).num_nodes = t.inorder.length)
    (hstep : ∀ {t u : SearchTree} {a : Nat}, t.inorder.Pairwise (· < ·) → Deque t a u →
      u.inorder.Pairwise (· < ·) ∧ ∃ op : DequeOp Int, op.Valid (toBinary t) ∧
        op.step (toBinary t) = toBinary u ∧ (a : ℝ) ≤ 1 + 2 * op.cost (toBinary t)) :
    dequeConjecture := by
  obtain ⟨C, _, hC⟩ := hmodel
  obtain ⟨K, hK⟩ := exists_nat_ge (1 + 2 * C)
  refine ⟨K, ?_⟩
  intro t ht m w hw
  obtain ⟨ops, hv, hcost⟩ := translate_work hstep hw ht
  have hbound := hC t.inorder.length m ⟨toBinary t, hbst t ht⟩ ops (hsize t) hv
  change dequeSequenceCost (toBinary t) ops ≤ C * ((t.inorder.length : ℝ) + m) at hbound
  have hn : (0 : ℝ) ≤ t.inorder.length := Nat.cast_nonneg _
  have hnm : (0 : ℝ) ≤ (t.inorder.length : ℝ) + m := by positivity
  have hlast := mul_le_mul_of_nonneg_right hK hnm
  have hscaled : (w : ℝ) ≤ (K : ℝ) * ((t.inorder.length : ℝ) + m) := by
    linarith
  exact_mod_cast hscaled

end DequeBridge

namespace DequeBridge
open TCS500.Full.D TCS500.Full.D.SearchTree SplayTree

theorem step_correct {t u : SearchTree} {a : Nat}
    (hs : t.inorder.Pairwise (· < ·)) (h : Deque t a u) :
    u.inorder.Pairwise (· < ·) ∧ ∃ op : DequeOp Int,
      op.Valid (toBinary t) ∧ op.step (toBinary t) = toBinary u ∧
        (a : ℝ) ≤ 1 + 2 * op.cost (toBinary t) := by
  refine ⟨deque_sorted h hs, ?_⟩
  cases h with
  | insMin x less =>
    refine ⟨.push x, ?_, rfl, ?_⟩
    · intro k hk
      exact less k (mem_toBinary.mp hk)
    · simp [DequeOp.cost]
  | insMax x less =>
    refine ⟨.inject x, ?_, rfl, ?_⟩
    · intro k hk
      exact less k (mem_toBinary.mp hk)
    · simp [DequeOp.cost]
  | @delMin x r a least serves =>
    have hx : x ∈ t.inorder := by rw [serve_inorder serves]; simp [SearchTree.inorder]
    obtain ⟨key, depth⟩ := min_facts hs hx least
    obtain ⟨shape, cost⟩ := serve_correct serves hs
    refine ⟨.pop, ?_, ?_, ?_⟩
    · change toBinary t ≠ .nil
      intro hnil
      simp [hnil, BinaryTree.minKey?] at key
    · simp [DequeOp.step, pop, key, shape, toBinary]
    · simp only [DequeOp.cost, popCost, key, Nat.cast_add, Nat.cast_one]
      linarith
  | @delMax x l a greatest serves =>
    have hx : x ∈ t.inorder := by rw [serve_inorder serves]; simp [SearchTree.inorder]
    obtain ⟨key, depth⟩ := max_facts hs hx greatest
    obtain ⟨shape, cost⟩ := serve_correct serves hs
    refine ⟨.eject, ?_, ?_, ?_⟩
    · change toBinary t ≠ .nil
      intro hnil
      simp [hnil, BinaryTree.maxKey?] at key
    · simp [DequeOp.step, eject, key, shape, toBinary]
    · simp only [DequeOp.cost, ejectCost, key, Nat.cast_add, Nat.cast_one]
      linarith
end DequeBridge

theorem solution : TCS500.Full.D.dequeConjecture :=
  DequeBridge.transfer DequeSplay.ordinary_deque_linear
    (fun _ hs => DequeBridge.initial_bst hs) DequeBridge.nodes_toBinary
    DequeBridge.step_correct
