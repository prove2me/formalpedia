-- Prove2me | Definitions.hex_68.hex_d0.Def_TCS500_D_Structures
-- name    : TCS500_D_Structures
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:33.892288+00:00
-- url     : https://prove2.me/theorems/68d0607e-29df-5a47-b201-4faea2d1d6fb
-- title:
--   TCS500 · Parallel and external-memory algorithms and discrete structures
-- statement:
--   Defines parallel and external-memory computation, finite lattice and query models, random satisfiability, and finite-string predicates.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0013, TCS-0505, TCS-0651, TCS-4876, TCS-6380, TCS-6513, TCS-6619, TCS-6645, TCS-6667, TCS-6669, TCS-7169, TCS-7322, TCS-7328, TCS-7375, TCS-7497.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/RandomSAT.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Strings.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/ParallelExtra.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/StructuresExtra.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Lattices.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/QueryComputation.lean

import Definitions.hex_d0.hex_d0.Def_TCS500_B_Quantum
import Definitions.hex_be.hex_0b.Def_TCS500_D_Interaction
import Definitions.hex_23.hex_24.Def_TCS500_D_Strings

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupD/RandomSAT.lean -/
section
namespace TCS500.Full.D
open scoped Classical BigOperators
noncomputable section
def satSuccess (k n : Nat) (α : ℝ) (M : Machine) (K d : Nat) :=
  let m := ⌊α*n⌋₊
  let L := Fin n × Bool
  let lim := K*(n+m*k*(n.log2+2)+(code n).length+(code k).length+(code m).length+1)^d
  let samp := Fin m → Fin k → L
  let enc := fun (F : samp) => code n ++ code k ++ code m ++
    (List.ofFn (fun i => (List.ofFn (fun j => (F i j).2 :: binWidth (n.log2+1) (F i j).1.val)).flatten)).flatten
  let ok := fun (a : samp × (Fin lim → Bool)) => ∃ v : Fin n → Bool,
    run M lim a.2 (initial M (enc a.1))=some (true,List.ofFn v) ∧ ∀ i, ∃ j, v (a.1 i j).1=(a.1 i j).2
  (countTrue ok:ℝ)/Fintype.card (samp × (Fin lim → Bool))
def satDensity (k : Nat) := sSup {α : ℝ | 0≤α ∧ ∃ (M : Machine) (K d : Nat), ∀ ε : ℝ, 0<ε →
  ∃ N : Nat, ∀ n ≥ max 1 N, 1-ε ≤ satSuccess k n α M K d}
def randomSatThreshold := ∀ ε : ℝ, 0<ε → ∃ K : Nat, ∀ k ≥ max 3 K,
  |satDensity k / ((2:ℝ)^k * Real.log k / k)-1|<ε
def suffixErrors {a} (x y : List (Fin a)) (j : Nat) := ((x.drop j).zip (y.drop j)).countP (fun t => t.1≠t.2)
def explicitTreeCodes := ∃ (q : Nat) (δ α : ℝ) (E D : Machine) (K k : Nat) (enc : Nat → Bits → List (Fin q)),
  2≤q ∧ 0<δ ∧ δ<1 ∧ 0<α ∧ α<δ/2 ∧ ∀ N : Nat, 1≤N →
  let send := fun (v : List (Fin q)) => v.flatMap (fun i => binWidth ((q-1).log2+1) i.val)
  let header := List.replicate N true ++ [false]
  (∀ x : Bits, x.length≤N → (enc N x).length=x.length ∧
    (∀ j ≤ x.length, enc N (x.take j)=(enc N x).take j) ∧
    detRun E (header++x) (K*(N+1)^k)=some (true,send (enc N x))) ∧
  (∀ (x y : Bits) (j : Nat), x.length=y.length → x.length≤N → j<x.length → x.take j=y.take j →
    x[j]?≠y[j]? → δ*(x.length-j:Nat) ≤ (suffixErrors (enc N x) (enc N y) j:ℝ)) ∧
  ∀ v : List (Fin q), 1≤v.length → v.length≤N → ∃ b out,
    detRun D (header++send v) (K*(N+1)^k)=some (b,out) ∧ (b=true → out.length=v.length) ∧
    ∀ x : Bits, x.length=v.length →
      (∀ j < v.length, (suffixErrors v (enc N x) j:ℝ) ≤ α*(v.length-j:Nat)) → b=true ∧ out=x
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/Strings.lean -/
section
namespace TCS500.Full.D
open scoped BigOperators Classical
abbrev Grammar := List (List (Sum Nat Nat))
def grammarEnc (g : Grammar) := seqCode (seqCode (fun a => match a with
  | .inl t => false :: code t | .inr j => true :: code (j+1))) g
def grammarCost (g : Grammar) := (g.map List.length).sum
def expansion (g : Grammar) := g.foldl (fun (prev : List (List Nat)) r =>
  prev ++ [r.flatMap (fun a => match a with | .inl t => [t] | .inr j => prev.getD j [])]) []
def generates (g : Grammar) (s : List Nat) :=
  g ≠ [] ∧ (expansion g).getLast? = some s ∧
  (∀ i : Fin g.length, g[i] ≠ [] ∧ ∀ a ∈ g[i], match a with
    | .inl t => 1 ≤ t ∧ t ≤ s.length | .inr j => j < i.val) ∧
  ∀ i : Fin g.length, Relation.ReflTransGen
    (fun (a b : Nat) => Sum.inr b ∈ g.getD a []) (g.length-1) i.val
def smallestGrammar := ∃ (C : Nat) (m : Machine) (K d : Nat), ∀ (s : List Nat),
  1 ≤ s.length → (∀ a ∈ s, 1 ≤ a ∧ a ≤ s.length) →
  let x := seqCode code s
  ∃ g : Grammar, detRun m x (K*(x.length+1)^d) = some (true,grammarEnc g) ∧ generates g s ∧
    ∀ h, generates h s → grammarCost g ≤ C*grammarCost h

def metricTable {a : Nat} (d : Option (Fin a) → Option (Fin a) → ℚ) :=
  ∀ x y, 0 ≤ d x y ∧ (d x y = 0 ↔ x = y) ∧ d x y = d y x ∧ ∀ z, d x z ≤ d x y + d y z
def symbol {a : Nat} : Option (Fin a) → Nat | none => 0 | some j => j.val+1
def alignOK {a k l : Nat} (s : Fin k → List (Fin a)) (A : Fin k → Fin l → Option (Fin a)) :=
  (∀ i, (List.ofFn (A i)).filterMap id = s i) ∧ ∀ j, ∃ i, A i j ≠ none
def alignCost {a k l : Nat} (d : Option (Fin a) → Option (Fin a) → ℚ) (A : Fin k → Fin l → Option (Fin a)) :=
  ∑ i, ∑ j, if i < j then ∑ c, d (A i c) (A j c) else 0
def alignment := ∃ (ε : ℚ) (m : Machine) (K e : Nat), 0<ε ∧ ε<1 ∧
  (∀ x, (detRun m x (K*(x.length+1)^e)).isSome) ∧ ∀ a k : Nat, 2 ≤ k →
  ∀ (s : Fin k → List (Fin a)) (d : Option (Fin a) → Option (Fin a) → ℚ), metricTable d →
  let syms := none :: ((List.finRange a).map some)
  let x := code a ++ seqCode (seqCode (fun i => code (i.val+1))) (List.ofFn s) ++
    syms.flatMap (fun i => syms.flatMap (fun j => ratCode (d i j)))
  ∃ (l : Nat) (A : Fin k → Fin l → Option (Fin a)), alignOK s A ∧
    detRun m x (K*(x.length+1)^e) = some (true, code l ++
      (List.finRange k).flatMap (fun i => (List.ofFn (fun j => code (symbol (A i j)))).flatten)) ∧
    ∀ v (B : Fin k → Fin v → Option (Fin a)), alignOK s B → alignCost d A ≤ (2-ε)*alignCost d B

def superWord (a : Nat) (s : List (List Nat)) (w : List Nat) :=
  (∀ j ∈ w, 1≤j ∧ j≤a) ∧ ∀ u ∈ s, ∃ b e : List Nat, w = b++u++e
def superstring := ∃ (m : Machine) (K d : Nat), ∀ a : Nat, 1≤a → ∀ s : List (List Nat),
  (∀ u ∈ s, ∀ j ∈ u, 1≤j ∧ j≤a) →
  let x := code a ++ seqCode (seqCode code) s
  ∃ w, superWord a s w ∧ detRun m x (K*(x.length+1)^d) = some (true,seqCode code w) ∧
    ∀ v, superWord a s v → w.length ≤ 2*v.length
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/ParallelExtra.lean -/
section
namespace TCS500.Full.D
namespace JoinMPC
noncomputable section
open scoped Classical BigOperators

structure Schema where
  v : Nat
  r : Nat
  edge : Fin r → Finset (Fin v)
  nonempty : 0 < v
  inhabitedEdges : ∀ i, (edge i).Nonempty
  covers : ∀ j, ∃ i, j ∈ edge i
def rho (Q : Schema) : ℝ := sInf {c | ∃ x : Fin Q.r → ℝ, (∀ i, 0 ≤ x i) ∧
  (∀ j, 1 ≤ ∑ i ∈ Finset.univ.filter (fun i => j ∈ Q.edge i), x i) ∧ c=∑ i, x i}
abbrev W (w : Nat) := Fin (2^w)
structure Row (Q : Schema) (w : Nat) where
  rel : Fin Q.r
  data : {j : Fin Q.v // j ∈ Q.edge rel} → W w
def rowCode {Q w} (s : Row Q w) : Bits := code s.rel.val ++
  (List.finRange Q.v).flatMap fun j => if h : j ∈ Q.edge s.rel then binWidth w (s.data ⟨j,h⟩).val else []
def tupleCode {v w} (x : Fin v → W w) := (List.ofFn fun i => binWidth w (x i).val).flatten
def isJoin {Q w} (db : List (Row Q w)) (x : Fin Q.v → W w) :=
  ∀ i, ∃ s ∈ db, s.rel=i ∧ ∀ j, s.data j=x j.val

/-- Outgoing packets are individually addressed words. Transmitting one extra
word for a sender/header gives equivalent load up to a fixed factor. Destination
labels, saved local state and local tuple emissions are all computed by one TM. -/
structure Reply where
  saved : Bits
  sends : List (Nat × Nat)
  emitted : List Bits
  halt : Bool
def repCode (r : Reply) := seqCode (fun b => [b]) r.saved ++
  seqCode (fun z => code z.1++code z.2) r.sends ++ seqCode (seqCode (fun b => [b])) r.emitted ++ [r.halt]
structure Program where
  M : AtlasA.TM
  act : Bits → (Nat → Bool) → Reply
  realizes : ∀ x coins, ∃ t r, M.exec x coins t (AtlasA.initial M)=some r ∧ r.output=repCode (act x coins)
structure State where
  saved : Bits
  incoming : List (Nat × Nat)
  emitted : List Bits
  halted : Bool

def act {p} (P : Program) (m w : Nat) (t : Nat) (s : Fin p → State) (ω : AtlasA.Coins p) (i : Fin p) :=
  let z := s i
  if z.halted then (⟨z.saved,[],[],true⟩ : Reply) else P.act
    (code p++code m++code w++code t++code i.val++seqCode (fun b => [b]) z.saved++
      seqCode (fun msg => code msg.1++binWidth w msg.2) z.incoming) (ω t i)
def deliver {p} (r : Fin p → Reply) (i : Fin p) := (List.finRange p).flatMap fun j =>
  (r j).sends.filterMap (fun a => if a.1=i.val then some (j.val,a.2) else none)
def states {p} (P : Program) (m w : Nat) (init : Fin p → Bits) (ω : AtlasA.Coins p) : Nat → Fin p → State
  | 0,i => ⟨init i,[],[],false⟩
  | t+1,i => let prev := states P m w init ω t
             let r := act P m w t prev ω
             ⟨(r i).saved,deliver r i,(prev i).emitted++(r i).emitted,(r i).halt⟩

def fullJoin : Prop := ∀ Q : Schema, ∀ a ≥ 1, ∃ (P : Program) (C : ℝ) (R d : Nat),
  0 < C ∧ 1 ≤ R ∧ 1 ≤ d ∧ ∀ m p : Nat, 2 ≤ p → p^3 ≤ m →
  let w := a*((m+1).log2+1)
  ∀ init : Fin p → List (Row Q w),
  let db := (List.ofFn init).flatten
  db.length=m → db.Nodup → (∀ i, (init i).length ≤ 2*((m+p-1)/p)) →
  let src := fun i => seqCode rowCode (init i)
  let run := states P m w src
  (∀ ω, (∀ i, (run ω R i).halted=true) ∧
    ∀ t<R, ∀ i, ∀ z ∈ (act P m w t (run ω t) ω i).sends, z.1<p ∧ z.2<2^w) ∧
  AtlasA.probable R (fun ω =>
    (∀ t < R, ∀ i, (2*(run ω (t+1) i).incoming.length:Nat) ≤
      C*(m:ℝ)/(p:ℝ)^(1/rho Q)*(lg (m+2))^d) ∧
    (∀ i, ∀ y ∈ (run ω R i).emitted, ∃ x, isJoin db x ∧ y=tupleCode x) ∧
    (∀ x, isJoin db x → ∃ i, tupleCode x ∈ (run ω R i).emitted)) (1-1/(p:ℚ)^2)

end
end JoinMPC
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/StructuresExtra.lean -/
section
namespace TCS500.Full.D.Extra
open AtlasA
inductive HTree (K : Type) where | node (key : K) (id : Nat) (kids : List (HTree K))
def HTree.id {K} : HTree K → Nat | .node _ i _ => i
def link {K} [LinearOrder K] : HTree K → HTree K → HTree K
  | a@(.node ka i xs),b@(.node kb j ys) =>
    if ka<kb ∨ ka=kb ∧ i≤j then .node ka i (b::xs) else .node kb j (a::ys)
def meld {K} [LinearOrder K] : Option (HTree K) → Option (HTree K) → Option (HTree K)
  | none,b => b | a,none => a | some a,some b => some (link a b)
def pairPass {K} [LinearOrder K] : List (HTree K) → List (HTree K)
  | a::b::xs => link a b :: pairPass xs | xs => xs
def twoPass {K} [LinearOrder K] (xs : List (HTree K)) := (pairPass xs).foldr (fun a b => meld (some a) b) none
inductive Cut {K : Type} : HTree K → HTree K → HTree K → Prop where
  | direct (key i pre t post) : Cut (.node key i (pre++t::post)) (.node key i (pre++post)) t
  | deeper (key i pre post) {v v' t} : Cut v v' t →
    Cut (.node key i (pre++v::post)) (.node key i (pre++v'::post)) t
structure Heaps (K : Type) where
  get : Nat → Option (Option (HTree K))
  used : Finset Nat
  live : Nat
def setHeap {K} (s : Heaps K) (h : Nat) (v : Option (HTree K)) := {s with get:=Function.update s.get h (some v)}
inductive HeapStep {K : Type} [LinearOrder K] : Heaps K → Heaps K → Nat → Nat → Nat → Nat → Prop where
  | make (s h) : s.get h=none → HeapStep s (setHeap s h none) 1 0 0 0
  | find (s h v) : s.get h=some v → HeapStep s s 1 0 0 0
  | insert (s h root k i) : s.get h=some root → i ∉ s.used →
    HeapStep s {(setHeap s h (meld root (some (.node k i [])))) with used:=insert i s.used,live:=s.live+1} 1 0 0 (if root.isSome then 1 else 0)
  | merge (s a b h u v) : a≠b → s.get a=some u → s.get b=some v → s.get h=none →
    HeapStep s {(setHeap s h (meld u v)) with get:=Function.update (Function.update (setHeap s h (meld u v)).get a none) b none} 1 0 0
      (if u.isSome && v.isSome then 1 else 0)
  | decreaseRoot (s h old i kids k) : s.get h=some (some (.node old i kids)) → k≤old →
    HeapStep s (setHeap s h (some (.node k i kids))) 0 0 1 0
  | decrease (s h tree rest old i kids k) : s.get h=some (some tree) → Cut tree rest (.node old i kids) → k≤old →
    HeapStep s (setHeap s h (some (link rest (.node k i kids)))) 0 0 1 2
  | deleteMin (s h k i kids) : s.get h=some (some (.node k i kids)) →
    HeapStep s {(setHeap s h (twoPass kids)) with live:=s.live-1} 0 1 0 (kids.length+(kids.length-1))
inductive HeapRun {K : Type} [LinearOrder K] (N : Nat) : Heaps K → Nat → Nat → Nat → Nat → Prop where
  | start (H : Finset Nat) : HeapRun N ⟨fun h => if h ∈ H then some none else none,∅,0⟩ 0 0 0 0
  | step {s t a b c w da db dc dw} : HeapRun N s a b c w → HeapStep s t da db dc dw → t.live≤N →
    HeapRun N t (a+da) (b+db) (c+dc) (w+dw)
def pairingHeap := ∃ C : ℝ, 0<C ∧ ∀ (K : Type) [LinearOrder K] (N : Nat) (s : Heaps K) (a b c w : Nat),
  0<N → HeapRun N s a b c w →
    ((a+b+c+w : Nat):ℝ) ≤ C*(a+b*Real.logb 2 (N+2)+c*Real.logb 2 (Real.logb 2 (N+4)))

abbrev Label := List Nat
abbrev Interval := Nat × Nat
def validText (t : Label) := 2≤t.length ∧ t.getLast?=some 0 ∧ ∀ i : Fin (t.length-1), t[i.val]?=some 1 ∨ t[i.val]?=some 2
def suffixArray (t : Label) := (List.range t.length).mergeSort (fun i j => decide (t.drop i≤t.drop j))
def bwt (t : Label) := (suffixArray t).map fun i => t.getD ((i+t.length-1)%t.length) 0
def runs (t : Label) := let b:=bwt t; if b.isEmpty then 0 else 1+(b.zip b.tail).countP (fun e => e.1!=e.2)
def suffixes (t : Label) := (suffixArray t).map t.drop
def explicitNode (t path : Label) := path=[] ∨ path ∈ suffixes t ∨ ∃ (a b : Nat), a≠b ∧
  (∃ s ∈ suffixes t, (path++[a]).IsPrefix s) ∧ ∃ s ∈ suffixes t, (path++[b]).IsPrefix s
noncomputable def labels (t : Label) : List Label := by
  classical exact (((suffixes t).flatMap List.inits).eraseDups.filter fun p => decide (explicitNode t p)).mergeSort
def interval (t p : Label) : Interval :=
  let ids := (List.range t.length).filter fun j => p.isPrefixOf ((suffixes t).getD j [])
  (ids.head?.getD 0,ids.getLast?.getD 0)
noncomputable def properAnc (t p : Label) := (labels t).filter fun x => x≠p ∧ x.isPrefixOf p
noncomputable def children (t p : Label) := (labels t).filter fun x => (properAnc t x).getLast?=some p
def ivals (p : Interval) := [p.1,p.2]
def nodeOut (t : Label) (p : Option Label) := p.elim [0] (fun q => 1::ivals (interval t q))
inductive Query (t : Label) : List Nat → List Nat → Prop where
  | root : Query t [0] (nodeOut t (some []))
  | leaf (i : Fin t.length) : Query t [1,i.val] [1,i.val,i.val]
  | parent {p} : explicitNode t p → Query t (2::ivals (interval t p)) (nodeOut t (properAnc t p).getLast?)
  | first {p} : explicitNode t p → Query t (3::ivals (interval t p)) (nodeOut t (children t p).head?)
  | sibling {p} : explicitNode t p → Query t (4::ivals (interval t p)) (nodeOut t
      ((properAnc t p).getLast?.bind fun parent => let ks:=children t parent; ks[(ks.idxOf p)+1]?))
  | child {p} (a : Fin 3) : explicitNode t p → Query t (5::a.val::ivals (interval t p))
      (nodeOut t ((children t p).find? fun x => x[p.length]?=some a.val))
  | depth {p} : explicitNode t p → Query t (6::ivals (interval t p)) [(properAnc t p).length]
  | stringDepth {p} : explicitNode t p → Query t (7::ivals (interval t p)) [p.length]
  | lca {p q} : explicitNode t p → explicitNode t q → Query t (8::(ivals (interval t p)++ivals (interval t q)))
      (nodeOut t (((labels t).filter fun x=> x.isPrefixOf p && x.isPrefixOf q).getLast?))
  | suffixLink {p} : explicitNode t p → p≠[] → p ∉ suffixes t → Query t (9::ivals (interval t p)) (nodeOut t (some p.tail))
  | sa (j : Fin t.length) : Query t [10,j.val] [(suffixArray t).getD j.val 0]
  | isa (i : Fin t.length) : Query t [11,i.val] [(suffixArray t).idxOf i.val]
  | atText (i : Fin t.length) : Query t [12,i.val] [t[i]]
def suffixTree := ∃ (build query : RAM.Program) (B C K p c : Nat),
  8≤B ∧ 1≤p ∧ 1≤C ∧ 1≤K ∧ RAM.restricted false false false true true build ∧ RAM.restricted false false false true true query ∧
  ∀ t : Label, validText t → let n:=t.length; let w:=B*RAM.clog (n+2); let R:=runs t
    ∃ rep : List Nat, rep.length≤C*R ∧ RAM.detOut build (K*n^p) (RAM.init w t [n]) (·=rep) ∧
    ∀ x y, Query t x y →
      let s : RAM.State w := {RAM.init w [] (n::x) with limit:=C*R,mem:=fun i=>BitVec.ofNat w (rep.getD i 0)}
      RAM.detOut query (K*(RAM.clog (n+2))^c) s (·=y)

/-! An aligned single-disk machine for the BFS card. Flat field addresses below
`M × F` are the only internal mutable store. Keys can only be copied or compared.
Numeric cells have a polynomial magnitude bound, fixed uniformly by the program.
Block transfers charge one I/O even if their tail is outside the logical disk.
`M` and `B` are available saturated at that polynomial bound; a larger value
already exceeds every usable disk address. CPU steps have no deadline. -/
namespace External
inductive Cell where | blank | key (v : Nat) | num (v : Int) deriving DecidableEq, Inhabited
inductive CPU where
  | literal (dst k : Nat) | capacity (dst : Nat) (blockSize : Bool)
  | move (dst src : Nat) | get (dst pointer : Nat) | put (pointer src : Nat)
  | add (dst a b : Nat) | sub (dst a b : Nat) | mul (dst a b : Nat) | quo (dst a b : Nat)
  | eqv (a b label : Nat) | lt (a b label : Nat) | jump (label : Nat)
  | transfer (writeDisk : Bool) (diskBlock internalRecord : Nat) | halt
structure State where
  pc : Nat
  internal : Nat → Cell
  disk : Nat → Cell
  ios : Nat
def number : Cell → Option Int | .num z => some z | _ => none
def index (c : Cell) : Option Nat := do
  let z ← number c
  if 0≤z then some z.toNat else none
def smaller : Cell → Cell → Option Bool
  | .key a,.key b => some (a<b) | .num a,.num b => some (a<b) | _,_ => none

def step (P : List CPU) (F M B cap : Nat) (s : State) : Option State := do
  let instr ← P[s.pc]?
  let get := fun i => if i<M*F then some (s.internal i) else none
  let put := fun i c => if i<M*F then some {s with pc:=s.pc+1,internal:=Function.update s.internal i c} else none
  let bounded := fun (i : Nat) (z : Int) => if z.natAbs≤cap then put i (.num z) else none
  let arith := fun d i j (f : Int → Int → Option Int) => do
    let x ← number (← get i)
    let y ← number (← get j)
    bounded d (← f x y)
  let branch := fun (b : Bool) l => some {s with pc:=if b then l else s.pc+1}
  match instr with
  | .halt => none
  | .literal d k => bounded d k
  | .capacity d b => bounded d (min cap (if b then B else M))
  | .move d i => put d (← get i)
  | .get d i => put d (← get (← index (← get i)))
  | .put i j => put (← index (← get i)) (← get j)
  | .add d i j => arith d i j fun x y => some (x+y)
  | .sub d i j => arith d i j fun x y => some (x-y)
  | .mul d i j => arith d i j fun x y => some (x*y)
  | .quo d i j => arith d i j fun x y => if y=0 then none else some (x/y)
  | .eqv i j l => branch ((← get i)=(← get j)) l
  | .lt i j l => branch (← smaller (← get i) (← get j)) l
  | .jump l => branch true l
  | .transfer writeDisk i j =>
    let block ← index (← get i)
    let dst ← index (← get j)
    if dst+B>M ∨ cap≤block*B then none else
      let ext:=block*B*F
      let buf:=dst*F
      let span:=B*F
      if writeDisk then
        some {s with pc:=s.pc+1,ios:=s.ios+1,disk:=fun k =>
          if ext≤k ∧ k<ext+span ∧ k<cap*F then s.internal (buf+k-ext) else s.disk k}
      else
        some {s with pc:=s.pc+1,ios:=s.ios+1,internal:=fun k =>
          if buf≤k ∧ k<buf+span then s.disk (ext+k-buf) else s.internal k}

def run (P : List CPU) (F M B cap : Nat) : Nat → State → Option State
  | 0,s => match P[s.pc]? with | some .halt => some s | _ => none
  | t+1,s => match P[s.pc]? with
    | some .halt => some s
    | _ => (step P F M B cap s).bind (run P F M B cap t)

def input {n} (s : Fin n) (vs : List (Fin n)) (es : List (Fin n × Fin n)) : List (List Cell) :=
  [[.num n,.num es.length,.key s.val]] ++ vs.map (fun v => [.key v.val]) ++ es.map (fun (u,v) => [.key u.val,.key v.val])

def init (F : Nat) (rows : List (List Cell)) : State :=
  ⟨0,fun _ => .blank,fun k => (rows.getD (k/F) []).getD (k%F) .blank,0⟩

def edgeRecords {n} (g : Graph n) (es : List (Fin n × Fin n)) :=
  ∀ u v, u≤v → (es.count (u,v)+(if u=v then 0 else es.count (v,u))) = (if g u v then 1 else 0)

noncomputable def answer {n} (g : Graph n) (s v : Fin n) : Cell := by
  classical exact if reachable g s v then .num (distance g s v) else .blank

noncomputable def sorting (N M B : Nat) : ℝ :=
  let q:=max 1 ((N:ℝ)/B)
  q*max 1 (Real.logb ((M:ℝ)/B) q)

def bfs := ∃ (P : List CPU) (F D : Nat) (C : ℝ), 3≤F ∧ 1≤D ∧ 0<C ∧
  ∀ (n M B : Nat) (g : Graph n) (s : Fin n) (vs : List (Fin n)) (es : List (Fin n × Fin n)),
    1≤B → 2*B≤M → simple g → vs.Perm (List.finRange n) → edgeRecords g es →
    let N:=n+es.length; let rows:=input s vs es; let cap:=(N+2)^D
    ∃ (fuel : Nat) (final : State) (order : Equiv.Perm (Fin n)),
      run P F M B cap fuel (init F rows)=some final ∧ final.ios≤C*sorting N M B ∧
      ∀ i : Fin n, final.disk ((rows.length+i.val)*F)=.key (order i).val ∧
        final.disk ((rows.length+i.val)*F+1)=answer g s (order i)
end External
end TCS500.Full.D.Extra
end


/- Source: Atlas500/GroupD/Lattices.lean -/
section
namespace TCS500.Full.D
open scoped Classical BigOperators
noncomputable section
abbrev BasisMat (d n : Nat) := Fin d → Fin n → ℚ
def latticeBasis {d n} (B : BasisMat d n) := 0<n ∧ n≤d ∧
  ∀ v : Fin n → ℚ, (∀ i, ∑ j, B i j*v j=0) → ∀ j, v j=0
def bcode {d n} (B : BasisMat d n) := code d ++ code n ++
  (List.ofFn (fun i => (List.ofFn (fun j => ratCode (B i j))).flatten)).flatten
def normSquare {d n} (B : BasisMat d n) (z : Fin n → Int) := ∑ i, (∑ j, B i j*(z j:ℚ))^2
def zout {n} (z : Fin n → Int) := seqCode signed (List.ofFn z)
def shortest {d n} (B : BasisMat d n) (z : Fin n → Int) := z≠0 ∧ ∀ u : Fin n → Int, u≠0 → normSquare B z ≤ normSquare B u
def approxSVP := ∃ (C K k : Nat) (m : Machine), 1≤C ∧ ∀ d n (B : BasisMat d n), latticeBasis B →
  let x := bcode B
  let t := K*(x.length+1)^k
  (∀ r, ∃ z : Fin n → Int, z≠0 ∧ run m t r (initial m x) = some (true,zout z)) ∧
  coinsOK m x t (fun a => ∃ z : Fin n → Int, z≠0 ∧ a=(true,zout z) ∧ ∀ u : Fin n → Int, u≠0 →
    normSquare B z ≤ (n:ℚ)^(2*C)*normSquare B u)
namespace SVPText

/-- Transport the card's finite text alphabet on the machine's binary tapes. -/
def bytes (s : List Char) : Bits := s.flatMap fun c => binWidth 8 c.toNat

def digits (n : Nat) : List Char := (bin n).map fun b => if b then '1' else '0'

structure Literal where
  positive : Bool
  /-- Zero-based internally; the first external variable is printed as `1`. -/
  index : Nat

abbrev Clause := Fin 3 → Literal

def literal (l : Literal) : List Char :=
  (if l.positive then '+' else '-') :: digits (l.index + 1)

def clause (C : Clause) : Bits :=
  binWidth 8 '('.toNat ++ bytes (List.intercalate [','] ((List.ofFn C).map literal) ++ [')'])

def formula (F : List Clause) : Bits := F.flatMap clause

/-- Precisely the wire encodings of satisfied 3-CNFs. The empty conjunction is allowed. -/
def sat (s : Bits) : Prop :=
  ∃ (F : List Clause) (v : Nat → Bool), s = formula F ∧
    ∀ C ∈ F, ∃ i, v (C i).index = (C i).positive

def rational (q : ℚ) : List Char :=
  (if q.num < 0 then '-' else '+') :: (digits q.num.natAbs ++ ['/'] ++ digits q.den)

def output {n : Nat} (B : BasisMat n n) (b : ℚ) : Bits :=
  let entries := (List.ofFn fun i => List.ofFn fun j => rational (B i j)).flatten
  bytes (List.intercalate [';'] (digits n :: (entries ++ [rational b])))

end SVPText

def svpHard := ∃ (m : Machine) (K k : Nat), 1 ≤ K ∧ 1 ≤ k ∧ ∀ x : Bits,
  ∃ (n : Nat) (B : BasisMat n n) (b : ℚ), latticeBasis B ∧ 0<b ∧
  detRun m x (K*(x.length+1)^k) = some (true, SVPText.output B b) ∧
  (SVPText.sat x ↔ ∃ z : Fin n → Int, z ≠ 0 ∧ normSquare B z ≤ b)
def shortSpaceSVP := ∃ (C d : Nat) (m : AtlasA.TM), 1≤C ∧ 1≤d ∧ ∀ h n (B : BasisMat h n), latticeBasis B →
  let x := bcode B
  let t := 2^(C*n)*(x.length+1)^d
  let outcome := fun (r : Fin t → Bool) => m.exec x (fun j => if h : j<t then r ⟨j,h⟩ else false) t (AtlasA.initial m)
  (∀ r, ∃ a, outcome r=some a ∧ a.work≤(x.length+1)^d) ∧
  2*(2^t) ≤ 3*countTrue (fun r => ∃ a, outcome r=some a ∧ ∃ z, shortest B z ∧ a.output=zout z)
def quantumSVP := ∃ (F : Bits → Atlas500.B.QC) (decode : Bits → Bits) (K d : Nat),
  Atlas500.B.uniformQC (fun _ => 0) (fun _ => 0) F ∧ AtlasA.FP decode ∧
  ∀ h n (Z : Fin h → Fin n → Int),
  let B : BasisMat h n := fun i j => (Z i j : ℚ)
  latticeBasis B →
  let x := code h ++ code n ++ (List.ofFn (fun i => (List.ofFn (fun j => signed (Z i j))).flatten)).flatten
  let c := F x
  let wave := c.gates.foldl Atlas500.B.qgate (Atlas500.B.basis (fun _ : Fin c.wires => false))
  c.gates.length≤K*(x.length+1)^d ∧ 2/3 ≤ ∑ y, if ∃ z, shortest B z ∧ decode (seqCode (fun b => [b]) x ++ List.ofFn y)=zout z
    then Complex.normSq (wave y) else 0
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/QueryComputation.lean -/
section
namespace TCS500.Full.D
noncomputable section
open scoped BigOperators Classical
open AtlasA.RAM
abbrev FactRow (σ : Sig) := (i : Fin σ.length) × Tuple σ i Nat
def homFacts {σ} (I J : Finset (FactRow σ)) :=
  ∃ h : Nat → Nat, ∀ f ∈ I, (⟨f.1,h ∘ f.2⟩ : FactRow σ) ∈ J
def factBits {σ} (f : FactRow σ) := code f.1.val ++ (List.ofFn (fun i => code (f.2 i))).flatten
def ur {σ} (Q : Finset (FactRow σ) → Prop) (I : Finset (FactRow σ)) := (I.powerset.filter Q).card
def sharp (f : Bits → Nat) := ∃ (V : Lang) (p : Nat → Nat) (K k : Nat), inP V ∧
  (∀ n, p n≤K*(n+1)^k) ∧ AtlasA.FP (fun x => List.replicate (p x.length) true) ∧
  ∀ x, f x=countTrue (fun w : Fin (p x.length) → Bool => V (seqCode (fun b => [b]) x++List.ofFn w))
def reliability := ∀ σ : Sig, ∀ Q : Finset (FactRow σ) → Prop,
  (∀ I J, Q I → homFacts I J → Q J) →
  (∃ U : List (Finset (FactRow σ)), (∀ I, Q I ↔ ∃ H ∈ U, homFacts H I) ∧
    ∃ (M : Machine) (K k : Nat), ∀ db : List (FactRow σ × ℚ), (db.map Prod.fst).Nodup →
    (∀ f ∈ db, 0≤f.2 ∧ f.2≤1) →
    let x := seqCode (fun f => factBits f.1 ++ ratCode f.2) db
    let z := ∑ s : Finset (Fin db.length), if Q (s.image (fun i => db[i].1)) then
      ∏ i : Fin db.length, if i ∈ s then db[i].2 else 1-db[i].2 else 0
    detRun M x (K*(x.length+1)^k)=some (true,ratCode z)) ∨
  (∀ g : Bits → Bits, (∀ db : List (FactRow σ), db.Nodup → g (seqCode factBits db)=bin (ur Q db.toFinset)) →
    (∀ x, (¬∃ db : List (FactRow σ), db.Nodup ∧ x=seqCode factBits db) → g x=bin 0) →
    ∀ f, sharp f → cook (bin ∘ f) g)

structure Projection (σ : Sig) where
  vars : Nat
  atoms : List (Atom σ (Fin vars))
  safe : used atoms
  head : List (Fin vars)
  distinct : head.Nodup
def Projection.bits {σ} (q : Projection σ) := code q.vars++seqCode (atomBits (fun i => code i.val)) q.atoms++
  seqCode (fun i => code i.val) q.head
def Projection.answers {σ} (q : Projection σ) (I : Instance σ) (out : List Nat) :=
  ∃ v : Fin q.vars → Fin I.n, out=q.head.map (fun i => (v i).val+1) ∧ ∀ a ∈ q.atoms, holds I.interp v a
def constantDelay {σ} (q : Projection σ) := ∃ (B C : Nat) (p : Program), 0<B ∧ 0<C ∧ restricted false false false true true p ∧
  ∀ I : Instance σ, (∀ i, (I.rows i).Nodup) →
  let N := 1+I.n+∑ i, σ.get i*(I.rows i).length
  let w := B*clog (N+2)
  let inp := [0,I.n]++(List.finRange σ.length).flatMap (fun i => (I.rows i).length::(I.rows i).flatMap (fun t => List.ofFn (fun j => (t j).val+1)))
  let ini : Call w := {data:=inp,space:=2^w,clock:=some (C*N),correct:=fun _ => True}
  let item := fun (y : List Nat) => ({data:=[1],space:=2^w,clock:=some C,correct:=fun s => wordsOut s=1::y} : Call w)
  let finish : Call w := {data:=[1],space:=2^w,clock:=some C,correct:=fun s => wordsOut s=[0]}
  ∃ answers : List (List Nat), answers.Nodup ∧ (∀ y, y ∈ answers ↔ q.answers I y) ∧
    detSequence p (ini::(answers.map item)++[finish]) (C*(N+answers.length+1))
def enumerateCQ := decidableTM fun x => ∃ (σ : Sig) (q : Projection σ),
  (∀ r ∈ σ, 0<r) ∧ x=seqCode code σ++q.bits ∧ constantDelay q
end
end TCS500.Full.D
end


/-- The TCS-7328 predicate from this collection of definitions. -/
noncomputable def TCS500_D_Structures := @TCS500.Full.D.Extra.pairingHeap


