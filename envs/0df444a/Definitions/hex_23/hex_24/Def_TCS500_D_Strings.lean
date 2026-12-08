-- Prove2me | Definitions.hex_23.hex_24.Def_TCS500_D_Strings
-- name    : TCS500_D_Strings
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:54.535077+00:00
-- url     : https://prove2.me/theorems/232485a4-7308-52c4-b52a-9d05b2781fc4
-- title:
--   TCS500 · Strings, online updates and data structures
-- statement:
--   Defines word and string operations, online updates, edit costs and static data-structure queries.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0468, TCS-0478, TCS-6586, TCS-6624, TCS-6625, TCS-6626, TCS-6627, TCS-6670, TCS-7220, TCS-7334, TCS-7339, TCS-7367, TCS-7374, TCS-7387, TCS-7495.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/WordStrings.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Online.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/RandomUpdates.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/StaticData.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/OrdersEdits.lean

import Definitions.hex_56.hex_7b.Def_TCS500_D_Graphs

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupD/WordStrings.lean -/
section
namespace TCS500.Full.D
noncomputable section
open AtlasA.RAM
open scoped Classical
inductive Change {α : Type} : List α → List α → Prop where
  | insert (u v : List α) (a : α) : Change (u++v) (u++[a]++v)
  | erase (u v : List α) (a : α) : Change (u++[a]++v) (u++v)
  | replace (u v : List α) (a b : α) : Change (u++[a]++v) (u++[b]++v)
def chainCost {α : Type} (step : α → α → Prop) (x y : α) : Nat := sInf {l |
  ∃ p : List α, p.length=l ∧ (x::p).getLast?=some y ∧ (x::p).IsChain step}
def approximateEdit (wholeWord : Bool) (factor : ℝ) (clock : Nat → Nat) (B : Nat) (p : Program) :=
  restricted false wholeWord (!wholeWord) true true p ∧ ∀ n : Nat, 1≤n →
  ∀ x y : Fin n → Fin (n^2+2),
  let d := chainCost Change (List.ofFn x) (List.ofFn y)
  let input := init (B*clog (n+2)) (n::(List.ofFn (fun i => (x i).val))++List.ofFn (fun i => (y i).val)) []
  let printed := fun z : Int => (decide (z < 0) :: bin z.natAbs).map Bool.toNat
  (∀ r, ∃ b z, AtlasA.RAM.run p (clock n) r input = some (b, printed z)) ∧
  tested p (clock n) input (fun _ out => ∃ z : Int, out = printed z ∧ (d : Int) ≤ z ∧ (z : ℝ) ≤ factor*d)
def nearLinearEdit := ∃ (C : ℝ) (K a B : Nat) (p : Program), 1≤C ∧ B≥3 ∧
  approximateEdit true C (fun n => K*n*(clog (n+2))^a) B p
def nearExactEdit := ∀ ε : ℚ, 0<ε → ε<1 → ∃ (δ : ℝ) (K B : Nat) (p : Program),
  0<δ ∧ δ<1 ∧ B≥3 ∧ approximateEdit false (1+ε) (fun n => ⌈K*((n+2:Nat):ℝ)^(2-δ)⌉₊) B p

def hammingAlign := ∃ (ε : ℝ) (K B : Nat) (p : Program), 0<ε ∧ ε<1/2 ∧ 8≤B ∧
  restricted false true false true true p ∧ ∀ n : Nat, 2≤n → ∀ m : Nat, 1≤m → m≤n →
  ∀ x y : List Nat, x.length=n → y.length=m → (∀ a ∈ x++y, a<n^2) →
  let s := init (B*clog (n+2)) ([n,m]++x++y) []
  (∀ (t : Nat) (r : Fin t → _) (b : Bool) (o : List Nat), AtlasA.RAM.run p t r s=some (b,o) →
    o=(List.range (n-m+1)).map (fun i => countTrue (fun j : Fin m => x.getD (i+j.val) 0 ≠ y.getD j.val 0))) ∧
  ∀ t : Nat, (capped p t s:ℝ) ≤ K*n*(m:ℝ)^((1:ℝ)/2-ε)

inductive Phrase where | lit (a : Nat) | copy (src len : Nat)
def Phrase.data : Phrase → List Nat | .lit a => [0,a,0] | .copy s l => [1,s,l]
def inflate (u : List Nat) : Phrase → Option (List Nat)
  | .lit a => some (u++[a])
  | .copy s l => if 1≤s ∧ s≤u.length ∧ 1≤l then some ((List.range l).foldl
    (fun v j => v++[v.getD (s-1+j) 0]) u) else none
def lzMatch := ∀ c : Nat, 1≤c → ∃ (K B : Nat) (p : Program), c+8≤B ∧ restricted false false false true true p ∧
  ∀ (phr : List Phrase) (P T : List Nat), phr≠[] → P≠[] → phr.foldlM inflate []=some T →
  (∀ z ∈ T++P, 1≤z ∧ z≤(phr.length+P.length)^c) →
  let s := init (B*clog (T.length+P.length+2)) ([phr.length,T.length,P.length]++phr.flatMap Phrase.data++P) []
  ∃ b y, AtlasA.RAM.run p (K*(phr.length+P.length)) (fun _ => 0) s=some (b,y) ∧
    (b=true ↔ ∃ u v : List Nat, T=u++P++v)

inductive Forest (a : Nat) where | empty | cons (label : Fin a) (kids rest : Forest a)
def Forest.words {a} : Forest a → List Nat
  | .empty => [] | .cons t k r => [t.val+1]++k.words++[0]++r.words
def Forest.append {a} : Forest a → Forest a → Forest a
  | .empty,v => v | .cons t k r,v => .cons t k (r.append v)
inductive ForestEdit {a} : Forest a → Forest a → Prop where
  | erase (t k r) : ForestEdit (.cons t k r) (k.append r)
  | add (t k r) : ForestEdit (k.append r) (.cons t k r)
  | relabel (t u k r) : ForestEdit (.cons t k r) (.cons u k r)
  | child (t r) {k l} : ForestEdit k l → ForestEdit (.cons t k r) (.cons t l r)
  | sibling (t k) {r s} : ForestEdit r s → ForestEdit (.cons t k r) (.cons t k s)
def treeEdits := ∃ (B : Nat) (p : Program), 8≤B ∧ restricted false false false true true p ∧
  ∀ η : ℝ, 0<η → ∃ K : Nat, ∀ n : Nat, 2≤n →
  ∀ (i j : Fin (n^2)) (a b : Forest (n^2)),
  let x := Forest.cons i a .empty
  let y := Forest.cons j b .empty
  x.words.length+y.words.length=2*n →
  detOut p ⌈K*(n:ℝ)^(2+η)⌉₊ (init (B*clog (n+2)) ([n,x.words.length]++x.words++y.words) [])
    (fun o => o=[chainCost ForestEdit x y])
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/Online.lean -/
section
namespace TCS500.Full.D
noncomputable section
open AtlasA.RAM
open scoped BigOperators Classical
structure Call (w : Nat) where
  data : List Nat
  space : Nat
  correct : State w → Prop
  /-- The clock bound is per call when present. -/
  clock : Option Nat := none
  counted : Bool := true
  links : State w → State w → Prop := fun _ _ => True
structure View (w : Nat) where
  before : Option (State w) := none
  completed : Nat := 0
  cost : Nat := 0
  localCost : Nat := 0
  safe : Bool := true
  correct : Bool := true
def takeCall {w} (old : State w) (data : List Nat) : State w :=
  {old with pc:=0, outRev:=[], input:=fun i => BitVec.ofNat w (data.getD i.toNat 0)}
def observe {w} (p : Program) : (t : Nat) → (Fin t → BitVec w) → List (Call w) → State w → View w → View w
  | 0,_,_,_,v => v
  | _+1,_,[],_,v => v
  | t+1,r,c::cs,s,v =>
    let addrOK := match p[s.pc]? with
      | some (.load _ a) | some (.store a _) => (s.reg a).toNat < c.space
      | _ => True
    let ok := addrOK ∧ (∀ a, c.space≤a → s.mem a=0) ∧ ∀ z, c.clock=some z → v.localCost+1≤z
    let u := {v with safe := v.safe && decide ok, localCost:=v.localCost+1, cost:=v.cost+c.counted.toNat}
    let recu := observe p t (fun i => r i.succ)
    match step p s with
    | .go s' => recu (c::cs) s' u
    | .draw f => recu (c::cs) (f (r 0)) u
    | .halt _ => recu cs (takeCall s ((cs.head?.map Call.data).getD []))
        {u with correct:=u.correct && decide (c.correct s ∧ c.links (v.before.getD s) s), before:=some s, localCost:=0, completed:=u.completed+1}
def watch {w} (p : Program) (cs : List (Call w)) (t : Nat) (r : Fin t → Fin (2^w)) :=
  observe p t (fun i => BitVec.ofNat w (r i).val) cs (init w ((cs.head?.map Call.data).getD []) []) {}
def guarded {w} (p : Program) (cs : List (Call w)) := ∀ t r, (watch p cs t r).safe=true
def detSequence {w} (p : Program) (cs : List (Call w)) (budget : Nat) :=
  ∃ t : Nat, let v := watch p cs t (fun _ => 0)
             v.completed=cs.length ∧ v.safe=true ∧ v.correct=true ∧ v.cost≤budget
def expected {w} (p : Program) (cs : List (Call w)) (budget : ℝ) := ∀ t : Nat,
  (∑ r : Fin t → Fin (2^w), ((watch p cs t r).cost:ℝ)) ≤ budget*(Fintype.card (Fin t → Fin (2^w)):Nat)
def joint {w} (p : Program) (cs : List (Call w)) (prob : ℝ) := ∀ ε : ℝ, 0<ε → ∃ t : Nat,
  (prob-ε)*Fintype.card (Fin t → Fin (2^w)) ≤
    (countTrue (fun r => let v := watch p cs t r; v.completed=cs.length ∧ v.correct=true):ℝ)
def wordsOut {w} (s : State w) := s.outRev.reverse.map BitVec.toNat
inductive GEvent (n : Nat) where | put (b : Bool) (i j : Fin n) | query (i j : Fin n)
def updG {n} (G : UG n) (b : Bool) (i j : Fin n) : UG n :=
  fun x y => if (x=i ∧ y=j) ∨ (x=j ∧ y=i) then b else G x y
def dynCalls {n w} (planar : Bool) (S : Nat → Nat) (ut qt : Nat) (G : UG n) :
    List (GEvent n) → Option (List (Call w))
  | [] => some []
  | .put b i j :: xs => do
    if i=j ∨ G i j=b then none else
      let H := updG G b i j
      let rest ← dynCalls planar S ut qt H xs
      return {data:=[if b then 1 else 2,i.val,j.val], space:=max (S (AtlasA.edges H)) (S (AtlasA.edges G)), clock:=some ut, correct:=fun _ => True} :: rest
  | .query i j :: xs => do
    let rest ← dynCalls planar S ut qt G xs
    return {data:=if planar then [3] else [3,i.val,j.val], space:=S (AtlasA.edges G), clock:=some qt, correct:=fun s => wordsOut s=[(decide (if planar then AtlasA.plane G else AtlasA.reachable G i j)).toNat]} :: rest
def dynamicGraph (planar : Bool) := ∃ (p : Program) (B C d k : Nat), 0<B ∧ 0<C ∧ restricted false false false true true p ∧
  ∀ n ≥ 2, let w := if planar then B*clog (n+2) else ⌈B*lg n⌉₊
           let L := clog (n+2)
           let space := fun m => if planar then C*(n+m)*L^k else C*n^d
           let it := if planar then C*n*L^k else C*n^d
           let initCall : Call w := {data:=[0,n],space:=space 0,clock:=some it,correct:=fun _ => True}
           ∀ (ops : List (GEvent n)) (cs : List (Call w)), dynCalls planar space (C*L^k)
             (if planar then C else C*L^k) (fun _ _ => false) ops=some cs →
             detSequence p (initCall::cs) (it+ops.length*C*L^k)
def dynamicConnectivity := dynamicGraph false
def dynamicPlanarity := dynamicGraph true

inductive WEvent (n : Nat) where | change (i j : Fin n) (val : Option Nat) | query (i j : Fin n)
abbrev WG (n : Nat) := Fin n → Fin n → Option Nat
def pathWeight {n} (G : WG n) (s : Fin n) (p : List (Fin n)) : Option Nat :=
  ((s::p).zip p).foldlM (fun a (u,v) => (G u v).map (·+a)) 0
def optDist {n} (G : WG n) (s t : Fin n) := {z : Nat | ∃ p, (s::p).getLast?=some t ∧ pathWeight G s p=some z}
def dagInput {n} (es : List (Fin n × Fin n × Nat)) := es.flatMap (fun (i,j,u) => [i.val,j.val,u])
def weightedCalls {n w} (cap maxWeight space qt : Nat) (G : WG n) : List (WEvent n) → Option (List (Call w))
  | [] => some []
  | .change i j v :: ops => do
    if i=j ∨ (v=none ∧ G i j=none) ∨ (∃ z, v=some z ∧ (z=0 ∨ maxWeight<z)) then none else
      let H := fun x y => if x=i ∧ y=j then v else G x y
      if cap < countTrue (fun e : Fin n × Fin n => (H e.1 e.2).isSome) then none else
        let cs ← weightedCalls cap maxWeight space qt H ops
        return {data:=[if v.isNone then 2 else if (G i j).isNone then 1 else 3,i.val,j.val,v.getD 0],space,correct:=fun _ => True} :: cs
  | .query i j :: ops => do
    let cs ← weightedCalls cap maxWeight space qt G ops
    let d := optDist G i j
    return {data:=[4,i.val,j.val],space,clock:=some qt,correct:=fun s =>
      wordsOut s=(if d.Nonempty then [1,sInf d] else [0])} :: cs
def dynamicAPSP := ∀ c ≥ 1, ∃ (p : Program) (B K a d : Nat), c+3≤B ∧ restricted false false false true true p ∧
  ∀ n ≥ 2, ∀ m ≥ n, m≤n^2 → ∀ es : List (Fin n × Fin n × Nat), es.length≤m →
  (es.map (fun (i,j,_) => (i,j))).Nodup → (∀ e ∈ es, e.1≠e.2.1 ∧ 1≤e.2.2 ∧ e.2.2≤n^c) →
  let w := B*clog (n+2)
  let G := fun i j => (es.find? (fun e => e.1=i ∧ e.2.1=j)).map (fun e => e.2.2)
  let qt := K*(clog (n+2))^a
  let ini : Call w := {data:=[0,n,m,es.length]++dagInput es,space:=K*n^d,clock:=some (K*n^d),counted:=false,correct:=fun _ => True}
  ∀ (ops : List (WEvent n)) cs, weightedCalls m (n^c) (K*n^d) qt G ops=some cs →
    let Q := ops.countP (fun o => match o with | .query .. => true | _ => false)
    detSequence p (ini::cs) (qt*(Q+(ops.length-Q)*m))
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/RandomUpdates.lean -/
section
namespace TCS500.Full.D
noncomputable section
open AtlasA.RAM
open scoped BigOperators Classical

def mateOK {n w} (G : UG n) (ε : ℚ) (s : State w) :=
  let mate := fun (i : Fin n) => (s.mem (i.val+1)).toNat
  let size := (s.mem 0).toNat
  (∀ i, mate i=0 ∨ ∃ j : Fin n, mate i=j.val+1 ∧ G i j=true ∧ mate j=i.val+1) ∧
  2*size=countTrue (fun i => mate i ≠ 0) ∧
  ∀ E : Finset (Fin n × Fin n), (∀ e ∈ E, e.1<e.2 ∧ G e.1 e.2=true) →
    (∀ e ∈ E, ∀ f ∈ E, e≠f → e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2) → E.card≤(1+ε)*size
abbrev EdgeUpdate (n : Nat) := Bool × Fin n × Fin n
def matchingCalls {n w} (ε : ℚ) (G : UG n) : List (EdgeUpdate n) → Option (List (Call w))
  | [] => some []
  | (b,i,j)::ops => do
    if i=j ∨ G i j=b then none else
      let H := updG G b i j
      let cs ← matchingCalls ε H ops
      return {data:=[if b then 1 else 2,i.val+1,j.val+1],space:=2^w,correct:=mateOK H ε}::cs
def dynamicMatching := ∀ ε : ℚ, 0<ε → ε<1 → ∀ a ≥ 1, ∃ (B K d : Nat) (p : Program), 1≤B ∧
  restricted false true false true true p ∧ ∀ n ≥ 2, let w := B*clog (n+2)
  let ini : Call w := {data:=[0,n],space:=2^w,correct:=fun _ => True}
  ∀ (ops : List (EdgeUpdate n)) (cs : List (Call w)), ops.length≤n^a → matchingCalls ε (fun _ _ => false) ops=some cs →
    expected p (ini::cs) (K*(n+ops.length*(clog (n+2))^d):Nat) ∧ joint p (ini::cs) (1-1/(n:ℝ)^3)

def minCut {n} (G : UG n) : Nat := sInf {d | ∃ S : Finset (Fin n), S.Nonempty ∧ S≠Finset.univ ∧
  d=countTrue (fun e : Fin n × Fin n => e.1 ∈ S ∧ e.2 ∉ S ∧ G e.1 e.2=true)}
def minCutCalls {n w} (sp qt : Nat) (G : UG n) : List (GEvent n) → Option (List (Call w))
  | [] => some []
  | .put b i j :: ops => do
    if i=j ∨ G i j=b then none else
      let cs ← minCutCalls sp qt (updG G b i j) ops
      return {data:=[if b then 1 else 2,i.val,j.val],space:=sp,correct:=fun _ => True}::cs
  | .query _ _ :: ops => do
    let cs ← minCutCalls sp qt G ops
    return {data:=[3],space:=sp,clock:=some qt,counted:=false,correct:=fun s => wordsOut s=[minCut G]}::cs
def dynamicCut := ∃ (p : Program) (b c : Nat) (B : Nat → Nat), 1≤b ∧
  (∃ m : Machine, ∀ a, ∃ t, detRun m (bin a) t=some (true,bin (B a))) ∧ restricted false true false true true p ∧
  ∀ a ≥ 1, 1≤B a ∧ ∃ C : Nat, ∀ n ≥ 2, let L := clog (n+2)
  let w := B a*L
  let ini : Call w := {data:=[0,n,a],space:=C*n^b,correct:=fun _ => True}
  ∀ (ops : List (GEvent n)) (cs : List (Call w)), ops.length≤n^a → minCutCalls (C*n^b) (C*L^c) (fun _ _ => false) ops=some cs →
    let U := ops.countP (fun o => match o with | .put .. => true | _ => false)
    guarded p (ini::cs) ∧ expected p (ini::cs) (C*(n^b+U*L^c):Nat) ∧ joint p (ini::cs) (1-1/(n:ℝ)^3)

def kruskal {n} (G : WG n) :=
  let es := ((List.finRange n).flatMap (fun i => (List.finRange n).filterMap (fun j =>
    if i<j then (G i j).map (fun v => (v,i,j)) else none)))
  let sorted := es.mergeSort (fun (w,a,b) (v,c,d) => decide (w<v ∨ (w=v ∧ (a<c ∨ (a=c ∧ b≤d)))))
  sorted.foldl (fun (F : UG n) (_,i,j) => if AtlasA.reachable F i j then F else updG F true i j) (fun _ _ => false)
def changes {n} (G H : UG n) :=
  let es := (AtlasA.undirectedList G).filter (fun (i,j) => !(H i j))
  es.length::es.flatMap (fun (i,j) => [i.val+1,j.val+1])
def forestCalls {w n} (sp ut : Nat) (G : WG n) : List (Fin n × Fin n × Option Nat) → Option (List (Call w))
  | [] => some []
  | (i,j,v)::ops => do
    if i=j ∨ ((G i j).isSome=v.isSome) ∨ (∃ z, v=some z ∧ (z=0 ∨ n^4<z)) then none else
      let H := fun a b => if (i=a ∧ j=b) ∨ (i=b ∧ j=a) then v else G a b
      let cs ← forestCalls sp ut H ops
      return {data:=[if v.isSome then 1 else 2,i.val,j.val,v.getD 0],space:=sp,clock:=some ut,correct:=fun s =>
        wordsOut s=changes (kruskal G) (kruskal H)++changes (kruskal H) (kruskal G)}::cs
def dynamicForest := ∀ a ≥ 1, ∀ b ≥ 1, ∃ (B K d k : Nat) (p : Program), 1≤B ∧
  restricted false true false true true p ∧ ∀ n ≥ 2, let L := clog (n+2)
  let w := B*L
  let ini : Call w := {data:=[0,n],space:=K*n^d,clock:=some (K*n^d),correct:=fun _ => True}
  ∀ (ops : List (Fin n × Fin n × Option Nat)) (cs : List (Call w)), ops.length≤n^a → forestCalls (K*n^d) (K*L^k) (fun _ _ => none) ops=some cs →
    guarded p (ini::cs) ∧ joint p (ini::cs) (1-1/(n:ℝ)^b)
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/StaticData.lean -/
section
namespace TCS500.Full.D
noncomputable section
open AtlasA.RAM
open scoped BigOperators Classical
def finished {w} (p : Program) : Nat → State w → Option (State w)
  | 0,_ => none
  | t+1,s => match step p s with | .halt _ => some s | .go u => finished p t u | .draw _ => none
def staticDictionary := ∀ d ≥ 1, ∃ (p q : Program) (C : Nat), 3≤C ∧
  restricted true false false true true p ∧ restricted true false false true true q ∧
  ∀ n ≥ 2, ∀ w ≥ clog (n+1), w≤d*clog (n+1) →
  ∀ rows : List (Fin (2^w) × Fin (2^w)), rows.length=n → (rows.map Prod.fst).Nodup →
  let raw := rows.flatMap (fun (k,v) => [k.val,v.val])
  let s : State w := {init w [] [n,w] with limit:=C*n, mem:=fun a => BitVec.ofNat w (raw.getD a 0)}
  ∃ doneS, finished p (C*n) s=some doneS ∧ ∀ key : Fin (2^w),
    let query : State w := {init w [] [n,w,key.val] with limit:=C*n,mem:=doneS.mem}
    detOut q C query (fun out => out=match rows.find? (fun kv => kv.1=key) with
      | none => [0,0] | some (_,v) => [1,v.val])
def setDisjoint := ∀ (p q : Program) (S T : Nat → Nat),
  restricted false true false true true p → restricted false true false true true q →
  (∀ N ≥ 2, N≤S N ∧ S N≤N^2 ∧ 1≤T N) →
  (∀ N ≥ 2, ∀ sets : List (List Nat), sets≠[] → (sets.map List.length).sum=N →
    (∀ A ∈ sets, A.Nodup ∧ A≠[] ∧ ∀ j ∈ A, 1≤j ∧ j≤N) →
    let w := ⌈10*lg (N+2)⌉₊
    let s := init w ([N,sets.length]++sets.flatMap (fun A => A.length::A)) []
    ∃ t : Nat,
      let pre := fun (r : Fin t → BitVec w) => AtlasA.RAM.run p t r s
      (∀ r, ∃ b v, pre r=some (b,v) ∧ v.length≤S N) ∧
      ∀ i j : Fin sets.length,
      let result := fun (a : (Fin t → Fin (2^w)) × (Fin (T N) → Fin (2^w))) => do
        let (_,v) ← pre (fun z => BitVec.ofNat w (a.1 z).val)
        AtlasA.RAM.run q (T N) (fun z => BitVec.ofNat w (a.2 z).val) (init w v [N,sets.length,i.val+1,j.val+1,v.length])
      (∀ a, (result a).isSome) ∧
      2*Fintype.card ((Fin t → Fin (2^w)) × (Fin (T N) → Fin (2^w))) ≤
        3*countTrue (fun a => ∃ b o, result a=some (b,o) ∧ (b=true ↔ ∀ z ∈ sets[i], z ∉ sets[j]))) →
  ∃ (c : ℝ) (b N₀ : Nat), 0<c ∧ ∀ N ≥ max 2 N₀, c*N^2 ≤ S N*(T N)^2*(lg (N+2))^b
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/OrdersEdits.lean -/
section
namespace TCS500.Full.D
open AtlasA.RAM
open scoped Classical
noncomputable section
def topoCalls {n w} (order : State w → Equiv.Perm (Fin n)) (K k : Nat) (G : UG n) (m : Nat) :
    List (GEvent n) → Option (List (Call w))
  | [] => some []
  | .put b i j :: ops => do
    if !b ∨ i=j ∨ G i j=true ∨ AtlasA.reachable G j i then none else
      let H := fun x y => if x=i ∧ y=j then true else G x y
      let cs ← topoCalls order K k H (m+1) ops
      return {data:=[1,i.val,j.val],space:=K*(n+m+1)*(clog (n+2))^k,correct:=fun s => ∀ x y, H x y=true → order s x < order s y}::cs
  | .query i j :: ops => do
    let cs ← topoCalls order K k G m ops
    return {data:=[2,i.val,j.val],space:=K*(n+m)*(clog (n+2))^k,clock:=some K,counted:=false,correct:=fun s => wordsOut s=[(decide (order s i < order s j)).toNat],links:=fun a b => order a=order b}::cs
def topologicalUpdates := ∃ (B K k : Nat) (p : Program), 3≤B ∧ restricted false true false true true p ∧
  ∃ ord : (n : Nat) → State (B*clog (n+2)) → Equiv.Perm (Fin n), ∀ η : ℝ, 0<η → ∃ C : Nat,
  ∀ n ≥ 2, let w := B*clog (n+2)
  let ini : Call w := {data:=[0,n],space:=K*n*(clog (n+2))^k,correct:=fun _ => True}
  ∀ ops (cs : List (Call w)), topoCalls (ord n) K k (fun _ _ => false) 0 ops=some cs →
    let m := ops.countP (fun o => match o with | .put .. => true | _ => false)
    guarded p (ini::cs) ∧ expected p (ini::cs) (C*((n+m:Nat):ℝ)^(1+η)) ∧ ∀ t r, (watch p (ini::cs) t r).correct=true

inductive StringOp (a : Nat) where | insert (i : Nat) (v : Fin a) | delete (i : Nat) | subst (i : Nat) (v : Fin a)
def StringOp.apply {a} (s : List (Fin a)) : StringOp a → Option (List (Fin a))
  | .insert i v => if i≤s.length ∧ s.length<a then some (s.take i++[v]++s.drop i) else none
  | .delete i => if i<s.length then some (s.take i++s.drop (i+1)) else none
  | .subst i v => if i<s.length then some (s.set i v) else none
def StringOp.data {a} : StringOp a → List Nat
  | .insert i v => [1,i,v.val+1] | .delete i => [2,i] | .subst i v => [3,i,v.val+1]
def editCalls {n w} (factor sp qt : Nat) (s t : List (Fin n)) :
    List (Option (Bool × StringOp n)) → Option (List (Call w))
  | [] => some []
  | none::ops => do
    let cs ← editCalls factor sp qt s t ops
    let d := chainCost Change s t
    return {data:=[1],space:=sp,clock:=some qt,counted:=false,correct:=fun st => ∃ z, wordsOut st=[z] ∧ d≤z ∧ z≤factor*d}::cs
  | some (b,o)::ops => do
    let u ← o.apply (if b then s else t)
    let cs ← editCalls factor sp qt (if b then u else s) (if b then t else u) ops
    return {data:=2::b.toNat::o.data,space:=sp,correct:=fun _ => True}::cs
def dynamicEdit := ∃ (p : Program) (B A K k : Nat), 1≤B ∧ 1≤A ∧ restricted false true false true true p ∧
  ∀ n ≥ 2, let w := B*clog (n+2)
  ∀ s t : List (Fin n), s.length≤n → t.length≤n →
  let ini : Call w := {data:=[0,n,s.length,t.length]++(s++t).map (fun z => z.val+1),space:=K*n^k,clock:=some (K*n^k),counted:=false,correct:=fun _ => True}
  ∀ ops (cs : List (Call w)), editCalls A (K*n^k) K s t ops=some cs →
    guarded p (ini::cs) ∧ expected p (ini::cs) (K*(ops.countP Option.isSome)*(clog (n+2))^k:Nat) ∧
    ∀ j : Fin cs.length, (ops[j.val]?.join).isNone →
      joint p (ini::(cs.zipIdx.map (fun (c,i) => if i=j.val then c else {c with correct:=fun _ => True}))) (2/3)
end
end TCS500.Full.D
end


/-- The TCS-6586 predicate from this collection of definitions. -/
noncomputable def TCS500_D_Strings := @TCS500.Full.D.staticDictionary


