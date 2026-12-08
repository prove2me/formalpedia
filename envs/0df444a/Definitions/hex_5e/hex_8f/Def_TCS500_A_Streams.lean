-- Prove2me | Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams
-- name    : TCS500_A_Streams
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:00.141504+00:00
-- url     : https://prove2.me/theorems/5e8f0344-0b51-52c9-aeb1-9e35d0805a84
-- title:
--   TCS500 · Trees, stream computation and arithmetic
-- statement:
--   Defines tree operations, streaming computations, and optimization and arithmetic predicates with worst-case bounds.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0002, TCS-0008, TCS-0136, TCS-0388, TCS-0519, TCS-0809, TCS-0954, TCS-0969, TCS-0980, TCS-0984, TCS-0998, TCS-6510, TCS-6554, TCS-6556, TCS-6564, TCS-7192, TCS-7268, TCS-7358, TCS-7376, TCS-7400, TCS-7418, TCS-7431.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Trees.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Streams.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/More.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Arithmetic.lean

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupA/Trees.lean -/
section
namespace AtlasA
structure ForestMonoid (a n : Nat) where
  zero : Fin n
  op : Fin n → Fin n → Fin n
  trans : Fin a → Fin n → Fin n
  final : Fin n → Bool
  unitL : ∀ v, op zero v=v
  unitR : ∀ v, op v zero=v
  assoc : ∀ x y z, op (op x y) z=op x (op y z)
def ForestMonoid.code {a n} (A : ForestMonoid a n) := codeNat a ++ codeNat n ++ codeNat A.zero.val ++
  (List.ofFn fun i => (List.ofFn fun j => codeNat (A.op i j).val).flatten).flatten ++
  (List.ofFn fun l => (List.ofFn fun i => codeNat (A.trans l i).val).flatten).flatten ++ List.ofFn A.final
structure OrderedTree (a : Nat) where
  verts : Finset (List Nat)
  label : (v : List Nat) → v ∈ verts → Fin a
  root : [] ∈ verts
  closed : ∀ v i, v++[i] ∈ verts → v ∈ verts ∧ ∀ j < i, v++[j] ∈ verts
def treeR {a} (T : OrderedTree a) (r : Nat) (xs : List {v // v ∈ T.verts}) :=
  match r,xs with
  | 0,[i,j] => i.val.IsPrefix j.val ∧ i.val≠j.val
  | 1,[i,j] => ∃ p u v, i.val=p++[u] ∧ j.val=p++[v] ∧ u<v
  | r+2,[v] => (T.label v.val v.property).val=r
  | _,_ => False
def ForestMonoid.accept {a n} (A : ForestMonoid a n) (T : OrderedTree a) :=
  ∃ run : List Nat → Fin n, A.final (run [])=true ∧ ∀ v, ∀ h : v ∈ T.verts,
    let kids := (List.range T.verts.card).filter fun j => v++[j] ∈ T.verts
    run v=A.trans (T.label v h) ((kids.map fun j => run (v++[j])).foldl A.op A.zero)
def TCS6564 := Recursive fun x => ∃ (a n : Nat) (A : ForestMonoid a n), 0<a ∧ x=A.code ∧ ∃ f,
  relSentence ([2,2]++List.replicate a 1) f ∧ ∀ T, A.accept T ↔ f.eval (RAtom.val (treeR T)) (fun _ => ⟨[],T.root⟩)

structure TreeParity (a n : Nat) where
  start : Fin n
  step : List (Fin n × Fin a × Fin n × Fin n)
  priority : Fin n → Nat
def TreeParity.code {a n} (A : TreeParity a n) := codeNat a ++ codeNat n ++ codeNat A.start.val ++
  (List.ofFn fun i => codeNat (A.priority i)).flatten ++ tuple (A.step.map fun (i,s,j,k) => natListCode [i.val,s.val,j.val,k.val])
def TreeParity.accept {a n} (A : TreeParity a n) (w : Bits → Fin a) :=
  ∃ run : Bits → Fin n, run []=A.start ∧ (∀ v, (run v,w v,run (v++[false]),run (v++[true])) ∈ A.step) ∧
  ∀ branch : Nat → Bool, let inf := fun p => ∀ t : Nat, ∃ j ≥ t, A.priority (run ((List.range j).map branch))=p
    ∃ p, p%2=0 ∧ inf p ∧ ∀ q, inf q → q≤p
def TCS7431 := Recursive fun x => ∃ (a n lo hi : Nat) (A : TreeParity a n), 0<a ∧ lo≤hi ∧ x=codeNat lo ++ codeNat hi ++ A.code ∧
  ∃ (m : Nat) (B : TreeParity a m), (∀ s, lo≤B.priority s ∧ B.priority s≤hi) ∧ ∀ w, A.accept w ↔ B.accept w

inductive MSO
  | eq (i j : Nat) | child (b : Bool) (i j : Nat) | mem (i X : Nat)
  | neg (p : MSO) | both (p q : MSO) | exNode (i : Nat) (p : MSO) | exSet (X : Nat) (p : MSO)
def MSO.code : MSO → Bits
  | .eq i j => [false,false,false]++codeNat i++codeNat j
  | .child b i j => [false,false,true,b]++codeNat i++codeNat j
  | .mem i X => [false,true,false]++codeNat i++codeNat X
  | .neg p => [false,true,true]++p.code | .both p q => [true,false,false]++p.code++q.code
  | .exNode i p => [true,false,true]++codeNat i++p.code | .exSet i p => [true,true,false]++codeNat i++p.code
def MSO.free : MSO → Finset Nat × Finset Nat
  | .eq i j | .child _ i j => ({i,j},∅)
  | .mem i X => ({i},{X})
  | .neg p => p.free | .both p q => (p.free.1 ∪ q.free.1,p.free.2 ∪ q.free.2)
  | .exNode i p => (p.free.1.erase i,p.free.2) | .exSet i p => (p.free.1,p.free.2.erase i)
def MSO.val : MSO → (Nat → Bits) → (Nat → Set Bits) → Prop
  | .eq i j,n,_ => n i=n j | .child b i j,n,_ => n j=n i++[b] | .mem i X,n,s => n i ∈ s X
  | .neg p,n,s => ¬p.val n s | .both p q,n,s => p.val n s ∧ q.val n s
  | .exNode i p,n,s => ∃ u, p.val (Function.update n i u) s | .exSet i p,n,s => ∃ X, p.val n (Function.update s i X)
def MSO.rel (p : MSO) (X Y : Set Bits) := p.val (fun _ => []) (fun i => if i=0 then X else Y)
def TCS7418 := Recursive fun x => ∃ p : MSO, x=p.code ∧ p.free=(∅,{0,1}) ∧
  ∃ q : MSO, q.free.1=∅ ∧ q.free.2 ⊆ {0,1} ∧ (∀ X Y, q.rel X Y → p.rel X Y) ∧
    ∀ X, (∃ Y, p.rel X Y) → ∃! Y, q.rel X Y

inductive MELL | atom (id : Nat) (dual : Bool) | one | bot | tens (p q : MELL) | par (p q : MELL)
               | bang (p : MELL) | why (p : MELL)
def MELL.code : MELL → Bits
  | .atom n b => codeNat 0 ++ [b] ++ codeNat n | .one => codeNat 1 | .bot => codeNat 2
  | .tens p q => codeNat 3 ++ p.code ++ q.code | .par p q => codeNat 4 ++ p.code ++ q.code
  | .bang p => codeNat 5 ++ p.code | .why p => codeNat 6 ++ p.code
inductive Provable : List MELL → Prop where
  | ax (i) : Provable [.atom i false,.atom i true]
  | one : Provable [.one]
  | perm {Δ Γ : List MELL} : Δ.Perm Γ → Provable Δ → Provable Γ
  | tens {Γ Δ p q} : Provable (p::Γ) → Provable (q::Δ) → Provable (.tens p q::(Γ++Δ))
  | par {Γ p q} : Provable (p::q::Γ) → Provable (.par p q::Γ)
  | bot {Γ} : Provable Γ → Provable (.bot::Γ)
  | der {Γ p} : Provable (p::Γ) → Provable (.why p::Γ)
  | weak {Γ p} : Provable Γ → Provable (.why p::Γ)
  | contract {Γ p} : Provable (.why p::.why p::Γ) → Provable (.why p::Γ)
  | promote {Γ : List MELL} {p : MELL} : Provable (p::Γ.map MELL.why) → Provable (.bang p::Γ.map MELL.why)
def TCS7192 := Recursive fun x => ∃ Γ : List MELL, x=tuple (Γ.map MELL.code) ∧ Provable Γ

inductive RTerm (k : Nat) | datum | old (i : Fin k) | new (i : Fin k) | z (c : Int)
def RTerm.code {k} : RTerm k → Bits
  | .datum => codeNat 0 | .old i => codeNat 1 ++ codeNat i.val | .new i => codeNat 2 ++ codeNat i.val | .z c => codeNat 3 ++ intCode c
def RTerm.val {k} (z : Int) (o v : Fin k → Int) : RTerm k → Int | .datum => z | .old i => o i | .new i => v i | .z c => c
abbrev Guard (k : Nat) := Fml (Option (Bool × RTerm k × RTerm k))
structure RegAut (a n k : Nat) where
  start : Fin n
  final : Fin n → Bool
  table : Fin n → Fin a → Fin n → Guard k
  valid : ∀ i s j, (table i s j).all (fun _ => True) (fun _ => False)
def guardByte {k} : Option (Bool × RTerm k × RTerm k) → Bits
  | none => [false] | some (b,u,v) => [true,b] ++ u.code ++ v.code
def RegAut.code {a n k} (A : RegAut a n k) := [a,n,k,A.start.val].flatMap codeNat ++ List.ofFn A.final ++
  (List.ofFn fun i => (List.ofFn fun l => (List.ofFn fun j => (A.table i l j).code guardByte).flatten).flatten).flatten
def RegAut.run {a n k} (A : RegAut a n k) (w : List (Fin a × Int))
    (p : Fin (w.length+1) → Fin n × (Fin k → Int)) :=
  p 0=(A.start,fun _ => 0) ∧ A.final (p (Fin.last _)).1=true ∧
  ∀ i : Fin w.length, let (q,o):=p i.castSucc; let (r,v):=p i.succ; let (l,z):=w[i]
    (A.table q l r).eval (fun g (_ : Nat→Unit) => match g with | none => True | some (b,s,t) => if b then s.val z o v<t.val z o v else s.val z o v=t.val z o v) (fun _ => ())
def TCS0136 := ∃ M : TM, Deterministic M ∧ ∀ (a n k : Nat) (A : RegAut a n k), 0<a →
  (∀ w p q, A.run w p → A.run w q → p=q) → ∃ t r, M.exec A.code (fun _=>false) t (initial M)=some r ∧ (r.yes=true ↔ ∀ w, ∃ p, A.run w p)
end AtlasA
end


/- Source: Atlas500/GroupA/Streams.lean -/
section
namespace AtlasA.Stream
attribute [local instance] Classical.propDecidable
inductive SMove | hold | read | rewind
inductive Op (Q Γ I : Type)
  | halt
  | go (q : Q) (par : Motion) (stream : SMove) (write : I → Γ) (move : I → Motion) (emit : Option Bool)
structure Machine where
  states : Nat
  alphabet : Nat
  tapes : Nat
  table : Fin (states+1) → InSym → InSym → (Fin tapes → Fin (alphabet+1)) → Bool →
    Op (Fin (states+1)) (Fin (alphabet+1)) (Fin tapes)
structure St (M : Machine) where
  q : Fin (M.states+1)
  par : Int
  cursor : Nat
  passes : Nat
  h : Fin M.tapes → Int
  lo : Fin M.tapes → Int
  hi : Fin M.tapes → Int
  cells : Fin M.tapes → Int → Fin (M.alphabet+1)
  out : Bits
  done : Bool
def start (M : Machine) : St M := ⟨0,0,0,1,fun _=>0,fun _=>0,fun _=>0,fun _ _=>0,[],false⟩
def used {M} (s : St M) (countOut : Bool) :=
  M.states.log2+1 + (List.ofFn (fun i => (s.hi i-s.lo i+1).toNat)).sum * (M.alphabet.log2+1) +
    if countOut then s.out.length else 0
def step {M} (params input : Bits) (coin : Bool) (s : St M) : St M := if s.done then s else
  match M.table s.q (symbolAt params s.par) (symbolAt input s.cursor) (fun i => s.cells i (s.h i)) coin with
  | .halt => {s with done := true}
  | .go q p a w m e =>
    let h := fun i => shift (s.h i) (m i)
    let (cursor,passes) := match a with
      | .hold => (s.cursor,s.passes) | .read => (min (input.length+1) (s.cursor+1),s.passes)
      | .rewind => if s.cursor=input.length+1 then (0,s.passes+1) else (s.cursor,s.passes)
    {q,par := max 0 (min ((params.length+1 : Nat) : Int) (shift s.par p)),cursor,passes,h
     lo := fun i => min (s.lo i) (h i), hi := fun i => max (s.hi i) (h i),
     cells := fun i j => if s.h i=j then w i else s.cells i j,
     out := match e with | none => s.out | some b => b::s.out, done := false}
def atTime (M : Machine) (params input : Bits) (coins : Nat → Bool) : Nat → St M
  | 0 => start M | t+1 => step params input (coins t) (atTime M params input coins t)
def resource (M : Machine) (params input : Bits) (s p : Nat) (countOut : Bool) :=
  ∀ coins t, let r := atTime M params input coins t; used r countOut ≤ s ∧ r.passes≤p
def halts (M : Machine) (params input : Bits) (ok : Bits → Prop) := ∀ coins,
  ∃ t, let r := atTime M params input coins t; r.done=true ∧ ok r.out.reverse
/-- A final output is written only once the last pass has reached its right
endmarker. Once any output is present the machine cannot return to the stream. -/
def finalOutput (M : Machine) (params input : Bits) :=
  ∀ coins t, let r := atTime M params input coins t
    (r.done=true ∨ r.out≠[]) → r.cursor=input.length+1
noncomputable def prob (M : Machine) (params input : Bits) (ok : Bits → Prop) : ℝ :=
  sSup (Set.range fun t : Nat => (((allBits t).countP fun c => decide (
    let r := atTime M params input (fun i => c.getD i false) t
    r.done=true ∧ ok r.out.reverse)) : ℝ)/2^t)
def edgeBits {n} (es : List (Fin n × Fin n)) := es.flatMap fun (u,v) => codeNat u.val++codeNat v.val
def TCS6556 := ∃ (A : Machine) (C a b : Nat), ∀ (n : Nat) (g : Graph n) (s t : Fin n) (es : List (Fin n × Fin n)),
  2≤n → s≠t → (∀ i, g i i=false) → es.Perm (arcList g) →
  let args := natListCode [n,s.val,t.val]; let x:=edgeBits es
  resource A args x (C*n*logSize n^a) (C*logSize n^b) true ∧
    finalOutput A args x ∧ halts A args x (fun y => ∃ b, y=[b]) ∧
    prob A args x (fun y => y=[decide (reachable g s t)])≥2/3

noncomputable def lis (xs : List Nat) := sSup {k : Nat | ∃ ys : List Nat, ys.Sublist xs ∧ ys.Pairwise (·<·) ∧ ys.length=k}
def validSeq (n : Nat) (xs : List Nat) := xs.length=n ∧ ∀ i ∈ xs, 1 ≤ i ∧ i ≤ n
def lisGood (A : Machine) := ∀ n ≥ 1, ∀ xs, validSeq n xs →
  let x := natListCode xs; let args:=bin n
  finalOutput A args x ∧ halts A args x (fun y => ∃ k, y=bin k) ∧
    (∀ coins t, (atTime A args x coins t).passes=1) ∧
    prob A args x (fun y => ∃ k : Nat, y=bin k ∧ k≤lis xs ∧ lis xs≤2*k)≥2/3
def lisSpace (A : Machine) (n : Nat) (s : Nat) := ∀ xs, validSeq n xs → resource A (bin n) (natListCode xs) s 1 true
def TCS0969 (f : Nat → ℝ) :=
  (∃ (A : Machine) (C : ℝ) (N : Nat), lisGood A ∧ 0<C ∧ ∀ n ≥ max 1 N, ∃ s, lisSpace A n s ∧ s≤C*f n) ∧
  ∀ A, lisGood A → ∃ (c : ℝ) (N : Nat), 0<c ∧ ∀ n ≥ max 1 N, ∀ s, lisSpace A n s → c*f n≤s

/-- The task asks for an asymptotic answer: changing finitely many values
of a submitted rate, including at small n where log n may vanish, is harmless. -/
theorem lis_rate_eventually {f g : Nat → ℝ} {m : Nat}
    (same : ∀ n ≥ m, f n=g n) (answer : TCS0969 f) : TCS0969 g := by
  obtain ⟨⟨A,C,N,ok,pos,upper⟩,lower⟩ := answer
  constructor
  · refine ⟨A,C,max N m,ok,pos,?_⟩
    intro n hn
    rw [←same n (by omega)]
    exact upper n (by omega)
  · intro B hb
    obtain ⟨c,N,pos,bound⟩ := lower B hb
    refine ⟨c,max N m,pos,?_⟩
    intro n hn
    rw [←same n (by omega)]
    exact bound n (by omega)

noncomputable def pointCost {d} (x y : Fin d → Nat) : ℝ := Real.sqrt (∑ i, ((x i : ℝ)-y i)^2)
noncomputable def mst {d n} (xs : Fin n → Fin d → Nat) := sInf {v : ℝ |
  ∃ g : Graph n, simple g ∧ connected g ∧ edges g+1=n ∧
    v=((undirectedList g).map fun (u,w) => pointCost (xs u) (xs w)).sum}
def TCS7376 := ∃ (A : Machine) (C K k : Nat), 1≤C ∧ 1≤K ∧ 1≤k ∧
  ∀ (n d Δ : Nat) (xs : Fin n → Fin d → Nat), 2≤n → 1≤d → 2≤Δ → Function.Injective xs →
    (∀ i j, xs i j≤Δ) →
    let args := natListCode [n,d,Δ]; let x := (List.ofFn fun i => (List.ofFn fun j => codeNat (xs i j)).flatten).flatten
    resource A args x (K*(d*logSize n*logSize Δ)^k) 1 false ∧
      finalOutput A args x ∧ halts A args x (fun y => ∃ q, y=ratCode q) ∧
      prob A args x (fun y => ∃ q : ℚ, y=ratCode q ∧ mst xs≤q ∧ (q:ℝ)≤C*mst xs)≥2/3

def matching {n} (g : Graph n) (es : List (Fin n × Fin n)) := es.Nodup ∧ (∀ e ∈ es, e ∈ undirectedList g) ∧
  (es.flatMap fun (i,j) => [i,j]).Nodup
noncomputable def biggest {n} (g : Graph n) := sSup {r | ∃ es, matching g es ∧ es.length=r}
def TCS7400 := ∃ (A : Machine) (g : Nat → Nat) (F : Bits → Bits) (k : Nat), Computed F ∧
  (∀ n ≥ 2, 1≤g n ∧ F (bin n)=bin (g n)) ∧ ∀ (n : Nat) (G : Graph n) (e : ℚ), n≥1 → simple G → 0<e → e≤1/2 →
    let args := pair (bin n) (ratCode e); let orders := (undirectedList G).permutations
    (∀ es ∈ orders, resource A args (edgeBits es) (g ⌈1/e⌉₊ * n*logSize n^k) 1 true ∧
      finalOutput A args (edgeBits es) ∧
      halts A args (edgeBits es) (fun y => ∃ out, matching G out ∧ y=edgeBits out)) ∧
    (orders.map fun es => prob A args (edgeBits es) (fun y => ∃ out, matching G out ∧ y=edgeBits out ∧
      (1-(e:ℝ))*biggest G ≤ out.length)).sum ≥ (2/3 : ℝ)*orders.length

noncomputable def walkP {n} (g : Graph n) (i j : Fin n) : ℝ := let d:=((List.finRange n).filter fun v => g i v).length
  if d=0 then (if i=j then 1 else 0) else (if g i j then 1/(d:ℝ) else 0)
noncomputable def law {n l} (g : Graph n) (s : Fin n) (p : Fin (l+1) → Fin n) :=
  if p 0=s then ∏ i : Fin l, walkP g (p i.castSucc) (p i.succ) else 0
def TCS0980 := ∃ (A : Machine) (C a b : Nat), ∀ (n l : Nat) (g : Graph n) (s : Fin n) (es : List (Fin n × Fin n)),
  1≤l → l≤n → es.Perm (arcList g) →
  let args := natListCode [n,l,s.val]; let x:=edgeBits es
  let outs := fun p : Fin (l+1) → Fin n => wordCode (List.ofFn p)
  resource A args x (C*n*logSize n^a) (C*logSize n^b) true ∧
  finalOutput A args x ∧ prob A args x (fun y => ∃ p, p 0=s ∧ y=outs p)=1 ∧
  (∑ p : Fin (l+1) → Fin n, |prob A args x (fun y => y=outs p) - law g s p|) ≤ 1/50

def charged (M : TM) (args : Bits) (budget : Nat) (out : Bits) :=
  ∃ r, M.exec args (fun _ => false) budget (initial M)=some r ∧ r.output=out ∧ r.work≤budget ∧ out.length≤budget
inductive MergeTree (n : Nat) where | leaf (x : Fin n) | node (a b : MergeTree n)
def MergeTree.leaves {n} : MergeTree n → List (Fin n) | .leaf i => [i] | .node a b => a.leaves++b.leaves
def MergeTree.join {n} (leaf : Fin n → Bits) (merge : Bits → Bits → Bits) : MergeTree n → Bits
  | .leaf i => leaf i | .node a b => merge (a.join leaf merge) (b.join leaf merge)
def TCS0998 := ∀ f : (n : Nat) → List (Fin n) → Bool,
  (∀ n ≥ 2, ∀ xs ys : List (Fin n), 0<xs.length → xs.length≤n → xs.Perm ys → f n xs=f n ys) →
  (∃ (M : TM) (C k : Nat), Deterministic M ∧ ∀ n ≥ 2, ∃ (s : Bits) (step : Bits → Fin n → Bits) (out : Bits → Bool),
    let b:=C*logSize n^k
    charged M (pair (bin n) [false,false]) b s ∧ ∀ xs : List (Fin n), xs.length≤n →
    let h:=xs.foldl step s
    (∀ i, xs.length<n → charged M (pair (bin n) ([false,true]++pair h (bin i.val))) b (step h i)) ∧
    (0<xs.length → out h=f n xs ∧ charged M (pair (bin n) ([true]++h)) b [out h])) →
  ∃ (M : TM) (C k : Nat), Deterministic M ∧ ∀ n ≥ 2, ∃ (leaf : Fin n → Bits) (merge : Bits → Bits → Bits) (dec : Bits → Bool),
    let b:=C*logSize n^k
    (∀ i, charged M (pair (bin n) ([false,false]++bin i.val)) b (leaf i)) ∧
    ∀ tr : MergeTree n, tr.leaves.length≤n →
    let h:=tr.join leaf merge
    (∀ a b', tr=.node a b' → charged M (pair (bin n) ([false,true]++pair (a.join leaf merge) (b'.join leaf merge))) b h) ∧
    dec h=f n tr.leaves ∧ charged M (pair (bin n) ([true]++h)) b [dec h]
end AtlasA.Stream
end


/- Source: Atlas500/GroupA/More.lean -/
section
namespace AtlasA
attribute [local instance] Classical.propDecidable
abbrev CNF3 := List (List (Bool × Nat))
def cnfBytes (F : CNF3) := codeNat F.length ++ (F.flatMap fun c => codeNat c.length ++ c.flatMap fun (b,i) => b::codeNat i)
def satisfiable (F : CNF3) := ∃ v : Nat → Bool, ∀ c ∈ F, ∃ l ∈ c, v l.2=l.1
/-- Here no clause-width restriction is imposed. The deterministic verifier
rejects all malformed inputs and every certificate for every satisfiable CNF,
including certificates longer than the short-witness guarantee. -/
def TCS0002 := ∃ (V : Lang) (c k : Nat), P V ∧
  (∀ x, V x → ∃ (F : CNF3) (π : Bits), x=pair (cnfBytes F) π ∧ ¬satisfiable F) ∧
  ∀ F : CNF3, ¬satisfiable F → ∃ π : Bits, π.length≤poly c k (cnfBytes F).length ∧ V (pair (cnfBytes F) π)
def answers (next : Bits → Bits) (input random : Bits) (π : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let old := answers next input random π n
    old ++ [π (unsigned (next (tuple [input,random,natListCode old])))]
def pcpAccept (next finish : Bits → Bits) (x R : Bits) (π : Nat → Nat) (q : Nat) :=
  finish (tuple [x,R,natListCode (answers next x R π q)])=[true]
def TCS7268 := ∃ (next finish : Bits → Bits) (a b q k : Nat), FP next ∧ FP finish ∧ 0<a ∧ 0<b ∧ 0<q ∧ 0<k ∧
  ∀ F : CNF3, (∀ c ∈ F, c.length≤3 ∧ ∀ l ∈ c, 0<l.2) →
    let x:=cnfBytes F; let N:=x.length; let m:=(N+2)^b; let r:=((N+2)^a-1).log2+1
    let proof := fun (p : Fin m → Fin m) i => if h : i<m then (p ⟨_,h⟩).val else 0
    (∀ p R, R ∈ allBits r → ∀ j<q, unsigned (next (tuple [x,R,natListCode (answers next x R (proof p) j)]))<m) ∧
    (satisfiable F → ∃ p, ∀ R ∈ allBits r, pcpAccept next finish x R (proof p) q) ∧
    (¬satisfiable F → ∀ p, (N+2)*((allBits r).countP (fun R => decide (pcpAccept next finish x R (proof p) q)))^k ≤ (2^r)^k)

def byteList (xs : List Nat) := (List.intercalate [[true,false]] (xs.map fun n => (bin n).map fun b => [false,b])).flatten
def SteinerInput {n} (g : Graph n) (terms : Finset (Fin n)) (w : Fin n → Fin n → ℚ) :=
  let es:=undirectedList g
  byteList ([n]++(List.range n).map (·+1)++[es.length]++(es.flatMap fun (i,j) =>
    [i.val+1,j.val+1,(w i j).num.natAbs,(w i j).den])++[terms.card]++
    ((List.finRange n).filter (· ∈ terms)).map (fun i => i.val+1))
def steiner {n} (g : Graph n) (ts : Finset (Fin n)) (fs : List (Fin n × Fin n)) :=
  let vs:=ts ∪ (fs.flatMap (fun (i,j) => [i,j])).toFinset
  fs.Nodup ∧ (∀ e ∈ fs, e ∈ undirectedList g) ∧ fs.length+1=vs.card ∧
    ∀ i ∈ vs, ∀ j ∈ vs, reachable (fun a b => decide ((a,b) ∈ fs ∨ (b,a) ∈ fs)) i j
def steinerOut {n} (g : Graph n) (fs : List (Fin n × Fin n)) :=
  byteList (fs.length::fs.map fun e => (undirectedList g).idxOf e+1)
noncomputable def steinerRatio (r : ℝ) := 1≤r ∧ ∃ (M : TM) (c d : Nat),
  (∀ x ω, ∃ z, M.exec x ω (poly c d x.length) (initial M)=some z) ∧
  ∀ (n : Nat) (g : Graph n) (ts : Finset (Fin n)) (w : Fin n → Fin n → ℚ),
    simple g → connected g → 2≤ts.card → (∀ i j, w i j≥0 ∧ w i j=w j i) →
    let x:=SteinerInput g ts w; let budget:=poly c d x.length
    ∃ out : Bits → List (Fin n × Fin n), (∀ coins ∈ allBits budget, ∃ z,
      M.exec x (fun i => coins.getD i false) budget (initial M)=some z ∧
      steiner g ts (out coins) ∧ (out coins).Pairwise (fun a b => (undirectedList g).idxOf a < (undirectedList g).idxOf b) ∧
      z.output=steinerOut g (out coins)) ∧
    ∀ fs, steiner g ts fs →
      (((allBits budget).map fun t => ((out t).map fun (i,j) => (w i j : ℝ)).sum).sum) ≤
        2^budget*r*(fs.map fun (i,j) => (w i j : ℝ)).sum
noncomputable def steinerOptRatio := sInf {r : ℝ | steinerRatio r}
def TCS7358 (answer : ℝ) := |answer-steinerOptRatio|≤1/100
theorem steiner_of_bounds {L U : ℝ} (lower : L≤steinerOptRatio)
    (upper : steinerOptRatio≤U) (width : U-L≤1/50) : TCS7358 ((L+U)/2) :=
  midpoint_error lower upper width

def combos : List (List Nat) → List (List Nat)
  | [] => [[]] | a::as => a.flatMap fun i => (combos as).map (i::·)
structure LLL (n m : Nat) where
  dom : Fin m → Nat
  pos : ∀ j, 0<dom j
  law : (j : Fin m) → Fin (dom j) → ℚ
  nonneg : ∀ j v, 0≤law j v
  total : ∀ j, ∑ v, law j v=1
  names : Fin m → Nat
  distinct : Function.Injective names
  vars : Fin n → List (Fin m)
  uniq : ∀ i, (vars i).Nodup
  bad : Fin n → List Nat → Bool
def LLL.dep {n m} (I : LLL n m) (i j : Fin n) := decide (i≠j ∧ ∃ v ∈ I.vars i, v ∈ I.vars j)
def LLL.badFor {n m} (I : LLL n m) (i : Fin n) (v : (j : Fin m) → Fin (I.dom j)) := I.bad i ((I.vars i).map fun j => (v j).val)
noncomputable def LLL.badProb {n m} (I : LLL n m) (i : Fin n) := ∑ v : ((j : Fin m) → Fin (I.dom j)),
  if I.badFor i v then ∏ j, I.law j (v j) else 0
def LLL.info {n m} (I : LLL n m) (i : Fin n) :=
  tuple ((I.vars i).map fun j => codeNat (I.names j) ++ codeNat (I.dom j) ++ (List.ofFn fun v => ratCode (I.law j v)).flatten) ++
    (combos ((I.vars i).map fun j => List.range (I.dom j))).map (I.bad i)
def TCS6554 := ∃ c ≥ 2, ∀ d ≥ 2, ∃ (A : LocalProc) (K : Nat), ∀ (n m : Nat) (I : LLL n m) (N : Net n) (id : Fin n → Nat),
  2≤n → N.g=I.dep → maxDeg N≤d → idOK id → (∀ i, I.badProb i*d^c<1/2) →
    protocol A N (fun i => pair (localInput N id [d] true i) (I.info i)) none (K*logSize (logSize n)) (1-1/(n:ℚ)^3)
      (fun y => ∃ v : (j : Fin m) → Fin (I.dom j), ∀ i, I.badFor i v=false ∧ y i=natListCode ((I.vars i).map fun j => (v j).val))

inductive Probe where | ask (id port : Nat) | answer (port : Option Nat)
def Probe.code : Probe → Bits
  | .ask id j => [false]++codeNat id++codeNat j | .answer none => [true,false]
  | .answer (some j) => [true,true]++codeNat j
def probeView {n} (N : Net n) (id : Fin n → Nat) (color : Fin n → Bool) (i : Fin n) :=
  codeNat (id i) ++ codeNat (N.ports i).length ++ [color i]
inductive ProbeRun {n} (N : Net n) (id : Fin n → Nat) (color : Fin n → Bool) (alg : Bits → Bits) :
    Bits → Finset (Fin n) → Option Nat → Finset (Fin n) → Prop where
  | halt {h S p} : alg h=(Probe.answer p).code → ProbeRun N id color alg h S p S
  | step {h S u j v p U} : u ∈ S → alg h=(Probe.ask (id u) j).code → (N.ports u)[j]?=some v →
    ProbeRun N id color alg (pair h (probeView N id color v ++ codeNat ((N.ports v).idxOf u))) (insert v S) p U →
    ProbeRun N id color alg h S p U
def TCS0519 := ∃ (alg : Bits → Bits) (C k : Nat), Computed alg ∧ ∀ (n Δ : Nat) (N : Net n) (id : Fin n → Nat) (col : Fin n → Bool),
  0<n → 0<Δ → maxDeg N≤Δ → idOK id → simple N.g → (∀ i j, N.g i j=true → col i≠col j) →
  ∃ mate : Fin n → Option (Fin n), (∀ i, ∃ U port, ProbeRun N id col alg
    (natListCode [n,Δ] ++ probeView N id col i) {i} port U ∧ U.card≤C*(Δ+1)^k ∧
    (match port with | none => mate i=none | some j => ∃ v, (N.ports i)[j]?=some v ∧ mate i=some v)) ∧
  (∀ i j, mate i=some j → mate j=some i) ∧ ∀ i j, N.g i j=true → mate i≠none ∨ mate j≠none
end AtlasA
end


/- Source: Atlas500/GroupA/Arithmetic.lean -/
section
namespace AtlasA.Arith
inductive Instr where
  | icon (dst : Nat) (z : Int) | rcon (dst : Nat) (z : ℚ)
  | ibin (op : RAM.Bin) (dst a b : Nat) | rbin (op : Fin 4) (dst a b : Nat)
  | sqrt (dst a : Nat) | cast (dst a : Nat) | inputReal (dst addr : Nat)
  | icopy (dst a : Nat) | rcopy (dst a : Nat)
  | iload (dst addr : Nat) | rload (dst addr : Nat)
  | istore (addr src : Nat) | rstore (addr src : Nat)
  | rlt (target a b : Nat) | ilt (target a b : Nat) | jump (target : Nat)
  | coin (dst : Nat) | oracle (dst i j : Nat) | emitI (src : Nat) | emitR (src : Nat) | halt
abbrev Prog := List Instr
abbrev Val := Int ⊕ ℝ
structure State where
  pc : Nat
  ir : Nat → Int
  rr : Nat → ℝ
  im : Int → Int
  rm : Int → ℝ
  out : List Val
  stopped : Bool
  queries : Nat
  readOnly : Int → ℝ := fun _ => 0
def init (ids : List Int) (is : List Int) (rs : List ℝ) : State :=
  ⟨0,fun i => ids.getD i 0,fun _ => 0,fun i => if i<0 then 0 else is.getD i.toNat 0,
   fun i => if i<0 then 0 else rs.getD i.toNat 0,[],false,0,fun _=>0⟩
def narrow (width : Option Nat) (v : Int) : Int := width.elim v (fun w => v%((2:Int)^w))
def ialu (width : Option Nat) (op : RAM.Bin) (a b : Int) : Int :=
  match width with
  | some w => (op.eval (BitVec.ofInt w a) (BitVec.ofInt w b)).toNat
  | none => match op with | .add => a+b | .sub => a-b | .mul => a*b | .quot => a/b | .rem => a%b | _ => 0
noncomputable def step (P : Prog) (width : Option Nat) (d : Int → Int → ℝ) (coin : Bool) (s : State) : State := Id.run do
  if s.stopped then return s
  let u := {s with pc := s.pc+1}
  let ri := fun dst v => {u with ir := Function.update u.ir dst (narrow width v)}
  let rr := fun dst (v : ℝ) => {u with rr := Function.update u.rr dst v}
  match P[s.pc]? with
  | none => return s
  | some op => match op with
    | .halt => return {s with stopped := true}
    | .icon k z => return ri k z | .rcon k z => return rr k z
    | .icopy k a => return ri k (s.ir a) | .rcopy k a => return rr k (s.rr a)
    | .cast k a => return rr k (s.ir a)
    | .ibin op k a b => match op with
      | .quot | .rem => if s.ir b=0 then return s else return ri k (ialu width op (s.ir a) (s.ir b))
      | _ => return ri k (ialu width op (s.ir a) (s.ir b))
    | .rbin o k a b =>
      if o=3 ∧ s.rr b=0 then return s
      return rr k (match o.val with | 0 => s.rr a+s.rr b | 1 => s.rr a-s.rr b | 2 => s.rr a*s.rr b | _ => s.rr a/s.rr b)
    | .sqrt k a => if 0≤s.rr a then return rr k (Real.sqrt (s.rr a)) else return s
    | .inputReal k a => return rr k (s.readOnly (s.ir a))
    | .iload k a => return ri k (s.im (s.ir a)) | .rload k a => return rr k (s.rm (s.ir a))
    | .istore a k => return {u with im := Function.update s.im (s.ir a) (s.ir k)}
    | .rstore a k => return {u with rm := Function.update s.rm (s.ir a) (s.rr k)}
    | .ilt l a b => return {u with pc := if s.ir a<s.ir b then l else u.pc}
    | .rlt l a b => return {u with pc := if s.rr a<s.rr b then l else u.pc}
    | .jump l => return {u with pc := l}
    | .coin k => return ri k coin.toNat
    | .oracle k a b => return {(rr k (d (s.ir a) (s.ir b))) with queries := s.queries+1}
    | .emitI k => return {u with out := Sum.inl (s.ir k)::s.out}
    | .emitR k => return {u with out := Sum.inr (s.rr k)::s.out}
noncomputable def run (p : Prog) (w : Option Nat) (s : State) (d : Int → Int → ℝ) (coin : Nat → Bool) : Nat → State
  | 0 => s | t+1 => step p w d (coin t) (run p w s d coin t)
def allowed (realMul zeroOne cast root random query limitedIndex : Bool) (p : Prog) (readOnly := false) : Prop :=
  ∀ op ∈ p, match op with
  | .rbin b .. => b.val<2 ∨ realMul=true | .rcon _ z => zeroOne=false ∨ z=0 ∨ z=1
  | .inputReal .. => readOnly=true
  | .cast .. => cast=true | .sqrt .. => root=true | .coin .. => random=true | .oracle .. => query=true
  | .ibin op .. => limitedIndex=false ∨ (match op with | .add | .sub => True | _ => False)
  | _ => True
noncomputable def deterministic (p : Prog) (w : Option Nat) (s : State) (T : Nat) := run p w s (fun _ _ => 0) (fun _ => false) T
def TCS0388 := ∃ (p : Prog) (d C : Nat), 3≤d ∧ allowed true false true false false false false p ∧
  ∀ n ≥ 2, ∀ X Y : Fin n → ℝ, let s:=init [n] [] (List.ofFn X++List.ofFn Y)
    let r:=deterministic p (some (d*RAM.clog (n+2))) s (C*n^2)
    r.stopped=true ∧ ∃ pairs : List (Fin n × Fin n),
      pairs.Perm ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)) ∧
      r.out.reverse=pairs.flatMap (fun (i,j) => [Sum.inl ((i.val : Int)+1),Sum.inl ((j.val : Int)+1)]) ∧
      (pairs.map fun (i,j) => X i+Y j).Pairwise (·≤·)
def realWeight {n} (d : Fin n → Fin n → ℝ) (i : Fin n) (vs : List (Fin n)) := ((i::vs).zip vs).map (fun (u,v) => d u v) |>.sum
def TCS6510 := ∃ (p : Prog) (a C : Nat) (e : ℚ), 4≤a ∧ 0<e ∧ e≤1 ∧ allowed false true false false true false false p ∧
  ∀ n ≥ 2, ∀ (g : Graph n) (d : Fin n → Fin n → ℝ), (∀ i vs, walk g i i vs → 0≤realWeight d i vs) →
    let s:=init [n] ((matrix g).map fun b => (b.toNat:Int)) (List.ofFn fun i => List.ofFn fun j => if g i j then d i j else 0).flatten
    let w:=some (RAM.clog ((n+1)^a)); let budget:=⌈C*(n:ℝ)^(3-(e:ℝ))⌉₊
    let endState:=fun ω => run p w s (fun _ _ => 0) ω budget
    let good:=fun cs : Bits => let t:=endState (fun i => cs.getD i false)
      ∃ ans : Fin n → Fin n → Val, t.out.reverse=(List.ofFn fun i => List.ofFn (ans i)).flatten ∧
        ∀ i j, (ans i j=Sum.inl 0 ∧ ¬reachable g i j) ∨ ∃ vs, walk g i j vs ∧ ans i j=Sum.inr (realWeight d i vs) ∧
          ∀ us, walk g i j us → realWeight d i vs≤realWeight d i us
    (∀ ω, (endState ω).stopped=true) ∧ 3*Nat.card {v : Fin budget → Bool // good (List.ofFn v)} ≥ 2*2^budget

def numerical {n} (A : Fin n → ℝ) : List Val := (List.ofFn A).map Sum.inr
def TCS0984 := ∃ (p : Prog) (C B a k₀ : Nat), C≥1 ∧ B≥1 ∧ allowed true false false true false false false p true ∧
  (∀ op ∈ p, match op with
    | .ibin op .. => match op with | .add | .sub | .mul | .quot | .rem => True | _ => False
    | _ => True) ∧
  ∀ (n k : Nat), 1≤k → k≤n → ∃ (m : Nat) (A : Fin m → Fin n → ℝ) (advice : List ℝ),
    (m:ℝ)≤B*k*Real.logb 2 (Real.exp 1*n/k) ∧ m*n+advice.length≤(n+1)^k₀ ∧
    ∀ x : Fin n → ℝ, let y:=List.ofFn fun i => ∑ j, A i j*x j
      let data:=y++(List.ofFn fun i => List.ofFn (A i)).flatten++advice
      let s:={init [n,k,m] [] [] with readOnly:=fun i => if i<0 then 0 else data.getD i.toNat 0}
      let r:=deterministic p none s (B*n*logSize n^a)
      r.stopped=true ∧ ∃ z : Fin n → ℝ, r.out.reverse=numerical z ∧ ∀ v : Fin n → ℝ,
        (Finset.univ.filter (fun i => v i≠0)).card≤k →
        Real.sqrt (∑ i, (x i-z i)^2) ≤ (C:ℝ)/Real.sqrt k * ∑ i, |x i-v i|

def sizeQ (q : ℚ) := q.num.natAbs.log2 + q.den.log2 + 3
def smallState (s : State) (B : Nat) := (∀ i, (s.ir i).natAbs.log2+1≤B ∧ ∃ z : ℚ, z=s.rr i ∧ sizeQ z≤B) ∧
  (∀ i, (s.im i).natAbs.log2+1≤B ∧ ∃ z : ℚ, z=s.rm i ∧ sizeQ z≤B) ∧
  ∀ v ∈ s.out, match v with | .inl i => i.natAbs.log2+1≤B | .inr x => ∃ z : ℚ, z=x ∧ sizeQ z≤B
def TCS0008 := ∃ (p : Prog) (C d D e : Nat), allowed true false false false false false true p ∧
  ∀ (m n : Nat) (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ), 1≤m → 1≤n →
    let vals:=(List.ofFn fun i => List.ofFn (A i)).flatten++List.ofFn b++List.ofFn c
    let N:= (bin m).length+(bin n).length+(vals.map sizeQ).sum
    let s:=init [m,n] [] (vals.map fun z => (z : ℝ)); let T:=C*(m+n+1)^d
    let r:=deterministic p none s T
    let feasible:= fun x : Fin n → ℝ => (∀ j, 0≤x j) ∧ ∀ i, ∑ j, (A i j:ℝ)*x j=b i
    let cost:= fun x : Fin n → ℝ => ∑ j, (c j:ℝ)*x j
    r.stopped=true ∧ (∀ j≤T, smallState (deterministic p none s j) (D*(N+1)^e)) ∧
      ((r.out.reverse=[.inl 0] ∧ ¬∃ x, feasible x) ∨
       (r.out.reverse=[.inl 1] ∧ (∃ x, feasible x) ∧ ∀ M : ℝ, ∃ x, feasible x ∧ cost x<M) ∨
       ∃ x : Fin n → ℚ, r.out.reverse=Sum.inl 2 :: numerical (fun i => (x i:ℝ)) ∧
         feasible (fun i => x i) ∧ ∀ z, feasible z → cost (fun i => x i)≤cost z)
def metric {n} (d : Fin n → Fin n → ℝ) := (∀ i j, 0≤d i j ∧ (d i j=0 ↔ i=j) ∧ d i j=d j i) ∧
  ∀ i j k, d i k≤d i j+d j k
noncomputable def optTour {n} (hn : 0<n) (d : Fin n → Fin n → ℝ) := sInf {cost : ℝ | ∃ π : Equiv.Perm (Fin n),
  cost=∑ i, d (π i) (π ⟨(i.val+1)%n,Nat.mod_lt _ hn⟩)}
noncomputable def haltProb (p : Prog) (s : State) (oracle : Int → Int → ℝ) (ok : State → Prop) : ℝ :=
  sSup (Set.range fun t : Nat => (Nat.card {v : Fin t → Bool //
    let endState:=run p none s oracle (fun i => if h:i<t then v ⟨_,h⟩ else false) t
    endState.stopped=true ∧ ok endState} : ℝ)/2^t)
def TCS0954 := ∃ (p : Prog) (q : Nat → Nat) (e : ℝ), 0<e ∧ e<1 ∧ allowed true false false false true true true p ∧
  (∀ δ : ℝ, 0<δ → ∃ N : Nat, ∀ n ≥ N, (q n:ℝ)≤δ*n^2) ∧
  ∀ (n : Nat) (hn : 0<n) (d : Fin n → Fin n → ℝ), 3≤n → metric d →
    let oracle:=fun i j : Int => if h : 0 ≤ i ∧ i.toNat<n ∧ 0≤j ∧ j.toNat<n then d ⟨_,h.2.1⟩ ⟨_,h.2.2.2⟩ else 0
    let s:=init [n] [] []
    haltProb p s oracle (fun r => r.queries≤q n)=1 ∧
    haltProb p s oracle (fun r => ∃ z : ℝ, r.out.reverse=[.inr z] ∧ optTour hn d≤z ∧ z≤(2-e)*optTour hn d)≥2/3
def undirected {n} (g : Graph n) := fun i j => g i j || g j i
def rotationOK {n} (g : Graph n) (ports : Fin n → List (Fin n)) := ∀ i,
  (ports i).Nodup ∧ ∀ j, j ∈ ports i ↔ undirected g i j=true
def faceNext {n} (ports : Fin n → List (Fin n)) (d : Fin n × Fin n) :=
  let order := ports d.2
  (d.2,order.getD ((order.idxOf d.1+1)%order.length) d.1)
noncomputable def spherical {n} (g : Graph n) (ports : Fin n → List (Fin n)) : Prop := by
  classical
  let h := undirected g
  let darts := arcList h
  let faces := darts.countP fun d => decide (∀ e ∈ darts, (e.1.val*n+e.2.val)<(d.1.val*n+d.2.val) →
    ¬∃ k : Nat, (faceNext ports)^[k] d=e)
  let components := (List.finRange n).countP fun v => decide (∀ u, u<v → ¬reachable h u v)
  let isolated := (List.finRange n).countP fun i => (ports i).isEmpty
  exact rotationOK g ports ∧ n+faces+isolated=edges h+2*components
def TCS0809 := ∃ (p : Prog) (T : Nat → Nat) (B e : Nat), allowed true false false false false false true p ∧
  (∀ δ : ℝ, 0<δ → ∃ N : Nat, ∀ n ≥ N, (T n:ℝ)≤δ*n^2*Real.log (n+2)) ∧
  ∀ (n : Nat) (g : Graph n) (es : List (Fin n × Fin n)) (ports : Fin n → List (Fin n))
    (cap cost : Fin n → Fin n → ℚ) (b : Fin n → ℚ), (∀ i, g i i=false) → es.Perm (arcList g) → spherical g ports →
    (∀ e ∈ es, 0≤cap e.1 e.2) → (∑ i,b i)=0 →
    let ints := [n,es.length] ++ es.flatMap (fun (i,j) => [i.val+1,j.val+1]) ++
      (List.ofFn fun i => (ports i).length::(ports i).map fun j => j.val+1).flatten
    let vals := es.flatMap (fun (i,j) => [cap i j,cost i j]) ++ List.ofFn b
    let N := (ints.map (fun x => (bin x).length+1)).sum + (vals.map sizeQ).sum
    let s := init [] (ints.map Int.ofNat) (vals.map Rat.cast)
    let r := deterministic p none s (T n)
    let feasible := fun (f : Fin n → Fin n → ℚ) =>
      (∀ i j, (g i j=false → f i j=0) ∧ (g i j=true → 0≤f i j ∧ f i j≤cap i j)) ∧
        ∀ i, (∑ j, f i j) - (∑ j, f j i)=b i
    let obj := fun (f : Fin n → Fin n → ℚ) => (es.map fun (i,j) => cost i j*f i j).sum
    r.stopped=true ∧ (∀ t≤T n, smallState (deterministic p none s t) (B*(N+1)^e)) ∧
    ((r.out.reverse=[.inl 0] ∧ ¬ ∃ f, feasible f) ∨ ∃ f, feasible f ∧
      (∀ h, feasible h → obj f≤obj h) ∧ r.out.reverse=Sum.inl 1 :: es.map (fun (i,j) => Sum.inr ((f i j):ℝ)))
end AtlasA.Arith
end


/-- The TCS-0002 predicate from this collection of definitions. -/
noncomputable def TCS500_A_Streams := @AtlasA.TCS0002


