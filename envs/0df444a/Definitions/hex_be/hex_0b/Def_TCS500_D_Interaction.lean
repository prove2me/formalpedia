-- Prove2me | Definitions.hex_be.hex_0b.Def_TCS500_D_Interaction
-- name    : TCS500_D_Interaction
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:51.95885+00:00
-- url     : https://prove2.me/theorems/be0bd505-911e-5ea8-b39f-2832d6220de6
-- title:
--   TCS500 · Interactive games, auctions and information
-- statement:
--   Defines interactive computation, games and auction rules, dynamic logic, and information-theoretic quantities.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0056, TCS-0488, TCS-0494, TCS-0571, TCS-0672, TCS-1033, TCS-6608, TCS-6632, TCS-6634, TCS-6665, TCS-6672, TCS-6674, TCS-7116, TCS-7210, TCS-7437, TCS-7507, TCS-7508, TCS-7510.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Games.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Information.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/EntropyLogic.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Interactive.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/AuctionsExtra.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/DynLogic.lean

import Definitions.hex_56.hex_7b.Def_TCS500_D_Graphs
import Definitions.hex_37.hex_3c.Def_TCS500_D_Logic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupD/Games.lean -/
section
namespace TCS500.Full.D
noncomputable section
open scoped BigOperators Classical

abbrev Alloc (n m : Nat) := Fin m → Fin n

def bundleSum {n m} (v : Fin m → ℝ) (a : Alloc n m) (i : Fin n) := ∑ j, if a j=i then v j else 0

def maximin (q : ℝ) : Prop :=
  let works := fun r : ℝ => ∀ n m : Nat, 0 < n → ∀ v : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ v i j) →
    ∃ a : Alloc n m, ∀ i, r * sSup {val | ∃ b : Alloc n m, val = sInf (Set.range (bundleSum (v i) b))} ≤ bundleSum (v i) a i
  |q - sSup {r | 0 ≤ r ∧ r ≤ 1 ∧ works r}| ≤ 1/100

def scheduleTruth : Prop := ∃ K : ℝ, 1 ≤ K ∧ ∀ m n : Nat, 2 ≤ m → 0 < n →
  let ty := Fin m → Fin n → NNReal
  ∃ (p : ty → Alloc m n → ℝ) (pay : ty → Fin m → ℝ), (∀ t, law (p t)) ∧
  let load := fun (t : ty) (a : Alloc m n) i => bundleSum (fun j => ((t i j):ℝ)) a i
  let span := fun (t : ty) a => sSup (Set.range (load t a))
  (∀ t i alt, let changed := Function.update t i alt
              pay changed i - (∑ a, p changed a * load t a i) ≤ pay t i - (∑ a, p t a * load t a i)) ∧
  ∀ t a', ∑ a, p t a * span t a ≤ K * span t a'

def positional : Prop := ∀ n k : Nat, 0 < n → 0 < k → ∀ (E : Fin n → Fin n → Prop)
  (owner : Fin n → Fin k) (start : Fin n) (target : Fin k → Fin n → Prop), (∀ v, ∃ u, E v u) →
  ∃ s : Fin n → Fin n, (∀ v, E v (s v)) ∧ ∀ i (play : Nat → Fin n), play 0=start →
    (∀ t, E (play t) (play (t+1))) → (∀ t, owner (play t) ≠ i → play (t+1)=s (play t)) →
    (∃ t, target i (play t)) → ∃ t, target i (s^[t] start)

abbrev Ranking (n k : Nat) := Fin n → Equiv.Perm (Fin k)

def distortion (q : ℝ) : Prop :=
  let achievable := {D : ℝ | 1 ≤ D ∧ ∃ f : (n k : Nat) → Ranking n k → Fin k → ℝ,
    ∀ n k : Nat, 0<n → 0<k → ∀ rank, law (f n k rank) ∧ ∀ d : (Fin n ⊕ Fin k) → (Fin n ⊕ Fin k) → ℝ,
    (∀ x y, 0 ≤ d x y ∧ d x y=d y x) → (∀ x, d x x=0) → (∀ x y z, d x z ≤ d x y+d y z) →
    (∀ i a b, rank i a < rank i b → d (.inl i) (.inr a) ≤ d (.inl i) (.inr b)) →
    ∀ b, ∑ a, f n k rank a * (∑ i, d (.inl i) (.inr a)) ≤ D * ∑ i, d (.inl i) (.inr b)}
  |q - sInf achievable| ≤ 1/100


/-- Edge identifiers distinguish parallel roads with the same endpoints. -/
structure Road (n e : Nat) where
  endpoints : Fin e → Fin n × Fin n
  cost : Fin e → NNReal

structure RoadPath (n e : Nat) where
  start : Fin n
  steps : List (Fin e × Fin n)

def Road.legal {n e} (G : Road n e) (s t : Fin n) (p : RoadPath n e) :=
  let vertices := p.start :: p.steps.map Prod.snd
  p.start = s ∧ vertices.getLast? = some t ∧ vertices.Nodup ∧
    ∀ i : Fin p.steps.length,
      let step := p.steps[i.val]
      let u := vertices[i.val]?.getD p.start
      G.endpoints step.1 = (u,step.2) ∨ G.endpoints step.1 = (step.2,u)

def priceStability : Prop := ∃ K : ℝ, 1 ≤ K ∧ ∀ n e k : Nat, 0<k →
  ∀ (G : Road n e) (s t : Fin k → Fin n),
  (∀ i, ∃ p, G.legal (s i) (t i) p) →
  let valid := fun (P : Fin k → RoadPath n e) => ∀ i, G.legal (s i) (t i) (P i)
  let uses := fun (p : RoadPath n e) (j : Fin e) => j ∈ p.steps.map Prod.fst
  let bill := fun P i => ∑ j : Fin e, if uses (P i) j then
    (G.cost j:ℝ) / (countTrue (fun h => uses (P h) j)) else 0
  let total := fun (P : Fin k → RoadPath n e) => ∑ j : Fin e,
    if ∃ i, uses (P i) j then (G.cost j:ℝ) else 0
  ∃ P, valid P ∧ (∀ i p, G.legal (s i) (t i) p → bill P i ≤ bill (Function.update P i p) i) ∧
    ∀ Q, valid Q → total P ≤ K * total Q


end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/Information.lean -/
section
namespace TCS500.Full.D
noncomputable section
open scoped BigOperators

/-- The encoder below is constrained separately for an interference channel. -/
def ratePair {a b c : Nat} (W : Fin a → Fin b → Fin c → ℝ)
    (permitted : (n k l : Nat) → (Fin k → Fin l → Fin n → Fin a) → Prop) (r s : ℝ) :=
  0 ≤ r ∧ 0 ≤ s ∧ ∀ ε : ℝ, 0 < ε → ∀ N : Nat, ∃ (n k l : Nat),
  0 < n ∧ N ≤ n ∧ 0 < k ∧ 0 < l ∧ r-ε ≤ lg k / n ∧ s-ε ≤ lg l / n ∧
  ∃ (enc : Fin k → Fin l → Fin n → Fin a) (dec₁ : (Fin n → Fin b) → Fin k) (dec₂ : (Fin n → Fin c) → Fin l),
  permitted n k l enc ∧ (1-ε)*k*l ≤ ∑ i, ∑ j, ∑ y : Fin n → Fin b, ∑ z : Fin n → Fin c,
    if dec₁ y=i ∧ dec₂ z=j then ∏ t, W (enc i j t) (y t) (z t) else 0

def supportValue (S : ℝ → ℝ → Prop) (w : ℝ) := sSup {v | ∃ r s, S r s ∧ v=w*r+(1-w)*s}

abbrev Broadcast := (a b c : Nat) → (Fin a → Fin b → Fin c → ℚ) → ℚ → ℝ
def broadcastCapacity (g : Broadcast) : Prop := ∀ a b c, 0<a → 0<b → 0<c →
  ∀ (W : Fin a → Fin b → Fin c → ℚ) (w : ℚ), 0 ≤ w → w ≤ 1 →
    (∀ i j k, 0 ≤ W i j k) → (∀ i, ∑ j, ∑ k, W i j k=1) →
    |g a b c W w - supportValue (ratePair (fun i j k => (W i j k:ℝ)) (fun _ _ _ _ => True)) w| ≤ 1/100

abbrev Interference := (a d b c : Nat) → (Fin a → Fin d → Fin b → Fin c → ℝ) → ℝ → ℝ

def interferenceCapacity (g : Interference) : Prop := ∀ a d b c, 0<a → 0<d → 0<b → 0<c →
  ∀ (W : Fin a → Fin d → Fin b → Fin c → ℝ) (w : ℝ), 0 ≤ w → w ≤ 1 →
    (∀ i j k l, 0 ≤ W i j k l) → (∀ i j, ∑ k, ∑ l, W i j k l=1) →
  let pair := finProdFinEquiv (m := a) (n := d)
  let separate := fun n k l (e : Fin k → Fin l → Fin n → Fin (a*d)) =>
    ∃ (p : Fin k → Fin n → Fin a) (q : Fin l → Fin n → Fin d), ∀ i j t, e i j t=pair (p i t,q j t)
  |g a d b c W w - supportValue (ratePair (fun ij => W (pair.symm ij).1 (pair.symm ij).2) separate) w| ≤ 1/100

def samplesNeeded {d : Nat} (q : Fin d → ℚ) (ε : ℚ) : Nat := sInf {t | ∃ test : (Fin t → Fin d) → ℝ,
  (∀ x, 0 ≤ test x ∧ test x ≤ 1) ∧ (∑ x, test x * ∏ i, (q (x i):ℝ)) ≤ 1/3 ∧
  ∀ p : Fin d → ℝ, law p → (ε:ℝ) < (∑ i, |p i - q i|)/2 → 2/3 ≤ ∑ x, test x * ∏ i, p (x i)}

def identitySampling : Prop := ∃ C : Nat, 1≤C ∧
  let input := fun x (d : Nat) (q : Fin d → ℚ) (ε : ℚ) => 0<d ∧ 0<ε ∧ ε≤1 ∧ law (fun i => (q i:ℝ)) ∧
    x=seqCode ratCode (allFin q) ++ ratCode ε
  polySearch (fun x => ∃ d q ε, input x d q ε) (fun x y => ∀ d q ε, input x d q ε →
    ∃ z : Nat, y=bin z ∧ samplesNeeded q ε ≤ C*z ∧ z ≤ C*samplesNeeded q ε)

/-- Enumerating all finite joint alphabets by one common upper bound admits zero-probability symbols. -/
def entropyDecision : Prop := decidableTM fun x => ∃ (n : Nat) (rows : List (List (Fin n) × ℚ)),
  0<n ∧ (rows.map Prod.fst).Nodup ∧ (∀ a ∈ rows, a.1≠[] ∧ a.1.Pairwise (· < ·)) ∧
  x = code n ++ seqCode (fun a => seqCode (fun i => code (i.val+1)) a.1 ++ ratCode a.2) rows ∧
  ∀ d : Nat, 0<d → ∀ p : (Fin n → Fin d) → ℝ, law p →
  0 ≤ (rows.map (fun a => (a.2:ℝ) *
    ∑ z : Fin a.1.length → Fin d,
      let m := ∑ v : Fin n → Fin d, if (fun j => v (a.1.get j)) = z then p v else 0; -(m * lg m))).sum

end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/EntropyLogic.lean -/
section
namespace TCS500.Full.D
open scoped BigOperators Classical
noncomputable section
def jointEntropy {n d} (p : (Fin n → Fin d) → ℝ) (S : Finset (Fin n)) :=
  ∑ z : (S → Fin d),
    let mass := ∑ x, if (fun i : S => x i.val) = z then p x else 0;
    -(mass * lg mass)
def almostEntropic {n} (h : Finset (Fin n) → ℝ) := ∀ ε : ℝ, 0<ε → ∃ (d : Nat) (p : (Fin n → Fin d) → ℝ),
  0<d ∧ law p ∧ ∀ S, |h S-jointEntropy p S|<ε
abbrev DegreeConstraint (n : Nat) := Finset (Fin n) × Finset (Fin n) × ℚ
def entropicBound := ∃ M : Machine, ∀ n : Nat, 1≤n → ∀ cs : List (DegreeConstraint n),
  (∀ a ∈ cs, a.1⊆a.2.1 ∧ 0≤a.2.2) → ∀ m : Nat,
  let mask := fun (S : Finset (Fin n)) => List.ofFn (fun i => decide (i ∈ S))
  let x := unary n ++ unary cs.length ++ cs.flatMap (fun (a,b,q) => mask a ++ mask b ++ ratCode q) ++ unary m
  let values := {v : ℝ | ∃ h, almostEntropic h ∧ v=h Finset.univ ∧ ∀ a ∈ cs, h a.2.1-h a.1≤(a.2.2:ℝ)}
  ∃ t out, detRun M x t=some (true,out) ∧
    (if BddAbove values then ∃ q : ℚ, out=true::ratCode q ∧ |(q:ℝ)-sSup values|≤(1/2:ℝ)^m else out=[false])

structure TGD (σ : Sig) where
  u : Nat
  e : Nat
  premise : List (Atom σ (Fin u))
  conclusion : List (Atom σ (Fin u ⊕ Fin e))
  guardedVars : used premise
  nonempty : premise≠[] ∧ conclusion≠[]
def TGD.eval {σ U} (r : TGD σ) (db : Rel σ U) := ∀ a : Fin r.u → U, (∀ z ∈ r.premise, holds db a z) →
  ∃ b : Fin r.e → U, ∀ z ∈ r.conclusion, holds db (Sum.elim a b) z
structure OpenQuery (σ : Sig) (u : Nat) where
  e : Nat
  body : List (Atom σ (Fin u ⊕ Fin e))
  ne : body≠[]
  safe : ∀ i : Fin u, ∃ a ∈ body, ∃ j, a.arguments j=Sum.inl i
def OpenQuery.eval {σ u U} (q : OpenQuery σ u) (db : Rel σ U) (a : Fin u → U) :=
  ∃ b : Fin q.e → U, ∀ z ∈ q.body, holds db (Sum.elim a b) z
def active {σ} (I : Instance σ) := ∀ v : Fin I.n, ∃ i t, I.interp i t ∧ ∃ j, t j=v
def entailsQ {σ u} (rs : List (TGD σ)) (I : Instance σ) (q : OpenQuery σ u) (a : Fin u → Fin I.n) (finiteOnly : Bool) :=
  ∀ (U : Type) (db : Rel σ U) (embed : Fin I.n → U), Nonempty U → (finiteOnly=true → Finite U) →
  Function.Injective embed → preserves I.interp db embed → (∀ r ∈ rs, r.eval db) → q.eval db (embed ∘ a)
def bddFC := ∀ σ : Sig, ∀ rs : List (TGD σ),
  (∀ u (q : OpenQuery σ u), ∃ qs : List (OpenQuery σ u), ∀ I : Instance σ, active I → ∀ a,
    entailsQ rs I q a false ↔ ∃ p ∈ qs, p.eval I.interp a) →
  ∀ I : Instance σ, active I → ∀ q : OpenQuery σ 0, ∀ a, entailsQ rs I q a false ↔ entailsQ rs I q a true
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/Interactive.lean -/
section
namespace TCS500.Full.D
open scoped BigOperators Classical
noncomputable section
/-- Each stage receives the original input and its transcript. With polynomial total
time this replay convention adds at most polynomial overhead; for query counts local work is free. -/
def dialogue (m : Machine) (x : Bits) (oracle : Bits → Option Bits) (localTime : Nat) :
    (fuel : Nat) → (Nat → Bool) → (Nat → Nat) → List Bits → Nat → Option (Bits × Nat)
  | 0,_,_,_,_ => none
  | i+1,r,u,h,c => do
    let (_,msg) ← detRun m (seqCode (fun b => [b]) x ++ seqCode (seqCode (fun b => [b])) h) localTime
    match msg with
    | false::out => return (out,c)
    | [true,false] => dialogue m x oracle localTime i r u (h++[[r i]]) c
    | [true,true,false] => dialogue m x oracle localTime i r u (h++[code (u i)]) (c+1)
    | true::true::true::query => do
        let a ← oracle query
        dialogue m x oracle localTime i r u (h++[a]) (c+1)
    | _ => none
def bitAnswer (out : Bits) : Prop := ∃ b : Bool, out = [b]
def queryRun (m : Machine) (x : Bits) (ref : Bits → Option Bits) (vertexCount budget : Nat)
    (wellFormed spec : Bits → Prop) : Prop :=
  ∃ t : Nat, let U := Fin (max 1 vertexCount)
  let runIt := fun (s : (Fin t → Bool) × (Fin t → U)) => dialogue m x ref t t
    (fun j => if h : j<t then s.1 ⟨j,h⟩ else false)
    (fun j => if h : j<t then (s.2 ⟨j,h⟩).val else 0) [] 0
  (∀ s, ∃ o c, runIt s=some (o,c) ∧ c≤budget ∧ wellFormed o) ∧
  2*Fintype.card ((Fin t → Bool) × (Fin t → U)) ≤ 3*countTrue (fun s => ∃ o c, runIt s=some (o,c) ∧ spec o)

def distProp {n} (P : UG n → Prop) (G : UG n) : ℚ := if n≤1 then 0 else
  ((sInf {k : Nat | ∃ H : UG n, AtlasA.simple H ∧ P H ∧ k=differentEdges G H}:Nat):ℚ)/(n.choose 2)
def adjOracle {n} (G : UG n) (q : Bits) : Option Bits :=
  let pairs := (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i,j)))
  (pairs.find? (fun (i,j) => i≠j ∧ q=code i.val++code j.val)).map (fun (i,j) => [G i j])
def denseTest (P : (n : Nat) → UG n → Prop) (estimate : Bool) := ∃ (m : Machine) (C a : Nat),
  1 ≤ C ∧ 1 ≤ a ∧ ∀ n ≥ 1, ∀ t ≥ 2, ∀ G : UG n, AtlasA.simple G →
  queryRun m (code n++code t) (adjOracle G) 1 (C*t^a)
    (fun o => if estimate then ∃ q : ℚ, o=ratCode q else bitAnswer o) (fun o =>
    if estimate then ∃ q : ℚ, o=ratCode q ∧ |q-distProp (P n) G|≤1/(t:ℚ) else
    (P n G → o=[true]) ∧ (1/(t:ℚ)≤distProp (P n) G → o=[false]))
def testEstimation := ∀ P : (n : Nat) → UG n → Prop,
  (∀ n ≥ 1, ∃ G : UG n, AtlasA.simple G ∧ P n G) →
  (∀ n (G : UG n), AtlasA.simple G → ∀ e : Equiv.Perm (Fin n), P n G ↔ P n (fun i j => G (e i) (e j))) →
  denseTest P false → denseTest P true

abbrev Neighbors (n d : Nat) := Fin n → Fin d → Option (Fin n)
def listsGraph {n d} (R : Neighbors n d) (G : UG n) := ∀ i,
   ((List.ofFn (R i)).filterMap id).Nodup ∧ (∀ a b, a<b → R i a=none → R i b=none) ∧ ∀ j, G i j=true ↔ ∃ k, R i k=some j
def incidence {n d} (R S : Neighbors n d) (bits : Bits) : Option Bits := do
  let flag ← bits.head?
  let entries := (List.finRange n).flatMap (fun i => (List.finRange d).map (fun j => (i,j)))
  let (i,j) ← entries.find? (fun (a,b) => bits=flag::(code a.val++code b.val))
  return match (if flag then S else R) i j with | none => [false] | some v => true::code v.val
def isoTesting := ∃ (m : Machine) (Q : Nat → Nat → Nat → Nat),
  (∀ d ≥ 1, ∀ q ≥ 2, ∀ ε : ℝ, 0<ε → ∃ N : Nat, ∀ n ≥ max 1 N, (Q n d q:ℝ) ≤ ε*n) ∧
  ∀ n ≥ 1, ∀ d ≥ 1, ∀ q ≥ 2, ∀ (G H : UG n) (R S : Neighbors n d),
  AtlasA.simple G → AtlasA.simple H → listsGraph R G → listsGraph S H →
  let diff := fun (e : Equiv.Perm (Fin n)) => differentEdges G (fun i j => H (e i) (e j))
  queryRun m (code n++code d++code q) (incidence R S) n (Q n d q) bitAnswer (fun out =>
    ((∃ e, diff e=0) → out=[true]) ∧ ((∀ e, d*n≤q*diff e) → out=[false]))
/-- Deterministic Turing reduction to a string-valued oracle. No random or sample
instruction is needed: their fixed zero answers can be generated locally. -/
def cook (f g : Bits → Bits) := ∃ (m : Machine) (C k : Nat), ∀ x, let t := C*(x.length+1)^k
  ∃ c, dialogue m x (fun q => some (g q)) t t (fun _ => false) (fun _ => 0) [] 0=some (f x,c)
def bitOf (L : Lang) (x : Bits) := [decide (L x)]
def oligomorphic {σ U} (db : Rel σ U) := ∀ k : Nat, ∃ reps : List (Fin k → U), ∀ t : Fin k → U,
  ∃ s ∈ reps, ∃ e : U ≃ U, (∀ i u, db i u ↔ db i (e ∘ u)) ∧ t=e ∘ s
def omegaCSP := ∀ L : Lang, isNP L → ∃ (σ : Sig) (U : Type) (db : Rel σ U), Nonempty U ∧
  (∃ f : U → Nat, Function.Injective f) ∧ oligomorphic db ∧ cook (bitOf L) (bitOf (csp db)) ∧ cook (bitOf (csp db)) (bitOf L)
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/AuctionsExtra.lean -/
section
namespace TCS500.Full.D
namespace Auction
noncomputable section
open scoped BigOperators Classical
abbrev Bundle (m : Nat) := Finset (Fin m)
abbrev Value (m : Nat) := Bundle m → ℚ
abbrev Profile (n m : Nat) := Fin n → Value m
abbrev Allocation (n m : Nat) := Fin m → Option (Fin n)
abbrev Outcome (n m : Nat) := Allocation n m × (Fin n → ℚ)
def listOfSets (m : Nat) : List (Bundle m) := (List.finRange m).foldr
  (fun i xs => xs ++ xs.map (insert i)) [∅]
def vec {α : Type} {n : Nat} (enc : α → Bits) (xs : Fin n → α) := (List.ofFn (fun i => enc (xs i))).flatten
def mask {m} (S : Bundle m) := List.ofFn (fun j : Fin m => decide (j ∈ S))
def values {m} (v : Value m) := (listOfSets m).flatMap (fun s => ratCode (v s))
def shares {n m} (a : Allocation n m) (i : Fin n) : Bundle m := Finset.univ.filter (fun j => a j=some i)
def welfare {n m} (v : Profile n m) (a : Allocation n m) := ∑ i, v i (shares a i)
def utility {n m} (v : Value m) (i : Fin n) (z : Outcome n m) := v (shares z.1 i)-z.2 i
def outCode {n m} (z : Outcome n m) : Bits :=
  vec (fun o : Option (Fin n) => code (o.elim 0 (fun i => i.val+1))) z.1 ++ vec ratCode z.2
def adm {m} (B : Nat) (submod : Bool) (v : Value m) := v ∅=0 ∧
  (∀ S, 0 ≤ v S ∧ (v S).num.natAbs < 2^B ∧ (v S).den < 2^B) ∧ Monotone v ∧
  ∀ S T, if submod then v (S ∪ T)+v (S ∩ T) ≤ v S+v T else v (S ∪ T) ≤ v S+v T
def mean {t} (f : (Fin t → Bool) → ℝ) := (∑ r, f r)/(2^t:Nat)
def pub (n m B : Nat) := code n++code m++code B
/-- The scheduler can post its final output, or select the next single-bit sender.
The public random tape is replayed from its start on each call. The fixed fuel is
invisible to both programs. Arbitrary local states can be recomputed from the tape,
public transcript and private table; there is no bound on that computation. -/
def board {n m t} (sched sender : Machine) (B : Nat) (v : Profile n m) (r : Fin t → Bool) :
    Nat → Bits → Option (Bits × Nat)
  | 0,_ => none
  | fuel+1,h => do
    let x := pub n m B ++ seqCode (fun b => [b]) h
    let (_,s) ← run sched t r (initial sched x)
    match s with
    | false::out => return (out,h.length+out.length)
    | true::who =>
      let j ← (List.range (n+1)).find? (fun k => code k=who)
      let privateTable := if hj : j<n then values (v ⟨j,hj⟩) else []
      let (_,ans) ← run sender t r (initial sender (x++code j++privateTable))
      match ans with | [b] => board sched sender B v r fuel (h++[b]) | _ => none
    | [] => none

def universallyTruthful : Prop := ∃ (sched sender : Machine) (C : ℝ) (K d : Nat), 1 ≤ C ∧
  ∀ n m B : Nat, 1 ≤ n → 1 ≤ m → 1 ≤ B →
  ∃ (t : Nat) (out : Profile n m → (Fin t → Bool) → Outcome n m),
  ∀ v, (∀ i, adm B true (v i)) →
    (∀ r, ∃ cost, board sched sender B v r (K*(n+m+B+1)^d+1) []=some (outCode (out v r),cost) ∧
      cost ≤ K*(n+m+B+1)^d) ∧
    (∀ i w, adm B true w → ∀ r, utility (v i) i (out (Function.update v i w) r) ≤ utility (v i) i (out v r)) ∧
    ∀ a, (welfare v a:ℝ) ≤ C*mean (fun r => (welfare v (out v r).1 : ℝ))

/-- The order of listOfSets is lexicographic on characteristic vectors, with false
preceding true. The demand answer encodes the selected bundle followed by its value. -/
def demand {m} (v : Value m) (pr : Fin m → ℚ) : Bundle m :=
  let score (S : Bundle m) := v S-∑ j ∈ S, pr j
  ((listOfSets m).find? (fun S => ∀ T : Bundle m, score T ≤ score S)).getD ∅
def answers {n m} (v : Profile n m) (q ans : Bits) :=
  (∃ i S, q=false::(code i.val++mask S) ∧ ans=ratCode (v i S)) ∨
  (∃ (i : Fin n) (pr : Fin m → ℚ), (∀ j, 0 ≤ pr j) ∧ q=true::(code i.val++vec ratCode pr) ∧
    ans=mask (demand (v i) pr)++ratCode (v i (demand (v i) pr)))
def oracleOf (rel : Bits → Bits → Prop) (q : Bits) : Option Bits :=
  if h : ∃ ans, rel q ans then some h.choose else none

/-- A stateful bit machine with a query buffer and a stream of answer bits. A
successful query costs one instruction plus its entire reply length. Such a charge
also covers reading the reply when the machine skips part of it. Output and query
bits must be emitted one at a time. Each instruction consumes a fair bit. -/
inductive Port where | wait | queryBit (b : Bool) | send | read | emit (b : Bool)
structure OracleProgram where
  q : Nat
  g : Nat
  tapes : Nat
  step : Fin (q+1) → (Fin (tapes+1) → Fin (g+3)) → Option Bool → Bool →
    Option (Fin (q+1) × (Fin (tapes+1) → Fin (g+3)) × (Fin (tapes+1) → Fin 3) × Port)
structure State (M : OracleProgram) where
  st : Fin (M.q+1)
  head : Fin (M.tapes+1) → Int
  tape : Fin (M.tapes+1) → Int → Fin (M.g+3)
  pending : Bits
  reply : Bits
  out : Bits
  seen : List Bits
  readCost : Nat

def start (M : OracleProgram) (x : Bits) : State M :=
  ⟨0,fun _ => 0,fun i p => if i=0 ∧ 0≤p then match x[p.toNat]? with
    | some true => 2 | some false => 1 | none => 0 else 0,[],[],[],[],0⟩
abbrev TraceResult := Bits × List Bits × Nat
def runOracle (M : OracleProgram) (O : Bits → Option Bits) (exactStop : Bool) : Bits → State M → Option TraceResult
  | [],_ => none
  | b::bs,s => do
    match M.step s.st (fun i => s.tape i (s.head i)) s.reply.head? b with
    | none => if !exactStop || bs.isEmpty then return (s.out.reverse,s.seen,s.readCost) else none
    | some (q,w,dir,a) =>
      let z : State M := {s with
        st:=q
        head:=fun i => max 0 (s.head i+(dir i).val-1)
        tape:=fun i p => if i≠0 ∧ p=s.head i then w i else s.tape i p}
      match a with
      | .wait => runOracle M O exactStop bs z
      | .read => runOracle M O exactStop bs {z with reply:=z.reply.tail}
      | .emit bit => runOracle M O exactStop bs {z with out:=bit::z.out}
      | .queryBit bit => runOracle M O exactStop bs {z with pending:=bit::z.pending}
      | .send =>
        let ans ← O z.pending.reverse
        runOracle M O exactStop bs {z with pending:=[],reply:=ans,seen:=ans::z.seen,readCost:=z.readCost+ans.length}

def exactRun (M : OracleProgram) (O : Bits → Option Bits) := runOracle M O true

def truthfulSubadditive : Prop := ∃ (M : OracleProgram) (α : ℝ) (K d : Nat), 0 < α ∧
  ∀ n m L : Nat, 1 ≤ n → 1 ≤ m → 1 ≤ L →
  let t := K*(n+m+L+1)^d
  ∃ out : Profile n m → (Fin t → Bool) → Outcome n m, ∀ v, (∀ i, adm L false (v i)) →
  (∀ r, ∃ replies c, runOracle M (oracleOf (answers v)) false (List.ofFn r) (start M (pub n m L)) =
          some (outCode (out v r), replies, c) ∧ c ≤ t ∧ ∀ i, 0 ≤ (out v r).2 i) ∧
  (∀ i, 0 ≤ mean (fun r => (utility (v i) i (out v r):ℝ))) ∧
  (∀ i w, adm L false w →
    mean (fun r => (utility (v i) i (out (Function.update v i w) r):ℝ)) ≤
    mean (fun r => (utility (v i) i (out v r):ℝ))) ∧
  ∀ a, α*(welfare v a:ℝ) ≤ mean (fun r => (welfare v (out v r).1:ℝ))

structure Prior (n : Nat) where
  size : Fin n → Nat
  value : (i : Fin n) → Fin (size i) → ℚ
  weight : (i : Fin n) → Fin (size i) → ℚ
  distinct : ∀ i, Function.Injective (value i)
  positive : ∀ i j, 0 ≤ value i j ∧ 0 < weight i j
  normalized : ∀ i, ∑ j, weight i j=1
abbrev Report {n} (P : Prior n) := (i : Fin n) → Fin (P.size i)
def priorCode {n} (P : Prior n) := vec (fun i : Fin n => code (P.size i)++
  vec (fun j => ratCode (P.value i j)++ratCode (P.weight i j)) (fun j : Fin (P.size i) => j)) (fun i => i)
def reportCode {n} (P : Prior n) (v : Report P) := vec ratCode (fun i => P.value i (v i))
def singleUtility {n} (i : Fin n) (x : ℚ) (z : (Fin n → ℚ) × (Fin n → ℚ)) := x*z.1 i-z.2 i
def singleWelfare {n} (P : Prior n) (v : Report P) (a : Fin n → ℚ) := ∑ i, P.value i (v i)*a i
/-- Finite, prefix-free halting words are disjoint cylinders of fair-coin
probability 2^(-length); their countable sum accommodates unbounded stopping times. -/
def weighted (go : Bits → Option TraceResult) (f : Bits → TraceResult → ℝ) (r : Bits) : ℝ :=
  match go r with | none => 0 | some a => (1/2:ℝ)^r.length*f r a

def blackBoxTruth : Prop := ∃ (M : OracleProgram) (K d : Nat), ∀ n B : Nat, ∀ P : Prior n,
  ∀ A : Report P → Fin n → ℚ, (∀ v i, 0 ≤ A v i ∧ A v i ≤ 1 ∧ (A v i).num.natAbs < 2^B ∧ (A v i).den < 2^B) →
  let O := oracleOf (fun q a => ∃ v, q=reportCode P v ∧ a=vec ratCode (A v))
  let go v r := exactRun M O r (start M (pub n (priorCode P).length B++priorCode P++reportCode P v))
  ∃ out : Report P → Bits → ((Fin n → ℚ) × (Fin n → ℚ)),
  (∀ v, Summable (weighted (go v) (fun _ _ => 1)) ∧ (∑' r, weighted (go v) (fun _ _ => 1) r)=1 ∧
    let cost := weighted (go v) (fun r a => (r.length+a.2.2:Nat))
    Summable cost ∧ (∑' r, cost r) ≤ K*(n+(priorCode P).length+B+1)^d ∧
    (∀ r y obs c, go v r=some (y,obs,c) →
      y=vec ratCode (out v r).1++vec ratCode (out v r).2 ∧ vec ratCode (out v r).1 ∈ obs) ∧
    ∀ i, Summable (weighted (go v) (fun r _ => |((out v r).2 i:ℝ)|))) ∧
  (∀ v i j, let alt : Report P := Function.update v i j
            let payoff w := ∑' r, weighted (go w) (fun s _ => (singleUtility i (P.value i (v i)) (out w s):ℝ)) r
            payoff alt ≤ payoff v) ∧
  (∑ v : Report P, (∏ i, (P.weight i (v i):ℝ))*(singleWelfare P v (A v):ℝ)) ≤
    ∑ v : Report P, (∏ i, (P.weight i (v i):ℝ))*
      ∑' r, weighted (go v) (fun s _ => (singleWelfare P v (out v s).1:ℝ)) r

end
end Auction
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/DynLogic.lean -/
section
namespace TCS500.Full.D
noncomputable section
open scoped Classical
inductive DynamicFormula (σ τ : Sig) : Nat → Type where
  | eq {n} (i j : Fin n) : DynamicFormula σ τ n
  | lt {n} (i j : Fin n) : DynamicFormula σ τ n
  | add {n} (i j k : Fin n) : DynamicFormula σ τ n
  | mul {n} (i j k : Fin n) : DynamicFormula σ τ n
  | inp {n} (a : Atom σ (Fin n)) : DynamicFormula σ τ n
  | aux {n} (a : Atom τ (Fin n)) : DynamicFormula σ τ n
  | neg {n} (f : DynamicFormula σ τ n) : DynamicFormula σ τ n
  | both {n} (f g : DynamicFormula σ τ n) : DynamicFormula σ τ n
  | existsVar {n} (f : DynamicFormula σ τ (n+1)) : DynamicFormula σ τ n
def DynamicFormula.eval {σ τ n} (I : Rel σ (Fin n)) (A : Rel τ (Fin n)) :
    {l : Nat} → DynamicFormula σ τ l → (Fin l → Fin n) → Prop
  | _,.eq i j,v => v i=v j
  | _,.lt i j,v => v i<v j
  | _,.add i j k,v => (v i).val+(v j).val=(v k).val
  | _,.mul i j k,v => (v i).val*(v j).val=(v k).val
  | _,.inp a,v => holds I v a | _,.aux a,v => holds A v a
  | _,.neg f,v => ¬f.eval I A v | _,.both f g,v => f.eval I A v ∧ g.eval I A v
  | _,.existsVar f,v => ∃ x, f.eval I A (Fin.cases x v)
abbrev Update (σ : Sig) (n : Nat) := (i : Fin σ.length) × (Bool × Tuple σ i (Fin n))
def replaceTuple {σ n} (I : Rel σ (Fin n)) (e : Update σ n) : Rel σ (Fin n) := fun i t =>
  if h : e.1=i then (if h ▸ e.2.2=t then e.2.1=true else I i t) else I i t
structure FOProgram (σ : Sig) where
  extra : Sig
  init : (i : Fin (0::extra).length) → DynamicFormula σ (0::extra) ((0::extra).get i)
  update : (i : Fin σ.length) → Bool → (j : Fin (0::extra).length) →
    DynamicFormula σ (0::extra) (σ.get i+(0::extra).get j)
def FOProgram.exec {σ n} (p : FOProgram σ) (ops : List (Update σ n)) :=
  let initAux : Rel (0::p.extra) (Fin n) := fun j t => (p.init j).eval (fun _ _ => False) (fun _ _ => False) t
  ops.foldl (fun (s : Rel σ (Fin n) × Rel (0::p.extra) (Fin n)) e =>
      (replaceTuple s.1 e, fun j t => (p.update e.1 e.2.1 j).eval s.1 s.2 (Fin.addCases e.2.2 t)))
    ((fun _ _ => False),initAux)
def dynFO := ∃ (σ : Sig) (P : (n : Nat) → Rel σ (Fin n) → Prop) (L : Lang), inP L ∧
  (∀ (X : Instance σ), 0<X.n → (L X.bits ↔ P X.n X.interp)) ∧
  (∀ n (I : Rel σ (Fin n)) (e : Equiv.Perm (Fin n)), P n I ↔ P n (fun i t => I i (e ∘ t))) ∧
  ¬∃ p : FOProgram σ, ∀ n ≥ 1, ∀ ops : List (Update σ n),
    let s := p.exec ops
    s.2 ⟨0,by simp⟩ Fin.elim0 ↔ P n s.1
end
end TCS500.Full.D
end


/-- The TCS-7437 predicate from this collection of definitions. -/
noncomputable def TCS500_D_Interaction := @TCS500.Full.D.dynFO


