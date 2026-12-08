-- Prove2me | Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
-- name    : TCS500_B_Foundations
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:41:07.38365+00:00
-- url     : https://prove2.me/theorems/2a949bae-741d-5f9f-89b4-eef65bfe341a
-- title:
--   TCS500 · Finite computation, circuits and combinatorial structures
-- statement:
--   Defines finite programs, circuits and combinatorial models, six-state Turing machines, and finite triangulations for homeomorphism.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0022, TCS-0427, TCS-0465, TCS-0491, TCS-6545, TCS-6546, TCS-6547, TCS-6647, TCS-6648, TCS-6685, TCS-7167, TCS-7226, TCS-7227, TCS-7272, TCS-7274, TCS-7526, TCS-7527, TCS-7528.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Models.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Circuits.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Combinatorics.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Computability.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Homeomorphism.lean

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/Models.lean -/
section
namespace Atlas500.B
open scoped BigOperators
abbrev Word := List Bool
abbrev Cube (n : ℕ) := Fin n → Bool

def natBits (n : ℕ) : Word :=
  ((List.range ((n+1).log2+1)).reverse.map (n+1).testBit)
def frame (x : Word) : Word := List.replicate x.length true ++ [false] ++ x
def encNat (n : ℕ) : Word := frame (natBits n)
def encInt (z : ℤ) : Word := decide (z < 0) :: encNat z.natAbs
def encRat (r : ℚ) : Word := encInt r.num ++ encNat r.den
def tuple (xs : List Word) : Word := xs.flatMap frame
def vector {n : ℕ} {α : Type} (enc : α → Word) (x : Fin n → α) : Word :=
  (List.ofFn x).flatMap enc
def unary (n : ℕ) : Word := List.replicate n true

def polyBound (B k t : ℕ) := B*(t+1)^k
inductive Move | left | stay | right
inductive Action (state cell tapes : Type) where
  | halt
  | step (next : state) (write : tapes → cell) (move : tapes → Move) (out : Option Bool)
/-- Finite, time-invariant transition table. Each step may read one independent fair coin
and append at most one output bit. Deterministic computations use the zero coin sequence. -/
structure TM where
  states : ℕ
  symbols : ℕ
  tapes : ℕ
  table : Fin (states+1) → (Fin (tapes+1) → Fin (symbols+3)) → Bool →
    Action (Fin (states+1)) (Fin (symbols+3)) (Fin (tapes+1))
structure Config (M : TM) where
  q : Fin (M.states+1)
  head : Fin (M.tapes+1) → ℤ
  cells : Fin (M.tapes+1) → ℤ → Fin (M.symbols+3)
  revOutput : Word

def initial (M : TM) (w : Word) : Config M :=
  ⟨0, fun _ => 0, fun i pos => if i = 0 ∧ pos ≥ 0 then
    match w[pos.toNat]? with | none => 0 | some false => 1 | some true => 2
    else 0, []⟩
def sim (M : TM) : ℕ → (ℕ → Bool) → Config M → Option Word
  | 0, _, _ => none
  | t+1, r, s => match M.table s.q (fun i => s.cells i (s.head i)) (r 0) with
    | .halt => some s.revOutput.reverse
    | .step next wr mv out => sim M t (fun j => r (j+1)) {
        q := next
        head := fun i => match mv i with | .left => s.head i-1 | .stay => s.head i | .right => s.head i+1
        cells := fun i j => if j = s.head i then wr i else s.cells i j
        revOutput := out.toList ++ s.revOutput }
def det (M : TM) (w : Word) (t : ℕ) := sim M t (fun _ => false) (initial M w)
def clocked (M : TM) (B k : ℕ) (w : Word) (r : Cube (polyBound B k w.length)) : Option Word :=
  sim M (polyBound B k w.length) (fun j => if h : j < polyBound B k w.length then r ⟨j,h⟩ else false) (initial M w)
noncomputable def frac {α : Type} [Fintype α] (p : α → Prop) : ℝ := by
  classical exact ((Finset.univ.filter p).card : ℝ) / Fintype.card α

def FP (f : Word → Word) : Prop := ∃ M : TM, ∃ B k : ℕ, ∀ w, det M w (polyBound B k w.length) = some (f w)
abbrev Language := Word → Prop
noncomputable def InP (L : Language) : Prop := ∃ M : TM, ∃ B k : ℕ, ∀ w,
  ∃ b : Bool, det M w (polyBound B k w.length) = some [b] ∧ (b = true ↔ L w)
noncomputable def InNP (L : Language) : Prop := ∃ (V : Language) (B k : ℕ), InP V ∧ ∀ w,
  L w ↔ ∃ cert : Word, cert.length ≤ polyBound B k w.length ∧ V (tuple [w,cert])
noncomputable def InBPP (L : Language) : Prop := ∃ M : TM, ∃ B k : ℕ, ∀ w,
  (∀ r, ∃ b : Bool, clocked M B k w r = some [b]) ∧ frac (fun r => ∃ b : Bool, clocked M B k w r = some [b] ∧ (b = true ↔ L w)) ≥ 2/3

def negligible (p : ℕ → ℝ) : Prop := ∀ d : ℕ, d ≥ 1 → ∃ N : ℕ, ∀ n ≥ N, p n ≤ 1 / (n : ℝ)^d

inductive Tree (Q A V : Type) : ℕ → Type where
  | ret {t} (v : V) : Tree Q A V t
  | ask {t} (q : Q) (next : A → Tree Q A V t) : Tree Q A V (t+1)
def answer {Q A V t} (f : Q → A) : Tree Q A V t → V
  | .ret v => v
  | .ask q k => answer f (k (f q))

noncomputable def logtwo (r : ℝ) := Real.log r / Real.log 2
end Atlas500.B
end


/- Source: Atlas500/GroupB/Circuits.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical
inductive Gate where
  | constB (b : Bool)
  | notB (a : ℕ)
  | andB (a b : ℕ)
  | orB (a b : ℕ)
  deriving DecidableEq

def Gate.refs : Gate → List ℕ
  | .constB _ => [] | .notB i => [i] | .andB i j | .orB i j => [i,j]
def Gate.tag : Gate → ℕ
  | .constB false => 0 | .constB true => 1 | .notB _ => 2 | .andB .. => 3 | .orB .. => 4
def Gate.eval (env : List Bool) : Gate → Bool
  | .constB b => b | .notB i => !(env[i]?.getD false)
  | .andB i j => env[i]?.getD false && env[j]?.getD false
  | .orB i j => env[i]?.getD false || env[j]?.getD false
structure BC where
  inputs : ℕ
  gates : List Gate
  outputs : List ℕ

def BC.valid (c : BC) := (∀ i : Fin c.gates.length, ∀ a ∈ c.gates[i].refs, a < c.inputs+i) ∧
  ∀ j ∈ c.outputs, j < c.inputs+c.gates.length
def BC.run (c : BC) (input : Word) : Word :=
  let ws := c.gates.foldl (fun env g => env ++ [g.eval env]) input
  c.outputs.map (fun j => ws[j]?.getD false)
def BC.code (c : BC) : Word := encNat c.inputs ++ encNat c.gates.length ++ c.gates.flatMap (fun g => encNat g.tag ++ g.refs.flatMap encNat) ++ encNat c.outputs.length ++ c.outputs.flatMap encNat

def BC.depth (c : BC) : ℕ :=
  let ds := c.gates.foldl (fun (ds : List ℕ) g => ds ++ [1+(g.refs.map (fun r => ds[r]?.getD 0)).foldl max 0]) (List.replicate c.inputs 0)
  (c.outputs.map (fun r => ds[r]?.getD 0)).foldl max 0

def dollars (n : ℕ) (f : Cube n → ℝ) : ℝ := (∑ x, f x)/(2:ℝ)^n

def indicator (P : Prop) : ℝ := if P then 1 else 0

/-- A sampler uses a fixed polynomial number of fair bits in the explicit input length.
Polynomial-time generation applies to the value on every such tape. -/
structure Sampler (α β : Type) where
  B : ℕ
  k : ℕ
  sample : α → Word → β

def randLen {α β} (s : Sampler α β) (enc : α → Word) (x : α) := polyBound s.B s.k (enc x).length
def mean {α β} (s : Sampler α β) (enc : α → Word) (x : α) (F : β → ℝ) : ℝ :=
  dollars (randLen s enc x) (fun r => F (s.sample x (List.ofFn r)))
def efficient {α β} (E : α → Word) (O : β → Word) (f : α → β) : Prop := ∃ F, FP F ∧ ∀ x, F (E x) = O (f x)
def fastSampler {α β} (E : α → Word) (O : β → Word) (s : Sampler α β) : Prop :=
  ∃ F, FP F ∧ ∀ x r, r.length = randLen s E x → F (tuple [E x, r]) = O (s.sample x r)

def adviceOK (ad : ℕ → Word) : Prop := ∃ B k : ℕ, ∀ n, (ad n).length ≤ polyBound B k n
def oneWay (requireLength nonuniform : Bool) (f : Word → Word) : Prop := FP f ∧
  ∀ I : Sampler Word Word, fastSampler id id I → ∀ ad : ℕ → Word, adviceOK ad →
  (nonuniform = false → ∀ n, ad n = []) → negligible (fun n => dollars n (fun x =>
    let v := f (List.ofFn x)
    mean I id (tuple [unary n, v, ad n]) (fun z => indicator ((requireLength = true → z.length = n) ∧ f z = v))))

def tcs0022 : Prop := (∃ L, InNP L ∧ ¬InP L) → ∃ f, oneWay true false f
def tcs7167 : Prop := ∃ f, oneWay false false f

def ncUniform (f : Word → Word) : Prop := ∃ (G : Word → Word) (C : ℕ → BC) (B k d : ℕ), FP G ∧ ∀ n,
  G (unary n) = (C n).code ∧ (C n).inputs = n ∧ (C n).valid ∧ (C n).depth ≤ d ∧
    (C n).code.length ≤ polyBound B k n ∧ ∀ x : Cube n, (C n).run (List.ofFn x) = f (List.ofFn x)

abbrev Input3 := ℕ × Word × Bool
abbrev DecInput := ℕ × Word × Word
def enc3 (x : Input3) : Word := tuple [unary x.1, x.2.1, [x.2.2]]
def encDec (x : DecInput) : Word := tuple [unary x.1, x.2.1, x.2.2]
def encPair (x : Word × Word) : Word := tuple [x.1,x.2]
def encOpt : Option Bool → Word | none => [] | some b => [b]
structure PKE where
  key : Sampler ℕ (Word × Word)
  enc : Sampler Input3 Word
  dec : DecInput → Option Bool

def pkeLaw (p : PKE) (n : ℕ) (b : Bool) (test : Word → ℝ) := mean p.key unary n (fun K =>
  mean p.enc enc3 (n,K.1,b) (fun c => test (tuple [unary n,K.1,c])))
def pkeHidesBit (nonuniform : Bool) (p : PKE) : Prop :=
  ∀ (D : Sampler Word Bool), fastSampler id (fun b => [b]) D → ∀ ad, adviceOK ad →
  (nonuniform = false → ∀ n, ad n = []) → negligible (fun n =>
    let test := fun w => mean D id (tuple [w,ad n]) (fun b => indicator (b=true))
    |pkeLaw p n true test-pkeLaw p n false test|)
def securePKE (nonuniform : Bool) (p : PKE) : Prop := fastSampler unary encPair p.key ∧
  fastSampler enc3 id p.enc ∧ efficient encDec encOpt p.dec ∧
  (∀ b, negligible (fun n => mean p.key unary n (fun K => mean p.enc enc3 (n,K.1,b)
      (fun c => indicator (p.dec (n,K.2,c) ≠ some b))))) ∧
  pkeHidesBit nonuniform p

def tcs6545 : Prop := (∃ f, oneWay true false f) → ∃ p, securePKE false p

def lengthRegular (f : Word → Word) : Prop := ∃ l : ℕ → ℕ, efficient unary unary l ∧
  ∀ w, (f w).length = l w.length

def tcs7274 : Prop := (∃ f, oneWay true true f ∧ lengthRegular f) →
  ∃ g, oneWay true true g ∧ lengthRegular g ∧ ncUniform g

def tcs6546 : Prop := (∃ f, oneWay true true f ∧ lengthRegular f) →
  ∃ (m : ℕ → ℕ) (gen : Sampler ℕ Word) (eval : DecInput → Word), efficient unary unary m ∧ fastSampler unary id gen ∧
  efficient encDec id eval ∧ (∀ n, m n ≥ n) ∧
  (∀ n, n ≥ 1 → ∀ r : Cube (randLen gen unary n), let pk := gen.sample n (List.ofFn r)
    let F := fun (x : Cube (m n)) => eval (n,pk,List.ofFn x)
    (∀ x, (F x).length = m n) ∧ Function.Injective F) ∧
  ∀ I : Sampler Word Word, fastSampler id id I → ∀ ad, adviceOK ad → negligible (fun n =>
    mean gen unary n (fun pk => dollars (m n) (fun x => let y := eval (n,pk,List.ofFn x)
      mean I id (tuple [unary n,pk,y,ad n]) (fun z => indicator (z.length = m n ∧ eval (n,pk,z) = y)))))

def tcs6547 : Prop := (∃ f, oneWay true true f) →
  ∃ (gen : Sampler ℕ Word) (hash : DecInput → Word), fastSampler unary id gen ∧ efficient encDec id hash ∧
  (∀ n, n ≥ 1 → ∀ r : Cube (randLen gen unary n), ∀ x : Cube (2*n),
    (hash (n, gen.sample n (List.ofFn r), List.ofFn x)).length = n) ∧
  ∀ D : Sampler Word (Word × Word), fastSampler id encPair D → ∀ ad, adviceOK ad → negligible (fun n =>
    mean gen unary n (fun pk => mean D id (tuple [unary n, pk, ad n]) (fun z => indicator
      (z.1 ≠ z.2 ∧ z.1.length = 2*n ∧ z.2.length = 2*n ∧ hash (n,pk,z.1) = hash (n,pk,z.2)))))

def tv {m} (p q : Cube m → ℝ) := (∑ z, |p z-q z|)/2
def law (C : BC) (m : ℕ) (z : Cube m) := frac (fun r : Cube C.inputs => C.run (List.ofFn r) = List.ofFn z)
/-- Charge all random input nodes, including unused ones, in the sampling-circuit description. -/
def samplingCode (c : BC) : Word := unary c.inputs ++ [false] ++ c.code

def tcs7272 : Prop := ∃ red : Word → Word, FP red ∧ ∀ X Y : BC, X.valid → Y.valid →
  X.outputs.length = Y.outputs.length → ∃ Z : BC, Z.valid ∧ samplingCode Z = red (tuple [samplingCode X,samplingCode Y]) ∧
  let m := Z.outputs.length; let s := X.outputs.length
  m ≥ 3 ∧ (tv (law X s) (law Y s) < 1/3 → tv (law Z m) (fun _ => (2:ℝ)^(-(m:ℤ))) < 1/(m:ℝ)) ∧
  (tv (law X s) (law Y s) > 2/3 → tv (law Z m) (fun _ => (2:ℝ)^(-(m:ℤ))) > 1-1/(m:ℝ))
end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Combinatorics.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical

abbrev Family (n : ℕ) := Finset (Finset (Fin n))
def clutter {n} (F : Family n) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B
def minorStep {n} (F G : Family n) : Prop := ∃ v : Fin n,
  G = F.filter (fun A => v ∉ A) ∨
  let H := F.image (fun A => A.erase v)
  G = H.filter (fun A => ∀ B ∈ H, B ⊆ A → B = A)
def packingEquality {n} (F : Family n) (w : Fin n → ℕ) : Prop :=
  ∃ (T : Finset (Fin n)) (y : Finset (Fin n) → ℕ),
    (∀ A ∈ F, (A ∩ T).Nonempty) ∧ (∀ i, ∑ A ∈ F.filter (fun A => i ∈ A), y A ≤ w i) ∧
    ∑ i ∈ T, w i = ∑ A ∈ F, y A
/-- Equality of feasible primal and dual integer values is an optimum certificate by weak duality. -/
def tcs7227 : Prop := ∀ n (F : Family n), clutter F → ∅ ∉ F →
  (∀ G, Relation.ReflTransGen minorStep F G → ∅ ∉ G → packingEquality G (fun _ => 1)) →
  ∀ w, packingEquality F w

def connected {n} (r : Fin n → Fin n → Prop) := ∀ x y, Relation.ReflTransGen r x y
def tcs7226 : Prop := ∀ n m (tail head : Fin m → Fin n), (∀ e, tail e ≠ head e) →
  let arc := fun x y => ∃ e, tail e = x ∧ head e = y
  let cuts := fun (S : Finset (Fin n)) => S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ e, head e ∈ S → tail e ∈ S
  let cross := fun (S : Finset (Fin n)) => Finset.univ.filter (fun e => tail e ∈ S ∧ head e ∉ S)
  connected (fun x y => arc x y ∨ arc y x) → ¬ connected arc →
  ∀ t : ℕ, 0 < t → (∀ S, cuts S → t ≤ (cross S).card) → ∃ color : Fin m → Fin t,
    ∀ S, cuts S → ∀ i, ∃ e ∈ cross S, color e = i

def tcs0491 : Prop := ∀ k : ℕ, k ≥ 1 → ∃ C : ℝ, C > 0 ∧ ∀ n : ℕ, n ≥ 2 →
  ∃ t : ℕ, (t : ℝ) ≤ C*(1+logtwo n)^2 ∧
  ∃ tree : Tree (Fin k → Fin n) (Fin k → Fin n) (Fin k → Fin n) t,
    ∀ f, Monotone f → f (answer f tree) = answer f tree

def Access {n} (G : Finset (Fin n) → Prop) : Prop := ¬G ∅ ∧ G Finset.univ ∧ ∀ A B, G A → A ⊆ B → G B
abbrev Shares {n} (s : Fin n → ℕ) := (i : Fin n) → Fin (s i)
def Perfect {n} (G : Finset (Fin n) → Prop) (s : Fin n → ℕ) : Prop :=
  (∀ i, 0 < s i) ∧ ∃ p : Bool → Shares s → ℝ, (∀ b x, 0 ≤ p b x) ∧ (∀ b, ∑ x, p b x = 1) ∧
  ∀ A : Finset (Fin n), let view := fun (x : Shares s) (i : A) => x i
    (G A → ∃ decode : ((i : A) → Fin (s i)) → Bool, ∀ b x, p b x > 0 → decode (view x) = b) ∧
    (¬G A → ∀ z, ∑ x, (if view x = z then p true x else 0) = ∑ x, (if view x = z then p false x else 0))

def tcs0465 : Prop := ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c < 1/2 ∧ ∀ n ≥ 1, ∀ G, @Access n G →
  ∃ s, Perfect G s ∧ ∀ i, logtwo (s i) ≤ K*(2:ℝ)^(c*n)
def tcs7526 : Prop := ∃ c : ℝ, 0 < c ∧ ∃ N ≥ 1, ∀ n ≥ N, ∃ G, @Access n G ∧
  ∀ s, Perfect G s → ∃ i, (2:ℝ)^(c*n) ≤ logtwo (s i)

def tcs7527 : Prop := ∃ C : ℝ, 0 < C ∧ ∃ k ≥ 1, ∀ n ≥ 2, ∃ R ≥ 1,
  ∃ (q : Bool → Fin n → Fin R → Word) (a : Bool → Cube n → Word → Word)
    (decode : Fin n → Fin R → Word → Word → Bool),
  (∀ j i i' w, (Finset.univ.filter (fun r => q j i r = w)).card = (Finset.univ.filter (fun r => q j i' r = w)).card) ∧
  ∀ x i r, let u := q false i r; let v := q true i r
    let p := a false x u; let z := a true x v
    decode i r p z = x i ∧ ((u.length + v.length + p.length + z.length : ℕ) : ℝ) ≤ C*(logtwo n)^k

def tcs7528 : Prop := ∃ ε C : ℝ, 0 < ε ∧ ε < 2/3 ∧ 0 < C ∧ ∃ N₀ : ℕ, N₀ ≥ 2 ∧ ∀ N : ℕ, N ≥ N₀ →
  ∃ s t : ℕ, (s:ℝ) ≤ C*N^((2:ℝ)/3-ε) ∧ (t:ℝ) ≤ C*N^((2:ℝ)/3-ε) ∧
  ∃ (advice : (Fin N → Fin N) → Cube s) (D : Fin N → Cube s → Tree (Fin N) (Fin N) (Fin N) t),
    frac (fun (f : Fin N → Fin N) => frac (fun x => f (answer f (D (f x) (advice f))) = f x) ≥ 1/2) ≥ 1/2

end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Computability.lean -/
section
namespace Atlas500.B
noncomputable section
open Classical
abbrev BBTable := Fin 6 → Bool → Bool × Bool × Option (Fin 6)
structure BBCfg where
  q : Option (Fin 6)
  head : ℤ
  cells : ℤ → Bool

def bbStep (M : BBTable) (c : BBCfg) : BBCfg := match c.q with
  | none => c
  | some q => let (bit,right,next) := M q (c.cells c.head)
              ⟨next, if right then c.head+1 else c.head-1, fun j => if j=c.head then bit else c.cells j⟩
def bbRun (M : BBTable) (t : ℕ) := (bbStep M)^[t] ⟨some 0,0,fun _ => false⟩
def haltAt (M : BBTable) (t : ℕ) := (bbRun M t).q = none ∧ ∀ s<t, (bbRun M s).q ≠ none
abbrev BBTransition := Bool × Bool × Option (Fin 6)

/-- Six explicit rows in state order A through F. Each pair gives the
zero-symbol and one-symbol transitions, respectively. -/
structure BBWitness where
  A : BBTransition × BBTransition
  B : BBTransition × BBTransition
  C : BBTransition × BBTransition
  D : BBTransition × BBTransition
  E : BBTransition × BBTransition
  F : BBTransition × BBTransition

def BBWitness.table (w : BBWitness) : BBTable := fun q b =>
  let r := match q with
    | 0 => w.A | 1 => w.B | 2 => w.C | 3 => w.D | 4 => w.E | 5 => w.F
  if b then r.2 else r.1

def BBWitness.ofTable (M : BBTable) : BBWitness :=
  let row := fun i => (M i false, M i true)
  ⟨row 0, row 1, row 2, row 3, row 4, row 5⟩

theorem BBWitness.ofTable_table (M : BBTable) : (BBWitness.ofTable M).table = M := by
  funext q b
  fin_cases q <;> cases b <;> rfl

def tcs6685 (candidate : BBWitness) : Prop :=
  ∃ t, haltAt candidate.table t ∧ ∀ M s, haltAt M s → s ≤ t

abbrev Cantor := ℕ → Bool
inductive CounterOp where
  | halt
  | inc (r target : ℕ)
  | dec (r ifZero ifPos : ℕ)
  | oracle (r no yes : ℕ)
/-- Unbounded natural counters, inc/zero-test/dec, and one membership-query instruction. -/
def counterRun (P : List CounterOp) (B : Cantor) : ℕ → ℕ → (ℕ → ℕ) → Option ℕ
  | 0, _, _ => none
  | t+1, q, R => match P[q]? with
    | none => none
    | some .halt => some (R 0)
    | some (.inc r next) => counterRun P B t next (Function.update R r (R r+1))
    | some (.dec r ifZero ifPos) => if R r=0 then counterRun P B t ifZero R else counterRun P B t ifPos (Function.update R r (R r-1))
    | some (.oracle r no yes) => counterRun P B t (if B (R r) then yes else no) R

def turingLE (A B : Cantor) := ∃ P, ∀ n, ∃ t, counterRun P B t 0 (Function.update (fun _ => 0) 0 n) = some (if A n then 1 else 0)
def degreeEq (A B : Cantor) := turingLE A B ∧ turingLE B A
/-- Automorphisms are represented by functions on representatives, respecting and reflecting the order. -/
def tcs6647 : Prop := ∀ F : Cantor → Cantor, (∀ X Y, turingLE X Y ↔ turingLE (F X) (F Y)) →
  (∀ Y, ∃ X, degreeEq (F X) Y) → ∀ X, degreeEq (F X) X

def enumerated (M : TM) (k : ℕ) (w : Word) := ∃ t, det M (encNat k ++ frame w) t = some [true]
def MLtest (M : TM) := ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
  let count := (Finset.univ.filter (fun w : Cube n => ∃ s ≤ n, enumerated M k ((List.ofFn w).take s))).card
  count*2^k ≤ 2^n

def mlRandom (x : Cantor) := ∀ M, MLtest M → ∃ k ≥ 1, ∀ n, ¬enumerated M k ((List.range n).map x)
abbrev Hist := List (ℕ × Bool)
def history (h : Hist) := encNat h.length ++ h.flatMap (fun e => encNat e.1 ++ [e.2])
def bet (M : TM) (h : Hist) (j : ℕ) (q : ℚ) := ∃ t, det M (history h) t = some (encNat j ++ encRat q)
def legalBets (M : TM) := ∀ h : Hist, (h.map Prod.fst).Nodup → ∀ t out, det M (history h) t = some out →
  ∃ j q, out = encNat j ++ encRat q ∧ j ∉ h.map Prod.fst ∧ 0 ≤ q ∧ q ≤ 2
inductive Play (M : TM) (x : Cantor) : Hist → ℚ → Prop where
  | start : Play M x [] 1
  | move {h c j q} : Play M x h c → bet M h j q → Play M x (h++[(j,x j)]) (c*(if x j then 2-q else q))
def klRandom (x : Cantor) := ∀ M, legalBets M → ∃ C : ℚ, ∀ h c, Play M x h c → c ≤ C

def tcs6648 : Prop := ∀ x, klRandom x → mlRandom x
end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Homeomorphism.lean -/
section
namespace Atlas500.B
namespace ThreeManifold

abbrev FaceSlot (t : ℕ) := Fin t × Fin 4

/-- A triangular face is indexed by its missing vertex. The remaining vertices
are ordered by their original labels, giving three indices in each face. -/
def facePerm : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 2
  | 4 => (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  | 5 => (Equiv.swap 1 2).trans (Equiv.swap 0 1)

structure Attachment (t : ℕ) where
  partner : FaceSlot t
  permutation : Fin 6

structure Triangulation where
  count : ℕ
  pairing : FaceSlot count → Option (Attachment count)

def Reciprocal (T : Triangulation) : Prop :=
  ∀ s a, T.pairing s = some a → a.partner ≠ s ∧
    ∃ b, T.pairing a.partner = some b ∧ b.partner = s ∧
      facePerm b.permutation = (facePerm a.permutation).symm

abbrev Tetrahedron := {x : Fin 4 → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The affine face map in barycentric coordinates. The missing coordinate is
zero and the affine gluing sends each of the other three coordinates to its mate. -/
def Glues (T : Triangulation) (x y : Fin T.count × Tetrahedron) : Prop :=
  ∃ f a, T.pairing (x.1, f) = some a ∧ y.1 = a.partner.1 ∧
    x.2.val f = 0 ∧ y.2.val a.partner.2 = 0 ∧
    ∀ i : Fin 3, x.2.val (f.succAbove i) =
      y.2.val (a.partner.2.succAbove (facePerm a.permutation i))

/-- Finite disjoint union of copies of the standard tetrahedron, glued along
the indicated face maps. The topology on the quotient is the quotient topology. -/
abbrev Realization (T : Triangulation) := Quotient (Relation.EqvGen.setoid (Glues T))

abbrev ThreeSpace := Fin 3 → ℝ
abbrev HalfSpace := {x : ThreeSpace // 0 ≤ x 2}

def HasChartAt {X : Type} [TopologicalSpace X] (x : X) (E : Type)
    [TopologicalSpace E] : Prop :=
  ∃ (U : Set X) (V : Set E), IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)

def Promised (T : Triangulation) : Prop :=
  0 < T.count ∧ Reciprocal T ∧ CompactSpace (Realization T) ∧
    ConnectedSpace (Realization T) ∧ T2Space (Realization T) ∧
    SecondCountableTopology (Realization T) ∧
    ∀ x : Realization T, HasChartAt x ThreeSpace ∨ HasChartAt x HalfSpace

def fixedBits (width value : ℕ) : Word :=
  (List.range width).reverse.map value.testBit

/-- Unary tetrahedron count and its delimiter, then all 4t slots in label
order. A paired slot stores its partner tetrahedron, face and permutation.
For positive t, log2(t) + 1 is ceil(log2(t+1)). -/
def encode (T : Triangulation) : Word :=
  let slot := fun s => match T.pairing s with
    | none => [false]
    | some a => [true] ++ fixedBits (T.count.log2 + 1) a.partner.1.val ++
        fixedBits 2 a.partner.2.val ++ fixedBits 3 a.permutation.val
  unary T.count ++ [false] ++
    (List.ofFn fun i : Fin T.count => (List.ofFn fun f : Fin 4 => slot (i,f)).flatten).flatten

end ThreeManifold
open ThreeManifold

/-- Polynomial certificates for homeomorphism on the promised input pairs.
The single verifier halts on every bit string. A homeomorphic pair has a short
accepting witness and every accepted witness on a promised pair is sound. -/
def tcs0427 : Prop :=
  ∃ (V : TM) (timeFactor timeDegree certFactor certDegree : ℕ),
    let run := fun bits : Word => det V bits (polyBound timeFactor timeDegree bits.length)
    (∀ bits, ∃ b : Bool, run bits = some [b]) ∧
    ∀ T U : Triangulation, Promised T → Promised U →
      let input := encode T ++ encode U
      let accepts := fun w : Word => run (tuple [input, w]) = some [true]
      let homeomorphic := Nonempty (Realization T ≃ₜ Realization U)
      (homeomorphic → ∃ w : Word, w.length ≤ polyBound certFactor certDegree input.length ∧ accepts w) ∧
      (∀ w : Word, accepts w → homeomorphic)

end Atlas500.B
end


/-- The TCS-7227 predicate from this collection of definitions. -/
noncomputable def TCS500_B_Foundations := @Atlas500.B.tcs7227


