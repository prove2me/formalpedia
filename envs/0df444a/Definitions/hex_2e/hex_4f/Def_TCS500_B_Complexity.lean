-- Prove2me | Definitions.hex_2e.hex_4f.Def_TCS500_B_Complexity
-- name    : TCS500_B_Complexity
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:15.802218+00:00
-- url     : https://prove2.me/theorems/2e4fef8b-5057-545a-9986-db551b0d2811
-- title:
--   TCS500 · Query complexity and circuit learning
-- statement:
--   Defines query complexity and learning predicates for finite Boolean circuits.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-3709, TCS-5434, TCS-5793, TCS-6550.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/CircuitLearningExtra.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedComplexity.lean

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations
import Definitions.hex_a5.hex_52.Def_TCS500_B_Query

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/CircuitLearningExtra.lean -/
section
/-! Adaptive membership-query machines have a persistent editable query tape. One move
updates one cell. A query consults the current string and keeps the tape for subsequent
queries. A submitted word of the wrong length is an invalid computation. -/
namespace TCS500.Full.B.CircuitLearning
open AtlasA
open scoped BigOperators
abbrev Cube (n : Nat) := Fin n → Bool
noncomputable section
open Classical

inductive Family where | ac | prime (p : Nat) | acc | tc | nc | formula | circuit
def legalFamily : Family → Prop | .prime p => Nat.Prime p | _ => True
structure Params where
  exponent : Nat
  depth : Nat
  modulus : Nat
def Params.ok (θ : Params) := 1≤θ.exponent ∧ 1≤θ.depth ∧ 2≤θ.modulus
def base : Family → Params → Basis
  | .ac,_ => .tc true | .prime p,_ => .acc p | .acc,θ => .acc θ.modulus | .tc,_ => .tc true
  | _,_ => .dm
def wires (c : Circuit) := (c.gates.map fun g => g.wires.length).sum
def classCircuit (F : Family) (θ : Params) (n : Nat) (c : Circuit) :=
  let b:=base F θ
  c.valid n b ∧ c.outs.length=1 ∧ wires c≤n^θ.exponent ∧
  match F with
  | .ac => (∀ g ∈ c.gates, match g.kind with | .and | .or | .neg => True | _ => False) ∧ c.depth b n ≤ θ.depth
  | .prime _ | .acc | .tc => c.depth b n ≤ θ.depth
  | .nc => c.depth b n ≤ θ.depth * n.log2.succ
  | .formula => ∀ i : Fin c.gates.length, (c.gates.flatMap Gate.wires ++ c.outs).count (n+2+i.val) ≤ 1
  | .circuit => True
def ordinary (c : Circuit) (n : Nat) := c.valid n .dm ∧ c.outs.length=1
def result (c : Circuit) (b : Basis) {n : Nat} (x : Cube n) := (c.eval b (List.ofFn x)).getD 0 false
def belongs (F : Family) (θ : Params) (n : Nat) (f : Cube n → Bool) :=
  ∃ c : Circuit, classCircuit F θ n c ∧ ∀ x, result c (base F θ) x=f x
def nums (xs : List Nat) := codeNat xs.length ++ xs.flatMap codeNat
def tag : Kind → List Nat
  | .and => [0] | .or => [1] | .neg => [2] | .majority => [3] | .mod m => [4,m]
  | .binary f => [5]++(List.ofFn f).map Bool.toNat | .const b => [6,b.toNat]
def circuitCode (c : Circuit) := codeNat c.gates.length ++ (c.gates.flatMap fun g => nums (tag g.kind) ++ nums g.wires) ++ nums c.outs

inductive Port where | idle | output (b : Bool) | queryCell (value : Option Bool) (direction : Motion)
inductive Command (Q Γ I : Type) where
  | halt (accept : Bool) | coin (no yes : Q) | ask (no yes : Q)
  | move (q : Q) (input : Motion) (write : I → Γ) (motion : I → Motion) (port : Port)
structure Machine where
  states : Nat
  symbols : Nat
  tapes : Nat
  table : Fin (states+1) → InSym → (Fin tapes → Fin (symbols+1)) → Option Bool →
    Command (Fin (states+1)) (Fin (symbols+1)) (Fin tapes)
structure State (M : Machine) where
  q : Fin (M.states+1)
  inp : Int
  head : Fin M.tapes → Int
  cells : Fin M.tapes → Int → Fin (M.symbols+1)
  queryHead : Nat
  queryBound : Nat
  queryCells : Nat → Option Bool
  outRev : Bits
def start (M : Machine) : State M := ⟨0,0,fun _ => 0,fun _ _ => 0,0,0,fun _ => none,[]⟩
def queryWord {M : Machine} (s : State M) : Bits :=
  (((List.range s.queryBound).map s.queryCells).takeWhile Option.isSome).filterMap id

inductive Step (S : Type) where | invalid | done (accept : Bool) (out : Bits) | go (s : S) | fork (p : ℝ) (a b : S)
def step (M : Machine) (x : Bits) (oracle : Bits → Option ℝ) (s : State M) : Step (State M) :=
  match M.table s.q (symbolAt x s.inp) (fun i => s.cells i (s.head i)) (s.queryCells s.queryHead) with
  | .halt b => .done b s.outRev.reverse
  | .coin no yes => .fork (1/2) {s with q:=no} {s with q:=yes}
  | .ask no yes => match oracle (queryWord s) with
    | none => .invalid | some p => .fork p {s with q:=no} {s with q:=yes}
  | .move q dir v motion port => .go {
      q, inp:=max 0 (min ((x.length+1:Nat):Int) (shift s.inp dir))
      head:=fun i => shift (s.head i) (motion i)
      cells:=fun i j => if j=s.head i then v i else s.cells i j
      queryHead:=match port with | .queryCell _ d => (shift s.queryHead d).toNat | _ => s.queryHead
      queryBound:=match port with | .queryCell _ _ => max s.queryBound (s.queryHead+1) | _ => s.queryBound
      queryCells:=match port with | .queryCell cell _ => Function.update s.queryCells s.queryHead cell | _ => s.queryCells
      outRev:=match port with | .output b=>b::s.outRev | _=>s.outRev }
def chance (M : Machine) (x : Bits) (O : Bits → Option ℝ) (accept : Bool → Bits → Prop) : Nat → State M → ℝ
  | 0,_ => 0
  | t+1,s => match step M x O s with
    | .invalid => 0
    | .done b y => if accept b y then 1 else 0
    | .go z => chance M x O accept t z
    | .fork p a b => (1-p)*chance M x O accept t a + p*chance M x O accept t b
def safe (M : Machine) (x : Bits) (O : Bits → Option ℝ) (terminal : Bits → Prop) : Nat → State M → Prop
  | 0,_ => False
  | t+1,s => match step M x O s with
    | .invalid => False
    | .done _ y => terminal y
    | .go z => safe M x O terminal t z
    | .fork p a b => (p<1 → safe M x O terminal t a) ∧ (0<p → safe M x O terminal t b)
def liftOracle {n} (p : Cube n → ℝ) (z : Bits) : Option ℝ :=
  if h : z.length=n then some (p (fun i=> z[i.val]'(h.symm ▸ i.isLt))) else none
def deterministic {n} (f : Cube n → Bool) := liftOracle (fun x => if f x then 1 else 0)
def average {α : Type} [Fintype α] (g : α → ℝ) := (∑ x, g x)/(Fintype.card α:ℝ)
def unary (n : Nat) := List.replicate n true
def validOut (n : Nat) (y : Bits) := ∃ h, ordinary h n ∧ circuitCode h=y
def learn (F : Family) := ∀ θ : Params, θ.ok → ∃ (A : Machine) (c k : Nat),
  ∀ n q : Nat, 2≤n → 2≤q → let inp:=pair (unary n) (unary q); let t:=poly c k (n+q)
    (∀ f : Cube n → Bool, safe A inp (deterministic f) (fun _=>True) t (start A)) ∧
    ∀ f : Cube n → Bool, belongs F θ n f →
      chance A inp (deterministic f) (fun _ y => ∃ h, ordinary h n ∧ circuitCode h=y ∧
        average (fun x => if result h .dm x≠f x then 1 else 0)≤1/(q:ℝ)) t (start A) ≥ 2/3

def prf (F : Family) := ∃ (θ : Params) (r : Nat) (a : Nat → Nat) (len S : Bits → Bits)
    (H : (n : Nat) → Cube (a n) → Circuit),
  θ.ok ∧ FP len ∧ FP S ∧
  (∀ n ≥ 2, len (unary n)=bin (a n) ∧ a n≤n^r ∧ ∀ s : Cube (a n),
    let c:=H n s
    ordinary c n ∧ S (pair (unary n) (List.ofFn s))=circuitCode c ∧
    belongs F θ n (result c .dm)) ∧
  ∀ (D : Machine) (c k : Nat), (∀ n ≥ 2, ∀ f : Cube n → Bool,
    safe D (unary n) (deterministic f) (fun _=>True) (poly c k n) (start D)) →
    ∀ j ≥ 1, ∃ n₀ : Nat, ∀ n ≥ max n₀ 2,
      let observe := fun f : Cube n → Bool => chance D (unary n) (deterministic f) (fun b _ => b=true) (poly c k n) (start D)
      |average (fun s : Cube (a n) => observe (result (H n s) .dm)) - average observe| ≤ 1/(n:ℝ)^j
def tcs5793 := ∀ F : Family, legalFamily F → (¬ learn F) → prf F

def corr {n} (p : Cube n → ℝ) (f : Cube n → Bool) :=
  average fun x => (if f x then 1 else -1)*(2*p x-1)
def tcs5434 := ∀ d m k : Nat, 1≤d → 2≤m → 1≤k →
  ∃ (A : Machine) (n₀ : Nat) (σ : Nat → ℝ) (T : Nat → Nat),
    (∀ n ≥ 2, 0≤σ n) ∧ (∀ b : ℝ, 0<b → ∃ N : Nat, ∀ n ≥ max 2 N, b*Real.logb 2 n≤σ n) ∧
    ∀ n ≥ max 2 n₀, (T n:ℝ)≤(2:ℝ)^((n:ℝ)-σ n) ∧
      ∀ p : Cube n → ℝ, (∀ x, 0≤p x ∧ p x≤1) →
        let oracle:=liftOracle p; let input:=unary n
        safe A input oracle (validOut n) (T n) (start A) ∧
        chance A input oracle (fun _ y=>∃ h, ordinary h n ∧ circuitCode h=y ∧
          ∀ g : Circuit, g.valid n (.acc m) → g.outs.length=1 → g.cost true ≤n^k → g.depth (.acc m) n≤d →
            corr p (result g (.acc m)) - (2:ℝ)^(-((n:ℝ)^((99:ℝ)/100))) ≤ corr p (result h .dm)) (T n) (start A) ≥ 1/3
end
end TCS500.Full.B.CircuitLearning
end


/- Source: Atlas500/GroupB/ExtendedComplexity.lean -/
section
namespace Atlas500.B.Extended
open Atlas500.B
open scoped BigOperators
noncomputable section
open Classical

def Ucode (n : ℕ) := frame (((List.range (n.log2+1)).reverse).map n.testBit)
def savedGate (g : Gate) := List.ofFn (fun j : Fin 3 => g.tag.testBit (2-j.val))++g.refs.flatMap Ucode
def savedBC (c : BC) := unary c.inputs++[false]++Ucode c.gates.length++Ucode c.outputs.length++
  c.gates.flatMap savedGate++c.outputs.flatMap Ucode
def residue {q : ℕ} (j : Fin q) := List.ofFn (fun i : Fin ((q-1).log2+1) => j.val.testBit ((q-1).log2-i.val))
def lweIOExp (m : ℕ → ℕ) (real : Bool) : Experiment := fun n f =>
  let q := leastPrime (n^4)
  let enc := fun (A : Fin (m n) → Fin n → Fin q) (y : Fin (m n) → Fin q) =>
    tuple [Ucode n,Ucode (m n),Ucode q,(List.ofFn (fun i => (List.ofFn (A i)).flatMap residue)).flatten,(List.ofFn y).flatMap residue]
  meanFin (fun A => if real then meanFin (fun s : Fin n → Fin q => ∑ y : Fin (m n) → Fin q,
    (∏ i, modNoise q ((n:ℝ)^2) ((y i).val-(∑ j, ((A i j).val:ℤ)*(s j).val)))*f (enc A y)) else meanFin (fun y => f (enc A y)))

def lweObfuscation : Prop := (∀ m : ℕ → ℕ, polynomialN m → (∀ n, m n≥1) → indist true (lweIOExp m true) (lweIOExp m false)) →
  ∃ O : Sampler (ℕ × BC) BC, let enc := fun (p : ℕ × BC) => tuple [unary p.1,savedBC p.2]
  fastSampler enc savedBC O ∧ (∀ n≥2, ∀ c : BC, c.valid → c.outputs.length≥1 → ∀ r : Cube (randLen O enc (n,c)),
    let d := O.sample (n,c) (List.ofFn r); d.valid ∧ d.inputs=c.inputs ∧ d.outputs.length=c.outputs.length) ∧
  (∀ F : ℕ → BC, polynomialN (fun n => (savedBC (F n)).length) → (∀ n≥2, (F n).valid ∧ (F n).outputs.length≥1) →
    negligible (fun n => mean O enc (n,F n) (fun d => indicator (¬eqCircuit (F n) d)))) ∧
  ∀ F G : ℕ → BC, polynomialN (fun n => (savedBC (F n)).length) →
    (∀ n≥2, (F n).valid ∧ (F n).outputs.length≥1 ∧ (G n).valid ∧ (savedBC (F n)).length=(savedBC (G n)).length ∧ eqCircuit (F n) (G n)) →
    indist true (fun n f => mean O enc (n,F n) (fun d => f (savedBC d))) (fun n f => mean O enc (n,G n) (fun d => f (savedBC d)))

abbrev BitsOn {w : ℕ} (S : Finset (Fin w)) := S → Bool
structure LocalTurn (X Y : Type) {w : ℕ} (S : Finset (Fin w)) where
  A : X → QM (BitsOn S)
  B : Y → QM (BitsOn Sᶜ)
def LocalTurn.valid {X Y w S} (u : @LocalTurn X Y w S) := (∀ x, unitaryM (u.A x)) ∧ (∀ y, unitaryM (u.B y))
def LocalTurn.move {X Y w S} (u : @LocalTurn X Y w S) (x : X) (y : Y) (v : QState w) : QState w :=
  matVecQ (fun z z' => u.A x (fun i => z i.val) (fun i => z' i.val)*u.B y (fun i => z i.val) (fun i => z' i.val)) v
def transfer {w} (S : Finset (Fin w)) (wire : Fin w) := if wire∈S then S.erase wire else insert wire S

/-- S lists the qubits currently held by Alice. A quantum transfer changes owner.
A classical transfer broadcasts its measured bit and costs the same single qubit.
Both parties may coherently retain all their private outcomes and work registers. -/
inductive Comm (X Y : Type) (w : ℕ) : ℕ → Finset (Fin w) → Type
 | done {t S} (answer : Y → QM (BitsOn Sᶜ)) : Comm X Y w t S
 | quantum {t S} (u : LocalTurn X Y S) (i : Fin w) (after : Comm X Y w t (transfer S i)) : Comm X Y w (t+1) S
 | classicalBit {t S} (u : LocalTurn X Y S) (i : Fin w) (after : Bool → Comm X Y w t S) : Comm X Y w (t+1) S
def Comm.valid {X Y w} : {t : ℕ} → {S : Finset (Fin w)} → Comm X Y w t S → Prop
 | _, _, .done E => ∀ y, effect (E y)
 | _, _, .quantum u _ next => u.valid ∧ next.valid
 | _, _, .classicalBit u _ next => u.valid ∧ ∀ b, (next b).valid
def Comm.accept {X Y w} (x : X) (y : Y) : {t : ℕ} → {S : Finset (Fin w)} → Comm X Y w t S → QState w → ℝ
 | _, S, .done E, v => form (fun z z' => if ∀ i : S, z i.val=z' i.val then
     E y (fun i => z i.val) (fun i => z' i.val) else 0) v
 | _, _, .quantum u _ next, v => next.accept x y (u.move x y v)
 | _, _, .classicalBit u i next, v => let u' := u.move x y v
   ∑ b : Bool, (next b).accept x y (fun z => if z i=b then u' z else 0)

def commComplexity {X Y : Type} (D : X → Y → Prop) (f : X → Y → Bool) := sInf {t : ℕ |
  ∃ w S, ∃ c : Comm X Y w t S, c.valid ∧ ∃ v : QState w, unitState v ∧ ∀ x y, D x y → goodProb (f x y) (c.accept x y v)}
def noDummy {n} (D : Set (Cube n)) (f : Cube n → Bool) := sInf {t : ℕ | ∃ w : ℕ, 0<w ∧
  let reg := Fin n × Bool × Fin w
  ∃ (v : reg → ℂ) (U : Fin t → QM reg) (E : QM reg), normSqV v=1 ∧ (∀ i, unitaryM (U i)) ∧ effect E ∧
  ∀ x∈D, goodProb (f x) (form E ((List.finRange t).foldl (fun a i => matVecQ (U i)
    (fun (j,b,z) => a (j,xor b (x j),z))) v))}
def lifting : Prop := ∃ (C : ℝ) (k : ℕ), C≥1 ∧ ∀ n≥2, ∃ a b : ℕ, a≥1 ∧ b≥1 ∧ ∃ g : Cube a → Cube b → Bool,
  (∃ x y u v, g x y≠g u v) ∧ ∀ D : Set (Cube n), ∀ f : Cube n → Bool,
    let z := fun (x : Fin n → Cube a) (y : Fin n → Cube b) i => g (x i) (y i)
    let cost := commComplexity (fun x y => z x y∈D) (fun x y => f (z x y))
    let q := noDummy D f
    (q:ℝ)/(C*(logtwo n)^k)≤cost ∧ (cost:ℝ)≤C*(logtwo n)^k*q
end
end Atlas500.B.Extended
end


/-- The TCS-5434 predicate from this collection of definitions. -/
noncomputable def TCS500_B_Complexity := @TCS500.Full.B.CircuitLearning.tcs5434


