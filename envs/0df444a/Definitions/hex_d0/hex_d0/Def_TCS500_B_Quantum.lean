-- Prove2me | Definitions.hex_d0.hex_d0.Def_TCS500_B_Quantum
-- name    : TCS500_B_Quantum
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:46:26.186415+00:00
-- url     : https://prove2.me/theorems/d0d09abb-de53-54d4-a0ad-a437ab307884
-- title:
--   TCS500 · Quantum circuits and information channels
-- statement:
--   Defines quantum circuit evolution and the channel predicates built from finite matrices.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0036, TCS-0037, TCS-2229, TCS-4615, TCS-5077, TCS-6448, TCS-6449, TCS-6518, TCS-6519, TCS-6520, TCS-6522.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Quantum.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Channels.lean

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/Quantum.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical

inductive QGate | h (i : ℕ) | t (i : ℕ) | cx (i j : ℕ)
def QGate.code : QGate → Word
  | .h i => [false,false] ++ encNat i | .t i => [false,true] ++ encNat i | .cx i j => [true] ++ encNat i ++ encNat j

def QGate.valid (m : ℕ) : QGate → Prop | .h i | .t i => i<m | .cx i j => i<m ∧ j<m ∧ i≠j
abbrev QState (n : ℕ) := Cube n → ℂ
def unitState {n} (v : QState n) := ∑ x, Complex.normSq (v x) = 1

def atBit {n} (x : Cube n) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else false
def setBit {n} (x : Cube n) (i : ℕ) (b : Bool) : Cube n := fun j => if j.val=i then b else x j

def qgate {n} (v : QState n) (g : QGate) (x : Cube n) : ℂ := match g with
  | .h i => (v (setBit x i false) + (if atBit x i then -1 else 1)*v (setBit x i true))/(Real.sqrt 2 : ℝ)
  | .t i => if atBit x i then Complex.exp ((Real.pi : ℂ)*Complex.I/4)*v x else v x
  | .cx i j => if atBit x i then v (setBit x j (!(atBit x j))) else v x
structure QC where
  wires : ℕ
  gates : List QGate
  out : ℕ

def QC.valid (c : QC) := c.out < c.wires ∧ ∀ g ∈ c.gates, g.valid c.wires
def QC.code (c : QC) := encNat c.wires ++ encNat c.out ++ encNat c.gates.length ++ c.gates.flatMap QGate.code
def qcAccept (c : QC) {p q : ℕ} (a : QState p) (b : QState q) : ℝ :=
  let start : QState c.wires := fun x =>
    if ∀ j : Fin c.wires, p+q ≤ j.val → x j=false then
      a (fun i => atBit x i.val)*b (fun i => atBit x (p+i.val)) else 0
  let v := c.gates.foldl qgate start
  ∑ x, if atBit x c.out then Complex.normSq (v x) else 0

def uniformQC (p q : ℕ → ℕ) (F : Word → QC) : Prop := efficient id QC.code F ∧
  efficient unary unary p ∧ efficient unary unary q ∧ ∃ B k : ℕ, ∀ x,
  (F x).valid ∧ p x.length+q x.length ≤ (F x).wires ∧ (F x).wires ≤ polyBound B k x.length

def basis {n} (w : Cube n) (x : Cube n) : ℂ := if x=w then 1 else 0
def vzero : QState 0 := fun _ => 1

def bqp (L : Language) := ∃ F, uniformQC (fun _ => 0) (fun _ => 0) F ∧ ∀ x,
  (L x → qcAccept (F x) vzero vzero ≥ 2/3) ∧ (¬ L x → qcAccept (F x) vzero vzero ≤ 1/3)

/-- A single generator seeing only the input length prints a circuit. The data
bits themselves initialize its first n wires in the computational basis. -/
def lengthBQP (L : Language) : Prop :=
  ∃ (F : ℕ → QC) (B k : ℕ), efficient unary QC.code F ∧ ∀ n, let c := F n
    c.valid ∧ n+1 ≤ c.wires ∧ c.wires ≤ polyBound B k n ∧ c.gates.length ≤ polyBound B k n ∧
    ∀ x : Cube n, (L (List.ofFn x) → 2/3 ≤ qcAccept c (basis x) vzero) ∧
      (¬L (List.ofFn x) → qcAccept c (basis x) vzero ≤ 1/3)

def tcs0036 : Prop := ∃ L, lengthBQP L ∧ ¬ InBPP L
def tcs0037 : Prop := ∃ L, InNP L ∧ ¬ lengthBQP L

def witOK (classicalOnly : Bool) {n} (a : QState n) := unitState a ∧ (classicalOnly=true → ∃ x, a=basis x)
def qma (classicalOnly two : Bool) (Y N : Language) : Prop :=
  ∃ p q F, uniformQC p q F ∧ (two=false → ∀ n, q n = 0) ∧ ∀ x,
  (Y x → ∃ (a : QState (p x.length)) (b : QState (q x.length)), witOK classicalOnly a ∧ witOK classicalOnly b ∧ qcAccept (F x) a b ≥ 2/3) ∧
  (N x → ∀ (a : QState (p x.length)) (b : QState (q x.length)), witOK classicalOnly a → witOK classicalOnly b → qcAccept (F x) a b ≤ 1/3)

def tcs6448 : Prop := ∀ Y N, (∀ x, ¬(Y x ∧ N x)) → qma false false Y N → qma true false Y N
def tcs2229 : Prop := ∀ Y N, (∀ x, ¬(Y x ∧ N x)) → qma false true Y N → qma false false Y N

def adviceBQP (classicalOnly : Bool) (L : Language) : Prop :=
  ∃ p F, uniformQC p (fun _ => 0) F ∧ ∃ a : (n : ℕ) → QState (p n), (∀ n, witOK classicalOnly (a n)) ∧
  ∀ x, (L x → 2/3 ≤ qcAccept (F x) (a x.length) vzero) ∧ (¬L x → qcAccept (F x) (a x.length) vzero ≤ 1/3)
def tcs6449 : Prop := ∀ L, adviceBQP false L → adviceBQP true L

def graphWord {n} (G : Fin n → Fin n → Bool) :=
  frame (((List.range (n.log2+1)).reverse).map n.testBit) ++ (List.ofFn (fun i => List.ofFn (G i))).flatten
def simpleGraph {n} (G : Fin n → Fin n → Bool) := (∀ i, G i i=false) ∧ ∀ i j, G i j = G j i
def gi (w : Word) := ∃ (n : ℕ) (G H : Fin n → Fin n → Bool), simpleGraph G ∧ simpleGraph H ∧
  w=graphWord G ++ graphWord H ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i j, G i j = H (σ i) (σ j)
def tcs6522 : Prop := bqp gi

abbrev QM (α : Type) := Matrix α α ℂ

def herm {α : Type} (A : QM α) := ∀ i j, A i j=star (A j i)
def form {α : Type} [Fintype α] (A : QM α) (x : α → ℂ) := (∑ i, ∑ j, star (x i) * A i j * x j).re
def psd {α : Type} [Fintype α] (A : QM α) := herm A ∧ ∀ x, 0 ≤ form A x
def state {α : Type} [Fintype α] (A : QM α) := psd A ∧ ∑ i, A i i = 1

def tcs6518 : Prop := ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ ∃ ρ : QM (Fin a × Fin b), state ρ ∧
  (let pt : QM (Fin a × Fin b) := fun (i,j) (k,l) => ρ (i,l) (k,j)
   (∃ x, form pt x < 0) ∧ ∀ k ≥ 1, ∀ (u v : (Fin k → Fin a) → ℂ) (w z : (Fin k → Fin b) → ℂ),
     let vec := fun (p : (Fin k → Fin a) × (Fin k → Fin b)) => u p.1 * w p.2 + v p.1 * z p.2
     form (fun p q => ∏ i, pt (p.1 i,p.2 i) (q.1 i,q.2 i)) vec ≥ 0)

abbrev Obs (answers : Type) (h : ℕ) := answers → QM (Fin h)
def povm {A : Type} [Fintype A] {h : ℕ} (P : Obs A h) := (∀ a, psd (P a)) ∧ ∀ i j, ∑ a, P a i j = if i=j then 1 else 0
structure Game (X Y A B : Type) where
  prob : X → Y → ℝ
  win : X → Y → A → B → Bool

def gameVal {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (G : Game X Y A B) :=
  sSup {s : ℝ | ∃ h k : ℕ, 0 < h ∧ 0 < k ∧ ∃ v : Fin h × Fin k → ℂ, ∑ i, Complex.normSq (v i) = 1 ∧
    ∃ (M : X → Obs A h) (N : Y → Obs B k), (∀ x, povm (M x)) ∧ (∀ y, povm (N y)) ∧
    s=∑ x, ∑ y, G.prob x y * ∑ a, ∑ b, if G.win x y a b then
      form (fun i j => M x a i.1 j.1 * N y b i.2 j.2) v else 0}

def repGame {X Y A B : Type} (G : Game X Y A B) (n : ℕ) : Game (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) where
  prob x y := ∏ i, G.prob (x i) (y i)
  win x y a b := decide (∀ i, G.win (x i) (y i) (a i) (b i) = true)

def tcs5077 : Prop := ∀ x y a b : ℕ, 0<x → 0<y → 0<a → 0<b → ∀ G : Game (Fin x) (Fin y) (Fin a) (Fin b),
  (∀ i j, 0 ≤ G.prob i j) → ∑ i, ∑ j, G.prob i j = 1 → gameVal G < 1 → ∃ c : ℝ, 0<c ∧
  ∀ n : ℕ, 1 ≤ n → gameVal (repGame G n) ≤ Real.exp (-c*n)
end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Channels.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical
abbrev CMat (α β : Type) := Matrix α β ℂ
/-- Unnormalized Choi matrix entries on matrix units. -/
abbrev Channel (α β : Type) := QM (α × β)
def cptp {α β : Type} [Fintype α] [Fintype β] (J : Channel α β) := psd J ∧
  ∀ i j, ∑ b, J (i,b) (j,b) = if i=j then 1 else 0

def channelPower {α β : Type} (J : Channel α β) (n : ℕ) : Channel (Fin n → α) (Fin n → β) :=
  fun (x,u) (y,v) => ∏ i, J (x i,u i) (y i,v i)
def composeCh {α β γ : Type} [Fintype β] (K : Channel β γ) (J : Channel α β) : Channel α γ :=
  fun (i,u) (j,v) => ∑ a, ∑ b, J (i,a) (j,b) * K (a,u) (b,v)
def entFid {k} (G : Channel (Cube k) (Cube k)) : ℝ := (∑ a, ∑ b, G (a,a) (b,b)).re / (4:ℝ)^k

def capacity {α β : Type} [Fintype α] [Fintype β] (J : Channel α β) :=
  sSup {R : ℝ | 0≤R ∧ ∃ k : ℕ → ℕ, ∃ (E : (n : ℕ) → Channel (Cube (k n)) (Fin n → α))
    (D : (n : ℕ) → Channel (Fin n → β) (Cube (k n))), (∀ n ≥ 1, cptp (E n) ∧ cptp (D n)) ∧
    (∀ e : ℝ, e>0 → ∃ N : ℕ, ∀ n ≥ N, |entFid (composeCh (D n) (composeCh (channelPower J n) (E n)))-1| ≤ e) ∧
    ∀ e : ℝ, e>0 → ∃ N : ℕ, ∀ n ≥ N, R-e ≤ (k n : ℝ)/n}

def pauli (i : Fin 4) (x y : Bool) : ℂ :=
  if i.val=0 then (if x=y then 1 else 0) else if i.val=1 then (if x≠y then 1 else 0) else
  if i.val=2 then (if x=y then 0 else if x then Complex.I else -Complex.I) else (if x≠y then 0 else if x then -1 else 1)
def pauliM {n} (p : Fin n → Fin 4) (k : Fin 4) : QM (Cube n) :=
  fun x y => Complex.I^k.val*(∏ i, pauli (p i) (x i) (y i))
abbrev CheckP (n : ℕ) := Bool × (Fin n → Fin 4)
def checkOp {n} (z : CheckP n) : QM (Cube n) := (if z.1 then (-1:ℂ) else 1) • pauliM z.2 0
/-- The common +1 eigenspace of the actual signed checks. -/
def stabilizerSpace {n m} (checks : Fin m → CheckP n) : Submodule ℂ (Cube n → ℂ) :=
  ⨅ j, LinearMap.ker ((checkOp (checks j)).mulVecLin - LinearMap.id)

def depol (q : ℝ) : Channel Bool Bool := fun (i,u) (j,v) =>
  ∑ a : Fin 4, ((if a.val=0 then 1-q else q/3 : ℝ) : ℂ) * pauli a u i * star (pauli a v j)
def tcs6519 (guess : ℝ → ℝ) : Prop := ∀ q, 0≤q → q≤1 → |guess q - capacity (depol q)| ≤ 1/100

def TM.code (M : TM) : Word :=
  let a := M.symbols+3; let b := M.tapes+1
  let row := fun q k =>
    let read := fun (j : Fin b) => (⟨(k / a^j.val)%a, Nat.mod_lt _ (by dsimp [a]; omega)⟩ : Fin (M.symbols+3))
    match M.table q read false with
    | .halt => [false]
    | .step h w move out => [true] ++ encNat h.val ++ vector (fun x : Fin (M.symbols+3) => encNat x.val) w ++
        vector (fun x : Move => encNat (match x with | .left => 0 | .stay => 1 | .right => 2)) move ++
        (match out with | none => [false] | some v => [true,v])
  encNat M.states ++ encNat M.symbols ++ encNat M.tapes ++ (List.finRange (M.states+1)).flatMap (fun q => (List.range (a^b)).flatMap (row q))

def encGaussianMatrix {a b : ℕ} (A : (Fin a × Fin b) → (Fin a × Fin b) → ℚ × ℚ) :=
  vector (fun u => vector (fun v => vector (fun w => vector (fun (x,y) => encRat x ++ encRat y) (fun z => A (u,v) (w,z))) id) id) id

def tcs6520 : Prop := ∃ solver : TM, ∀ a b : ℕ, 0<a → 0<b → ∀ P : TM, ∀ J : Channel (Fin a) (Fin b),
  cptp J → (∀ m ≥ 1, ∃ t : ℕ, ∃ A : (Fin a × Fin b) → (Fin a × Fin b) → ℚ × ℚ,
    det P (encNat m) t=some (encGaussianMatrix A) ∧ ∀ i j, |(A i j).1-(J i j).re| ≤ (1/2:ℝ)^m ∧ |(A i j).2-(J i j).im| ≤ (1/2:ℝ)^m) →
  ∀ ε : ℚ, 0<ε → ∃ t : ℕ, ∃ r : ℚ, det solver (tuple [encNat a,encNat b,P.code,encRat ε]) t=some (encRat r) ∧ |(r:ℝ)-capacity J| ≤ ε

def entropy {α : Type} [Fintype α] (A : QM α) : ℝ := sInf {s : ℝ | ∃ (U : QM α) (l : α → ℝ),
  (∀ i j, ∑ t, star (U t i)*U t j = if i=j then 1 else 0) ∧ (∀ i, 0 ≤ l i) ∧
  (∀ i j, A i j=∑ t, U i t*(l t:ℂ)*star (U j t)) ∧ s= -∑ i, l i*logtwo (l i)}
abbrev BasisOn {n} (d : Fin n → ℕ) (S : Finset (Fin n)) := (i : S) → Fin (d i.val)
def assemble {n d S} (x : @BasisOn n d S) (y : BasisOn d Sᶜ) (i : Fin n) : Fin (d i) :=
  if hi : i∈S then x ⟨i,hi⟩ else y ⟨i, Finset.mem_compl.mpr hi⟩
def marginal {n} {d : Fin n → ℕ} (ρ : QM ((i : Fin n) → Fin (d i))) (S : Finset (Fin n)) : QM (BasisOn d S) :=
  fun u v => ∑ z : BasisOn d Sᶜ, ρ (assemble u z) (assemble v z)

def tcs4615 : Prop := ∃ n : ℕ, n≥4 ∧ ∃ c v : Finset (Fin n) → ℝ, v ∅=0 ∧ c ∅=0 ∧ (∀ S, 0≤v S) ∧
  (∀ A B, v (A∩B)+v (A∪B) ≤ v A+v B ∧ v (A\B)+v (B\A) ≤ v A+v B) ∧
  (∑ S, c S*v S)<0 ∧ ∀ d : Fin n → ℕ, (∀ i, d i>0) → ∀ ρ, state ρ → 0 ≤ ∑ S, c S*entropy (@marginal n d ρ S)
end
end Atlas500.B
end


/-- The TCS-0036 predicate from this collection of definitions. -/
noncomputable def TCS500_B_Quantum := @Atlas500.B.tcs0036


