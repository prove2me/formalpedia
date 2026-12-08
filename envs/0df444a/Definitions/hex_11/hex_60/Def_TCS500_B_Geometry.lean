-- Prove2me | Definitions.hex_11.hex_60.Def_TCS500_B_Geometry
-- name    : TCS500_B_Geometry
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:19.475323+00:00
-- url     : https://prove2.me/theorems/11604463-158e-5a0c-9d8e-aed6ddc23453
-- title:
--   TCS500 · Optimization, geometry and real computation
-- statement:
--   Defines optimization and geometric objects, simplicial complexes, real programs and arithmetic circuits.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0318, TCS-0377, TCS-0398, TCS-0403, TCS-0408, TCS-6199, TCS-6483, TCS-6524, TCS-6525, TCS-6526, TCS-6529, TCS-6573, TCS-6578, TCS-6579, TCS-7231, TCS-7242, TCS-7264, TCS-7292, TCS-7297, TCS-7298, TCS-7377, TCS-7438, TCS-7439.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ArithmeticMachine.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Optimization.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Geometry.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Complexes.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/RealPrograms.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ArithmeticCircuits.lean

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.RingTheory.Algebraic.Basic

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/ArithmeticMachine.lean -/
section
/-! Instruction-level arithmetic machines. An index is never obtained by converting a
real to an integer. Integer arithmetic, memory, branching and output each take a step.
Bounds on word width are computed from elapsed steps, not a declared future clock. -/
namespace Atlas500.B.ArithmeticMachine
noncomputable section
open Classical

inductive Constants | rational | algebraic | real
inductive Addresses
  | tape
  | addOnly
  | ordinary
  | sized (factor : ℕ) (growsWithTime : Bool) (bitOperations : Bool)

structure Model where
  constants : Constants
  addresses : Addresses
  sqrt : Bool
  random : Bool

inductive Arithmetic | add | sub | mul | div
inductive BitOp | and | or | xor | not | left | right
inductive Instruction
  | halt
  | literal (dst : ℕ) (value : ℝ)
  | copy (dst src : ℕ)
  | realOp (op : Arithmetic) (dst a b : ℕ)
  | sqrt (dst src : ℕ)
  | realLt (a b yes no : ℕ)
  | coin (dst : ℕ)
  | indexLiteral (dst : ℕ) (value : ℤ)
  | indexOp (op : Arithmetic) (dst a b : ℕ)
  | indexMod (dst a b : ℕ)
  | indexBit (op : BitOp) (dst a b : ℕ)
  | indexLt (a b yes no : ℕ)
  | toReal (dst src : ℕ)
  | input (dst address : ℕ)
  | indexLoad (dst address : ℕ) | indexStore (address src : ℕ)
  | load (dst address : ℕ) | store (address src : ℕ)
  | tapeLoad (dst tape : ℕ) | tapeStore (tape src : ℕ)
  | move (tape : ℕ) (direction : Move)
  | sample
  | sampleToTape (tape : ℕ)
  | sampleCoordinate (dst address : ℕ)
  | jump (label : ℕ)
  | emit (src : ℕ)

structure State where
  pc : ℕ := 0
  real : ℕ → ℝ := fun _ => 0
  index : ℕ → ℤ := fun _ => 0
  reals : ℕ → ℝ := fun _ => 0
  indices : ℕ → ℤ := fun _ => 0
  heads : ℕ → ℤ := fun _ => 0
  tapes : ℕ → ℤ → ℝ := fun _ _ => 0
  reversed : List ℝ := []
  samples : ℕ := 0
  observation : List ℝ := []
  busy : ℕ := 0

def width (a : Addresses) (n elapsed : ℕ) : Option ℕ := match a with
  | .sized c useTime _ => some (c * ((n + (if useTime then elapsed else 0) + 2).log2 + 1))
  | _ => none

def admissible : Constants → ℝ → Prop
  | .rational, x => ∃ q : ℚ, x = (q : ℝ)
  | .algebraic, x => IsAlgebraic ℚ x
  | .real, _ => True

def bit (op : BitOp) (w : ℕ) (a b : ℤ) : ℤ :=
  let modulus := (2 : ℕ)^w
  let x := (a % (modulus : ℤ)).toNat
  let y := (b % (modulus : ℤ)).toNat
  match op with
  | .and => x &&& y | .or => x ||| y | .xor => x ^^^ y
  | .not => modulus - 1 - x
  | .left => if y < w then (x <<< y) % modulus else 0
  | .right => x >>> (min y w)

def run (model : Model) (program : List Instruction) (input : List ℝ) (n : ℕ)
    (coins : ℕ → Bool) (examples : Option (ℕ → Option (List ℝ))) : ℕ → ℕ → State → Option (List ℝ)
  | 0, _, _ => none
  | fuel+1, elapsed, s => do
    let go := run model program input n coins examples fuel (elapsed+1)
    if s.busy > 0 then return ←go {s with busy := s.busy-1}
    let next := {s with pc := s.pc+1}
    let put := fun i x => go {next with real := Function.update s.real i x}
    let isRAM := match model.addresses with | .tape => false | _ => true
    let full := match model.addresses with | .tape | .addOnly => false | _ => true
    let putI := fun (i : ℕ) (v : ℤ) => do
      guard isRAM
      if let some w := width model.addresses n (elapsed+1) then guard (v.natAbs < 2^w)
      go {next with index := Function.update s.index i v}
    let addr := fun i => if 0 ≤ s.index i then some (s.index i).toNat else none
    let rw := fun r v => Function.update (s.tapes r) (s.heads r) v
    match ←program[s.pc]? with
    | .halt => some s.reversed.reverse
    | .literal i x => if admissible model.constants x then put i x else none
    | .copy i j => put i (s.real j)
    | .realOp op i a b => match op with
      | .add => put i (s.real a+s.real b) | .sub => put i (s.real a-s.real b)
      | .mul => put i (s.real a*s.real b)
      | .div => if s.real b ≠ 0 then put i (s.real a/s.real b) else none
    | .sqrt i j => if model.sqrt && decide (0 ≤ s.real j) then put i (Real.sqrt (s.real j)) else none
    | .realLt a b y z => go {s with pc := if s.real a < s.real b then y else z}
    | .coin i => if model.random then put i (if coins elapsed then 1 else 0) else none
    | .indexLiteral i k => putI i k
    | .indexOp op i a b => match op with
      | .add => putI i (s.index a+s.index b) | .sub => putI i (s.index a-s.index b)
      | .mul => if full then putI i (s.index a*s.index b) else none
      | .div => if full && decide (s.index b ≠ 0) then putI i (s.index a/s.index b) else none
    | .indexMod i a b => if full && decide (s.index b ≠ 0) then putI i (s.index a % s.index b) else none
    | .indexBit op i a b =>
      let .sized _ _ true := model.addresses | none
      let some w := width model.addresses n (elapsed+1) | none
      putI i (bit op w (s.index a) (s.index b))
    | .indexLt a b y z => if isRAM then go {s with pc := if s.index a < s.index b then y else z} else none
    | .toReal i j => if full then put i (s.index j) else none
    | .input i a => guard isRAM; put i (←input[←addr a]?)
    | .indexLoad i a => putI i (s.indices (←addr a))
    | .indexStore a i => guard isRAM; go {next with indices := Function.update s.indices (←addr a) (s.index i)}
    | .load i a => guard isRAM; put i (s.reals (←addr a))
    | .store a i => guard isRAM; go {next with reals := Function.update s.reals (←addr a) (s.real i)}
    | .tapeLoad i r => guard (!isRAM); put i (s.tapes r (s.heads r))
    | .tapeStore r i => guard (!isRAM); go {next with tapes := Function.update s.tapes r (rw r (s.real i))}
    | .move r dir =>
      guard (!isRAM)
      let p := s.heads r
      let p' := match dir with | .left => p-1 | .stay => p | .right => p+1
      go {next with heads := Function.update s.heads r p'}
    | .sample =>
      let stream ←examples
      let row ←stream s.samples
      go {next with samples := s.samples+1, observation := row, busy := row.length-1}
    | .sampleToTape tape =>
      guard (!isRAM)
      let stream ←examples
      let row ←stream s.samples
      let start := s.heads tape
      let updated := fun i : ℤ => if start ≤ i then row[(i-start).toNat]?.getD (s.tapes tape i) else s.tapes tape i
      go {next with samples := s.samples+1, busy := row.length-1, tapes := Function.update s.tapes tape updated}
    | .sampleCoordinate i a => guard isRAM; put i (←s.observation[←addr a]?)
    | .jump pc => go {s with pc := pc}
    | .emit i => go {next with reversed := s.real i :: s.reversed}

def compute (model : Model) (P : List Instruction) (n : ℕ) (x : List ℝ) (t : ℕ) (r : ℕ → Bool)
    (examples : Option (ℕ → Option (List ℝ)) := none) :=
  if ∀ i z, Instruction.literal i z ∈ P → admissible model.constants z then
    run model P x n r examples t 0 {index := fun j => if j = 0 then n else 0, tapes := fun tape i =>
    if tape = 0 ∧ 0 ≤ i then x[i.toNat]?.getD 0 else 0}
  else none

def deterministic (model : Model) (P : List Instruction) (n : ℕ) (x : List ℝ) (t : ℕ) :=
  compute {model with random := false} P n x t (fun _ => false)

end
end Atlas500.B.ArithmeticMachine
end


/- Source: Atlas500/GroupB/Optimization.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Entries (m n : ℕ) (α : Type) := Fin m → Fin n → α
def dot {n} (x y : Vec n) := ∑ i, x i * y i
def lengthE {n} (x : Vec n) := Real.sqrt (dot x x)
def distanceE {n} (x y : Vec n) := lengthE (x-y)
def matWord {m n α} (enc : α → Word) (A : Entries m n α) := encNat m ++ encNat n ++ vector (vector enc) A
structure Fraction where
  num : ℤ
  den : ℕ
  deriving DecidableEq
def Fraction.val (r : Fraction) : ℚ := r.num / ((r.den+1 : ℕ) : ℚ)
def Fraction.encode (r : Fraction) := encInt r.num ++ encNat (r.den+1)
def tcs7264 : Prop := ∃ (M : TM) (C c : ℕ), C ≥ 1 ∧ c ≥ 1 ∧ ∀ (m n : ℕ)
  (Q : Entries m n Fraction) (b : Fin m → Fraction),
  let w := matWord Fraction.encode Q ++ vector Fraction.encode b
  ∃ bit : Bool, det M w (2^(C*n)*(w.length+1)^c) = some [bit] ∧
    (bit = true ↔ ∃ x : Fin n → ℤ, ∀ i, ∑ j, (Q i j).val * (x j : ℚ) ≤ (b i).val)

def tcs7231 : Prop := ∃ (M : TM) (B k : ℕ), B ≥ 1 ∧ k ≥ 1 ∧ ∀ n ≥ 1,
  ∀ (A : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ),
    let input := encNat n ++ vector (vector encRat) A ++ vector encRat q
    ∃ out, det M input (polyBound B k input.length) = some out ∧
      ((∀ S : Finset (Fin n), S.Nonempty → 0 < (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).det) →
        ∃ z w : Fin n → ℚ, out = vector encRat z ++ vector encRat w ∧
          ∀ i, w i = (∑ j, A i j*z j) + q i ∧ 0 ≤ z i ∧ 0 ≤ w i ∧ z i*w i = 0)

def tcs7438 : Prop := ∀ Δ : ℕ, Δ ≥ 1 → ∃ (M : TM) (B k : ℕ), ∀ m n
  (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℤ),
  (∀ r, ∀ (row : Fin r ↪ Fin m) (col : Fin r ↪ Fin n), |(A.submatrix row col).det| ≤ (Δ : ℤ)) →
  let input := matWord encInt A ++ vector encInt b ++ vector encInt c
  let feasible := fun (x : Fin n → ℤ) => ∀ i, ∑ j, A i j*x j ≤ b i
  let cost := fun (x : Fin n → ℤ) => ∑ j, c j*x j
  ∃ out, det M input (polyBound B k input.length) = some out ∧
    ((out = [false] ∧ ¬∃ x, feasible x) ∨ (out = [true,false] ∧ ∀ K : ℤ, ∃ x, feasible x ∧ cost x < K) ∨
      ∃ x, out = [true,true] ++ vector encInt x ++ encInt (cost x) ∧ feasible x ∧ ∀ y, feasible y → cost x ≤ cost y)

def tcs7439 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 1, ∀ K : Set (Vec n), IsCompact K → Convex ℝ K →
  (interior K).Nonempty → (∀ z : Fin n → ℤ, (fun i => (z i : ℝ)) ∉ interior K) →
  sInf {w : ℝ | ∃ z : Fin n → ℤ, z ≠ 0 ∧ let h := fun x => dot (fun i => (z i : ℝ)) x
    w = sSup (h '' K) - sInf (h '' K)} ≤ C*n

def cNorm {n} (x : Fin n → ℂ) := Real.sqrt (∑ i, Complex.normSq (x i))
def applyMatrix {n} (A : Entries n n ℂ) (x : Fin n → ℂ) (i : Fin n) := ∑ j, A i j*x j
def tcs6579 : Prop := ∀ n ≥ 1, ∀ (A : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (p : Fin (m+1) → ℂ),
  let B : Matrix (Fin n) (Fin n) ℂ := ∑ j, p j • A^j.val
  ∀ x : Fin n → ℂ, cNorm x = 1 → ∃ y : Fin n → ℂ, cNorm y = 1 ∧
    cNorm (applyMatrix B x) ≤ 2*‖∑ j, p j*(∑ i, (star (y i))*(applyMatrix A y i))^j.val‖

def submodular {n} (f : Finset (Fin n) → ℝ) := ∀ A B, f (A∪B) + f (A∩B) ≤ f A + f B
def tcs6483 : Prop := ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ,
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω), μ Set.univ=1 →
  ∀ trees : Ω → Tree (Finset (Fin n)) ℝ (Finset (Fin n)) t,
  (∀ f, submodular f →
    let success := {r | ∀ S, f (answer f (trees r)) ≤ f S}
    MeasurableSet success ∧ μ.real success ≥ 2/3) → (t:ℝ) > C*n

def tcs7298 : Prop := ∃ (M : TM) (b k : ℕ) (C : ℝ), C ≥ 1 ∧ ∀ m n r,
  1 ≤ m → 1 ≤ n → r ≤ min m n → ∀ raw : Entries m n Fraction,
    let A := fun i j => (raw i j).val
    let w := encNat m ++ encNat n ++ encNat r ++ vector (vector Fraction.encode) raw
    let factors := fun (U : Entries m r ℚ) (V : Entries r n ℚ) => vector (vector encRat) U ++ vector (vector encRat) V
    (∀ coins, ∃ U V, clocked M b k w coins = some (factors U V)) ∧ frac (fun coins =>
      ∃ (U : Entries m r ℚ) (V : Entries r n ℚ), clocked M b k w coins = some (factors U V) ∧
      ∀ (X : Entries m r ℝ) (Y : Entries r n ℝ),
        (∑ i, ∑ j, |(A i j : ℝ) - ∑ h, (U i h : ℝ)*(V h j : ℝ)|) ≤ C*∑ i, ∑ j, |(A i j : ℝ) - ∑ h, X i h*Y h j|) ≥ 2/3
end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Geometry.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical

def noThree {n} (p : Fin n → Vec 2) : Prop := ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
  (p j 0-p i 0)*(p k 1-p i 1) ≠ (p j 1-p i 1)*(p k 0-p i 0)
def kset {n} (p : Fin n → Vec 2) (s : Finset (Fin n)) : Prop := ∃ z : Vec 2, z ≠ 0 ∧ ∃ t : ℝ,
  (∀ i ∈ s, dot z (p i) < t) ∧ (∀ i, i ∉ s → t < dot z (p i))
def tcs0318 (guess : ℝ) : Prop := |guess - sInf {a : ℝ | 0 ≤ a ∧ ∃ C : ℝ, 0 < C ∧
  ∀ (n k : ℕ), n ≥ 2 → 1 ≤ k → 2*k ≤ n → ∀ p : Fin n → Vec 2,
  Function.Injective p → noThree p → (((Finset.univ.filter (fun s : Finset (Fin n) => s.card = k ∧ kset p s)).card : ℕ) : ℝ) ≤ C*n*((k+1:ℕ):ℝ)^a}| ≤ 1/100

def tcs6526 (guess : ℕ → ℝ) : Prop := ∀ d ≥ 2, |guess d - sInf {a : ℝ | 0 ≤ a ∧ ∃ C e₀ : ℝ,
  0 < C ∧ 0 < e₀ ∧ e₀ ≤ 1/2 ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ P : Finset (Vec d), P.Nonempty →
  ∃ N : Finset (Vec d), (N.card:ℝ) ≤ C*e^(-a) ∧ ∀ Q ∈ P.powerset, e*P.card ≤ Q.card →
    ∃ x ∈ N, x ∈ convexHull ℝ (Q : Set (Vec d))}| ≤ 1/100

abbrev L2seq := {x : ℕ → ℝ // Summable (fun i => (x i)^2)}
def dist2s (x y : L2seq) := Real.sqrt (∑' i, (x.val i-y.val i)^2)
def tcs6524 : Prop := ∀ K : ℕ, K ≥ 2 → ∃ N : ℕ, N ≥ 1 ∧ ∃ D : ℝ, D ≥ 1 ∧ ∀ X : Set L2seq,
  (∀ x ∈ X, ∀ r : ℝ, 0 < r → ∃ centers : Finset L2seq, (centers : Set L2seq) ⊆ X ∧ centers.card ≤ K ∧
    ∀ y ∈ X, dist2s x y ≤ r → ∃ z ∈ centers, dist2s z y ≤ r/2) →
  ∃ f : X → Vec N, ∀ x y : X, dist2s x y ≤ distanceE (f x) (f y) ∧ distanceE (f x) (f y) ≤ D*dist2s x y

inductive Edit : Word → Word → Prop where
  | insert (a b : Word) (x : Bool) : Edit (a++b) (a++x::b)
  | erase (a b : Word) (x : Bool) : Edit (a++x::b) (a++b)
  | sub (a b : Word) (x y : Bool) : Edit (a++x::b) (a++y::b)
inductive Steps {α : Type} (edge : α → α → Prop) : ℕ → α → α → Prop where
  | refl (a) : Steps edge 0 a a
  | cons {a b c t} : edge a b → Steps edge t b c → Steps edge (t+1) a c

def editDistance (x y : Word) := sInf {t : ℕ | Steps Edit t x y}
def l₁ {m} (x y : Vec m) := ∑ i, |x i-y i|
def tcs7297 : Prop := ∃ c : ℝ, c > 0 ∧ ∃ N : ℕ, N ≥ 2 ∧ ∀ n ≥ N, ∀ m ≥ 1,
  ∀ f : Cube n → Vec m, ∀ a D : ℝ, 0 < a → 1 ≤ D →
  (∀ x y, let d := editDistance (List.ofFn x) (List.ofFn y)
    a*d ≤ l₁ (f x) (f y) ∧ l₁ (f x) (f y) ≤ D*a*d) → (2:ℝ)^(c*Real.sqrt (logtwo n)) ≤ D

def gridDist {n} (i j : Fin n × Fin n) := Real.sqrt (((i.1.val:ℝ)-j.1.val)^2+((i.2.val:ℝ)-j.2.val)^2)
abbrev GridProb (n : ℕ) := {p : Fin n × Fin n → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
def earth {n} (p q : GridProb n) := sInf {z : ℝ | ∃ T : (Fin n × Fin n) → (Fin n × Fin n) → ℝ,
  (∀ i j, 0 ≤ T i j) ∧ (∀ i, ∑ j, T i j = p.val i) ∧ (∀ j, ∑ i, T i j = q.val j) ∧ z = ∑ i, ∑ j, T i j * gridDist i j}
abbrev L1seq := {x : ℕ → ℝ // Summable (fun i => |x i|)}
def tcs6529 : Prop := ∃ c : ℝ, c > 0 ∧ ∃ N : ℕ, N ≥ 2 ∧ ∀ n ≥ N, ∀ f : GridProb n → L1seq,
  ∀ a D : ℝ, 0 < a → D ≥ 1 → (∀ p q, let d := ∑' i, |(f p).val i-(f q).val i|
    a*earth p q ≤ d ∧ d ≤ D*a*earth p q) → c*logtwo n ≤ D

def seg {d} (a b x : Vec d) : Prop := ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t) • a + t • b
def drawing {n} (adj : Fin n → Fin n → Prop) (p : Fin n → Vec 2) : Prop := Function.Injective p ∧
  (∀ i j k, adj i j → seg (p i) (p j) (p k) → k=i ∨ k=j) ∧
  ∀ i j k l, adj i j → adj k l → ¬((i=k ∧ j=l) ∨ (i=l ∧ j=k)) → ∀ z,
    seg (p i) (p j) z → seg (p k) (p l) z → ∃ h, (h=i ∨ h=j) ∧ (h=k ∨ h=l) ∧ z=p h
/-- Fáry's straight-line characterization of planarity for finite simple graphs. -/
def tcs0377 : Prop := ∃ C : ℝ, C > 0 ∧ ∀ n : ℕ, n ≥ 1 → ∃ U : Finset (Vec 2), (U.card:ℝ) ≤ C*n ∧
  ∀ E : Fin n → Fin n → Prop, Symmetric E → (∀ i, ¬ E i i) → (∃ p, drawing E p) →
    ∃ p, drawing E p ∧ ∀ i, p i ∈ U

def tcs6573 : Prop := ∃ C : ℝ, C > 0 ∧ ∃ k : ℕ, k ≥ 1 ∧ ∀ d : ℕ, d ≥ 1 → ∀ (n : ℕ) (a : Fin n → Vec d) (b : Fin n → ℝ),
  let P := {x : Vec d | ∀ i, dot (a i) x ≤ b i}
  (interior P).Nonempty → (∀ z : Vec d, (∀ i, dot (a i) z = 0) → z = 0) →
  let vertex := fun x => x ∈ P ∧ ∀ y ∈ P, ∀ z ∈ P, x+x = y+z → x = y
  let edge := fun x y => x ≠ y ∧ vertex x ∧ vertex y ∧ ∃ h : Vec d, ∃ r : ℝ,
    (∀ z ∈ P, dot h z ≤ r) ∧ ∀ z : Vec d, (z ∈ P ∧ dot h z = r) ↔ seg x y z
  ∀ x y, vertex x → vertex y → ∃ t : ℕ, (t : ℝ) ≤ C*(n+d)^k ∧ Steps edge t x y

end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Complexes.lean -/
section
namespace Atlas500.B
noncomputable section
open Classical
abbrev SC := Finset (Finset ℕ)
def faces (facets : List (List ℕ)) : SC := facets.toFinset.biUnion (fun F => F.toFinset.powerset)
def faceCode (facets : List (List ℕ)) := encNat facets.length ++ facets.flatMap (fun F => encNat F.length ++ F.flatMap encNat)
def complexOK (K : SC) := ∅ ∈ K ∧ ∀ A ∈ K, ∀ B ⊆ A, B ∈ K
def link (K : SC) (S : Finset ℕ) := K.filter (fun B => Disjoint B S ∧ B ∪ S ∈ K)
def relabel (K L : SC) := ∃ f : Equiv.Perm ℕ, L=K.image (fun A => A.map f.toEmbedding)
def stellar (K L : SC) := ∃ S ∈ K, S.Nonempty ∧ ∃ v : ℕ, {v} ∉ K ∧ ∀ A,
  A ∈ L ↔ (A ∈ K ∧ ¬S ⊆ A) ∨ ∃ B ∈ link K S, ∃ T ⊂ S, A=insert v (B∪T)
/-- Stellar equivalence is the combinatorial characterization of PL homeomorphism. -/
def pl (K L : SC) := Relation.ReflTransGen (fun A B => relabel A B ∨ stellar A B ∨ stellar B A) K L

def boundarySimplex (d : ℕ) := (Finset.range (d+1)).powerset.erase (Finset.range (d+1))
def closedManifold (d : ℕ) (K : SC) := complexOK K ∧ (∃ A ∈ K, A.card = d+1) ∧
  (∀ A ∈ K, ∃ B ∈ K, A ⊆ B ∧ B.card=d+1) ∧ ∀ v, {v} ∈ K → pl (link K {v}) (boundarySimplex d)
def tcs7242 : Prop := ∃ M : TM, ∀ F : List (List ℕ), closedManifold 4 (faces F) →
  ∃ t b, det M (faceCode F) t=some [b] ∧ (b=true ↔ pl (faces F) (boundarySimplex 5))

def collapse (K L : SC) := ∃ F ∈ K, F.Nonempty ∧ ∃ T ∈ K, F ⊂ T ∧ T.card=F.card+1 ∧
  (∀ U ∈ K, F ⊂ U → U=T) ∧ L=(K.erase F).erase T

def simplePoint (K : SC) := ∃ v : ℕ, Relation.ReflTransGen (fun A B => collapse A B ∨ collapse B A ∨ relabel A B) K ({(∅ : Finset ℕ),{v}} : SC)
def tcs6199 : Prop := ∃ M : TM, ∀ F : List (List ℕ), (∃ A ∈ faces F, A.Nonempty) → (∀ A ∈ faces F, A.card ≤ 3) →
  ∃ t b, det M (faceCode F) t=some [b] ∧ (b=true ↔ simplePoint (faces F))

/-- Standard barycentric vertices. Only the finitely many axes occurring in K are used. -/
def baryVertex (j : ℕ) : ℕ → ℝ := fun k => if j = k then 1 else 0

def hullFace {ι : Type} (v : ι → ℕ → ℝ) (F : Finset ι) : Set (ℕ → ℝ) :=
  convexHull ℝ (v '' (F : Set ι))

/-- Embed a common, finite abstract subdivision into the canonical realization of K.
Every original simplex must be covered by its subdividing simplices. -/
def realizesSubdivision {v : ℕ} (S : Finset (Finset (Fin v))) (K : SC)
    (x : Fin v → ℕ → ℝ) : Prop :=
  Function.Injective x ∧
  (∀ F ∈ S, ∀ c : F → ℝ, (∑ i, c i) = 0 → (∑ i, (c i) • x i) = 0 → ∀ i, c i = 0) ∧
  (∀ F ∈ S, ∀ G ∈ S, hullFace x F ∩ hullFace x G = hullFace x (F ∩ G)) ∧
  (∀ F ∈ S, ∃ T ∈ K, hullFace x F ⊆ hullFace baryVertex T) ∧
  ∀ T ∈ K, ∀ z ∈ hullFace baryVertex T,
    ∃ F ∈ S, z ∈ hullFace x F ∧ hullFace x F ⊆ hullFace baryVertex T

def plSubdivision (K L : SC) := ∃ (v : ℕ) (S : Finset (Finset (Fin v))),
  ∅ ∈ S ∧ (∀ i, {i} ∈ S) ∧ (∀ F ∈ S, ∀ G ⊆ F, G ∈ S) ∧
  (∃ x, realizesSubdivision S K x) ∧ (∃ x, realizesSubdivision S L x)

def tcs7292 : Prop := ∃ (M : TM) (B k : ℕ),
  1 ≤ B ∧ (∀ w, ∃ b : Bool, det M w (polyBound B k w.length)=some [b]) ∧ ∀ (m : ℕ) (F : List (List ℕ)),
  (∀ T ∈ F, T.length = 4 ∧ T.Pairwise (· < ·) ∧ ∀ i ∈ T, 1 ≤ i ∧ i ≤ m) →
  (∀ i ∈ Finset.Icc 1 m, ∃ T ∈ F, i ∈ T) → F.Pairwise (· < ·) →
  4 ≤ m → F ≠ [] → (∀ v ∈ Finset.Icc 1 m, plSubdivision (link (faces F) {v}) (boundarySimplex 3)) → (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m,
    Relation.ReflTransGen (fun a b => {a,b} ∈ faces F) i j) →
  let input := encNat m ++ encNat F.length ++ F.flatten.flatMap encNat
  det M input (polyBound B k input.length)=some [true] ↔ plSubdivision (faces F) (boundarySimplex 4)

abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

def walks {n} (E : Graph n) (w : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ → Prop := fun a b d =>
  ∃ t : ℕ, ∃ p : Fin (t+1) → Fin n, p 0=a ∧ p (Fin.last t)=b ∧
    (∀ i : Fin t, E (p i.castSucc) (p i.succ)=true) ∧ d=∑ i : Fin t, w (p i.castSucc) (p i.succ)
def shortest {n} (E : Graph n) (w : Fin n → Fin n → ℝ) (i j : Fin n) := sInf {d | walks E w i j d}
def graphSimple {n} (E : Graph n) := (∀ i j, E i j = E j i) ∧ ∀ i, E i i=false
def branchMinor {n m} (H : Graph m) (E : Graph n) (sets : Fin m → Finset (Fin n)) : Prop :=
  (∀ i, (sets i).Nonempty ∧ ∀ a ∈ sets i, ∀ b ∈ sets i, Relation.ReflTransGen (fun u v => u∈sets i ∧ v∈sets i ∧ E u v=true) a b) ∧
  (∀ i j, i ≠ j → Disjoint (sets i) (sets j)) ∧ ∀ i j, H i j=true → ∃ a ∈ sets i, ∃ b ∈ sets j, E a b=true

def tcs6525 : Prop := ∀ h : ℕ, ∀ H : Graph h, graphSimple H → ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
  ∀ E : Graph n, graphSimple E → (∀ i j, Relation.ReflTransGen (fun i j => E i j=true) i j) →
  (¬∃ sets, branchMinor H E sets) → ∀ w : Fin n → Fin n → ℝ, (∀ i j, E i j=true → w i j=w j i ∧ 0<w i j) →
  ∃ m : ℕ, 1 ≤ m ∧ ∃ f : Fin n → Vec m, ∀ i j, shortest E w i j ≤ l₁ (f i) (f j) ∧ l₁ (f i) (f j) ≤ C*shortest E w i j

def tcs6527 : Prop := ∃ C : ℝ, 1≤C ∧ ∀ n m : ℕ, 2≤m → ∀ K : Fin m ↪ Fin n, ∀ E : Graph n, graphSimple E →
  (∀ i j, Relation.ReflTransGen (fun i j => E i j=true) i j) → ∀ w : Fin n → Fin n → ℝ, (∀ i j, E i j=true → w i j=w j i ∧ 0≤w i j) →
  ∃ H : Graph m, graphSimple H ∧ (∀ i j, Relation.ReflTransGen (fun i j => H i j=true) i j) ∧
  (∃ sets, branchMinor H E sets ∧ ∀ i, K i ∈ sets i) ∧
  ∃ z : Fin m → Fin m → ℝ, (∀ i j, H i j=true → z i j=z j i ∧ 0≤z i j) ∧
    ∀ i j, shortest E w (K i) (K j) ≤ shortest H z i j ∧ shortest H z i j ≤ C*shortest E w (K i) (K j)
end
end Atlas500.B
end


/- Source: Atlas500/GroupB/RealPrograms.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical
inductive Arith | plus | minus | times | divide
inductive ROp where
  | halt
  | literal (dst : ℕ) (v : ℝ)
  | intLit (dst v : ℕ)
  | bin (dst l r : ℕ) (op : Arith)
  | sqrt (dst src : ℕ)
  | iadd (dst a b : ℕ)
  | isub (dst a b : ℕ)
  | imul (dst a b : ℕ)
  | intoReal (dst src : ℕ)
  | load (dst addr : ℕ)
  | store (addr src : ℕ)
  | readInput (dst addr : ℕ)
  | branch (l r yes no : ℕ)
  | ibranch (l r yes no : ℕ)
  | emit (src : ℕ)
  | coin (dst : ℕ)
  | jump (pc : ℕ)
structure RState where
  limit : ℕ := 0
  pc : ℕ := 0
  ints : ℕ → ℕ := fun _ => 0
  regs : ℕ → ℝ := fun _ => 0
  mem : ℕ → ℝ := fun _ => 0
  output : List ℝ := []

def rrun (prog : List ROp) (input : List ℝ) : ℕ → (ℕ→Bool) → RState → Option (List ℝ)
  | 0, _, _ => none
  | t+1, rand, s =>
    let next := {s with pc := s.pc+1}
    let cont := rrun prog input t (fun j => rand (j+1))
    let wr := fun i x => cont {next with regs:=Function.update s.regs i x}
    let wi := fun i x => if x ≤ s.limit then cont {next with ints:=Function.update s.ints i x} else none
    match prog[s.pc]? with
    | none => none | some .halt => some s.output.reverse
    | some (.literal d x) => wr d x | some (.intLit d n) => wi d n
    | some (.bin d a b op) => match op with
      | .plus => wr d (s.regs a+s.regs b) | .minus => wr d (s.regs a-s.regs b)
      | .times => wr d (s.regs a*s.regs b) | .divide => if s.regs b=0 then none else wr d (s.regs a/s.regs b)
    | some (.sqrt d a) => if s.regs a<0 then none else wr d (Real.sqrt (s.regs a))
    | some (.iadd d a b) => wi d (s.ints a+s.ints b) | some (.isub d a b) => wi d (s.ints a-s.ints b)
    | some (.imul d a b) => wi d (s.ints a*s.ints b) | some (.intoReal d a) => wr d (s.ints a)
    | some (.load d a) => wr d (s.mem (s.ints a)) | some (.store a d) => cont {next with mem:=Function.update s.mem (s.ints a) (s.regs d)}
    | some (.readInput d a) => wr d (input[s.ints a]?.getD 0)
    | some (.branch a b i j) => cont {s with pc:=if s.regs a < s.regs b then i else j}
    | some (.ibranch a b i j) => cont {s with pc:=if s.ints a < s.ints b then i else j}
    | some (.emit d) => cont {next with output:=s.regs d::s.output}
    | some (.coin d) => wi d (if rand 0 then 1 else 0) | some (.jump pc) => cont {s with pc:=pc}

def ratProg (P : List ROp) := ∀ i x, ROp.literal i x ∈ P → ∃ q : ℚ, x=(q:ℝ)
def noSqrt (P : List ROp) := ∀ i j, ROp.sqrt i j ∉ P
def realDet (P : List ROp) (input : List ℝ) (t : ℕ) := rrun P input t (fun _=>false) {limit := (input.length+t+2)^3}
def rlist {d n} (x : Fin n → Vec d) := (List.ofFn (fun i => List.ofFn (x i))).flatten
def energy {n} (p : Fin n → Vec 3) := -∑ i, ∑ j, if i=j then 0 else Real.log (distanceE (p i) (p j))
def spherePts {n} (p : Fin n → Vec 3) := Function.Injective p ∧ ∀ i, lengthE (p i) = 1

def tcs6578 : Prop := ∃ (P : List ArithmeticMachine.Instruction) (C : ℝ) (K k : ℕ), C>0 ∧ K ≥ 1 ∧ k ≥ 1 ∧ ∀ n ≥ 2,
  ∃ x : Fin n → Vec 3, spherePts x ∧ ArithmeticMachine.deterministic ⟨.real, .tape, false, false⟩ P n [(n:ℝ)] (K*n^k) = some (rlist x) ∧
  ∀ y : Fin n → Vec 3, spherePts y → energy x ≤ energy y+C*Real.log n

abbrev GraphEdges (n : ℕ) := Finset (Fin n × Fin n)
def spanning {n} (edges : GraphEdges n) := edges.card+1=n ∧ (∀ e ∈ edges, e.1 < e.2) ∧
  ∀ i j, Relation.ReflTransGen (fun a b => (a,b)∈edges ∨ (b,a)∈edges) i j
def edgeCost {n d} (p : Fin n → Vec d) (E : GraphEdges n) := ∑ e ∈ E, distanceE (p e.1) (p e.2)
def edgeOutput {n} (l : List (Fin n × Fin n)) : List ℝ := l.flatMap (fun (a,b) => [(a.val:ℝ),(b.val:ℝ)])
def matchEdges {n} (edges : GraphEdges n) := (∀ e ∈ edges, e.1 < e.2) ∧
  ∀ i, (edges.filter (fun p => i=p.1 ∨ i=p.2)).card=1

def tcs0403 : Prop := ∀ d : ℕ, d ≥ 3 → ∃ (P : List ArithmeticMachine.Instruction) (C : ℝ) (a w : ℕ), 0 < w ∧ C>0 ∧ a ≥ 1 ∧
  ∀ n : ℕ, n ≥ 2 → ∀ p : Fin n → Vec d, Function.Injective p → ∃ l : List (Fin n × Fin n), l.Nodup ∧
    spanning l.toFinset ∧ (∀ T, spanning T → edgeCost p l.toFinset ≤ edgeCost p T) ∧
    ArithmeticMachine.deterministic ⟨.rational, .sized w true false, true, false⟩ P n ((n:ℝ)::rlist p) ⌊C*n*(logtwo (n+2))^a⌋₊ = some (edgeOutput l)

def tcs0408 : Prop := ∃ (P : List ArithmeticMachine.Instruction) (C : ℝ) (a w : ℕ), 0 < w ∧ C>0 ∧ a ≥ 1 ∧ ∀ n : ℕ, n ≥ 1 →
  ∀ p : Fin (2*n) → Vec 2, Function.Injective p → ∃ l : List (Fin (2*n) × Fin (2*n)), l.Nodup ∧
    matchEdges l.toFinset ∧ (∀ S, matchEdges S → edgeCost p l.toFinset ≤ edgeCost p S) ∧
    ArithmeticMachine.deterministic ⟨.rational, .sized w true false, true, false⟩ P n ((n:ℝ)::rlist p) ⌊C*n*(logtwo (n+2))^a⌋₊ = some (edgeOutput l)

def permCost {n d} (r b : Fin n → Vec d) (σ : Equiv.Perm (Fin n)) := ∑ i, distanceE (r i) (b (σ i))
def tcs7377 : Prop := ∃ (P : List ArithmeticMachine.Instruction) (D C : ℝ), 0 < D ∧ C>0 ∧ ∀ n : ℕ, n ≥ 1 →
  ∀ r b : Fin n → Vec 2, let t := ⌊C*(n:ℝ)^(2-D)⌋₊
    let result := fun (coins : Cube t) => ArithmeticMachine.compute ⟨.rational, .ordinary, true, true⟩ P n ([(n:ℝ)]++rlist r++rlist b) t (fun j => atD coins j)
    (∀ coins, (result coins).isSome) ∧ frac (fun coins => ∃ σ : Equiv.Perm (Fin n),
      result coins=some (List.ofFn (fun i => ((σ i).val:ℝ))) ∧ ∀ τ, permCost r b σ ≤ permCost r b τ) ≥ 2/3
where atD {n : ℕ} (f : Cube n) (j : ℕ) : Bool := if h : j<n then f ⟨j,h⟩ else false

def tcs0398 : Prop := ∃ (M : TM) (C k : ℕ), ∀ n : ℕ, 3 ≤ n → ∀ p : Fin n → Fin 2 → ℚ,
  Function.Injective p → let w := matWord encRat p
    let len := fun σ : Equiv.Perm (Fin n) => ∑ i : Fin n, distanceE (fun j => (p (σ i) j : ℝ))
        (fun j => (p (σ ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) j : ℝ))
    ∃ σ : Equiv.Perm (Fin n), det M w (polyBound C k w.length) = some (vector (fun j : Fin n => encNat j.val) σ) ∧ ∀ τ, len τ ≤ len σ

end
end Atlas500.B
end


/- Source: Atlas500/GroupB/ArithmeticCircuits.lean -/
section
namespace Atlas500.B.Extended
open Atlas500.B
noncomputable section
open Classical
/-- An arithmetic-and-comparison circuit with guarded division and data-dependent
constants. Reuse of any earlier wire is permitted. -/
inductive TestGate where
 | literal (c : ℝ) | arith (op : Arith) (a b : ℕ) | chooseLT (a b u v : ℕ)
def TestGate.code : TestGate → List ℝ
 | .literal x => [0,x]
 | .arith q a b => [(match q with | .plus => 1 | .minus => 2 | .times => 3 | .divide => 4),a,b]
 | .chooseLT a b u v => [5,a,b,u,v]
def TestGate.refs : TestGate → List ℕ | .literal _ => [] | .arith _ i j => [i,j] | .chooseLT i j u v => [i,j,u,v]
def TestGate.eval (v : ℕ → ℝ) : TestGate → ℝ
 | .literal c => c
 | .arith q a b => match q with | .plus => v a+v b | .minus => v a-v b | .times => v a*v b | .divide => if v b=0 then 0 else v a/v b
 | .chooseLT a b u w => if v a<v b then v u else v w
def testCode (g : List TestGate) (o : ℕ) := [(g.length:ℝ),o]++g.flatMap TestGate.code
def testOK (n : ℕ) (g : List TestGate) (o : ℕ) := o<n+g.length ∧ ∀ i : Fin g.length, ∀ j∈g[i].refs, j<n+i.val
def evalTest {n} (g : List TestGate) (o : ℕ) (x : Vec n) :=
  let vs := g.foldl (fun l h => l++[h.eval (fun j => l[j]?.getD 0)]) (List.ofFn x)
  decide (0≤vs[o]?.getD 0)
end
end Atlas500.B.Extended
end


/-- The TCS-7264 predicate from this collection of definitions. -/
noncomputable def TCS500_B_Geometry := @Atlas500.B.tcs7264


