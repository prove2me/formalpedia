-- Prove2me | Definitions.hex_72.hex_be.Def_TCS500_D_Foundations
-- name    : TCS500_D_Foundations
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:41:09.99761+00:00
-- url     : https://prove2.me/theorems/72be671e-4fff-5e4a-9096-80a1323f6ab0
-- title:
--   TCS500 · Binary algorithms, arithmetic circuits and codes
-- statement:
--   Defines computation on finite bit strings, arithmetic and Boolean circuits, finite codes and their decoding requirements.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0005, TCS-0007, TCS-0055, TCS-1010, TCS-1020, TCS-4524, TCS-4968, TCS-6571, TCS-6611, TCS-6613, TCS-6615, TCS-6617, TCS-6618, TCS-6620, TCS-6623, TCS-6641, TCS-6666, TCS-6888, TCS-6895, TCS-7113, TCS-7174, TCS-7224, TCS-7262, TCS-7265, TCS-7267, TCS-7384.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/BitMachine.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Arithmetic.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Codes.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Circuits.lean

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.LiminfLimsup

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupD/BitMachine.lean -/
section
/-! A finite multitape bit transducer with one read-only input and semi-infinite tapes. Each transition reads one cell per tape,
consumes one independent coin (ignored in a deterministic program), writes and moves
at most one cell per tape, and may append one output bit. Programs may reject. -/
namespace TCS500.Full.D
abbrev Bits := List Bool

def binWidth (w n : Nat) : Bits := (List.range w).reverse.map n.testBit
def bin (n : Nat) : Bits := binWidth (n.log2+1) n
def code (n : Nat) : Bits := List.replicate ((n+1).log2+1) true ++ [false] ++ bin (n+1)
def signed (a : Int) : Bits := decide (a < 0) :: code a.natAbs
def seqCode {α : Type} (enc : α → Bits) (x : List α) := code x.length ++ x.flatMap enc
def ratCode (q : ℚ) : Bits := signed q.num ++ code q.den

def allFin {n : Nat} {α : Type} (f : Fin n → α) : List α := List.ofFn f

inductive Step (Q Γ I : Type) where
  | stop (accept : Bool)
  | move (next : Q) (write : I → Γ) (dir : I → Fin 3) (emit : Option Bool)

structure Machine where
  q : Nat
  g : Nat
  tapes : Nat
  transition : Fin (q+1) → (Fin (tapes+1) → Fin (g+3)) → Bool →
    Step (Fin (q+1)) (Fin (g+3)) (Fin (tapes+1))

structure Config (m : Machine) where
  state : Fin (m.q+1)
  head : Fin (m.tapes+1) → Int
  tape : Fin (m.tapes+1) → Int → Fin (m.g+3)
  outRev : Bits

def initial (m : Machine) (x : Bits) : Config m :=
  ⟨0, fun _ => 0, fun i p => if i = 0 ∧ 0 ≤ p then
    match x[p.toNat]? with | some true => 2 | some false => 1 | none => 0 else 0, []⟩

def run (m : Machine) : (t : Nat) → (Fin t → Bool) → Config m → Option (Bool × Bits)
  | 0, _, _ => none
  | t+1, r, c => match m.transition c.state (fun i => c.tape i (c.head i)) (r 0) with
    | .stop b => some (b,c.outRev.reverse)
    | .move q w d o => run m t (fun i => r i.succ) {
        state := q
        head := fun i => max 0 (c.head i + ((d i).val : Int) - 1)
        tape := fun i p => if i ≠ 0 ∧ p = c.head i then w i else c.tape i p
        outRev := match o with | none => c.outRev | some v => v :: c.outRev }

def detRun (m : Machine) (x : Bits) (t : Nat) := run m t (fun _ => false) (initial m x)
def decTime (L : Bits → Prop) (T : Nat → Nat) := ∃ m : Machine, ∀ x,
  ∃ b y, detRun m x (T x.length) = some (b,y) ∧ (b = true ↔ L x)
def inP (L : Bits → Prop) := ∃ C k : Nat, decTime L (fun n => C*(n+1)^k)
def decidableTM (L : Bits → Prop) := ∃ m : Machine, ∀ x, ∃ t b y,
  detRun m x t = some (b,y) ∧ (b = true ↔ L x)

def polySearch (valid : Bits → Prop) (out : Bits → Bits → Prop) :=
  ∃ (m : Machine) (C k : Nat), ∀ x, ∃ b y,
    detRun m x (C * (x.length+1)^k) = some (b,y) ∧ (valid x → b = true ∧ out x y)

noncomputable def countTrue {α : Type} [Fintype α] (p : α → Prop) : Nat := by
  classical exact (Finset.univ.filter p).card

def coinsOK (m : Machine) (x : Bits) (t : Nat) (ok : Bool × Bits → Prop) :=
  2 * (2^t) ≤ 3 * countTrue (fun r : Fin t → Bool => ∃ a, run m t r (initial m x) = some a ∧ ok a)

def randomPoly (input : Bits → Prop) (good : Bits → Bits → Prop) (rejectBad : Bool) :=
  ∃ (m : Machine) (C k : Nat), ∀ x,
    let t := C * (x.length+1)^k
    (∀ r, ∃ b y, run m t r (initial m x) = some (b,y) ∧ ((rejectBad = true ∧ ¬input x) → b = false)) ∧
    (input x → coinsOK m x t (fun a => a.1 = true ∧ good x a.2))

end TCS500.Full.D
end


/- Source: Atlas500/GroupD/Arithmetic.lean -/
section
namespace TCS500.Full.D
noncomputable section
open scoped BigOperators

def sqrtSum : Prop := inP (fun x => ∃ terms : List (Int × Nat), terms ≠ [] ∧
  (∀ t ∈ terms, 0 < t.2) ∧ x = seqCode (fun t => code (if t.1 < 0 then 2*t.1.natAbs-1 else 2*t.1.natAbs) ++ code t.2) terms ∧
  0 ≤ (terms.map (fun t => (t.1:ℝ) * Real.sqrt t.2)).sum)

abbrev Table (n : Nat) := Fin n → Fin n → Fin n

def groupTable {n : Nat} (op : Table n) := (∀ a b c, op (op a b) c = op a (op b c)) ∧
  ∃ e, (∀ a, op a e = a ∧ op e a = a) ∧ ∀ a, ∃ b, op a b=e ∧ op b a=e

def tableCode {n : Nat} (op : Table n) := List.replicate n true ++ [false] ++
  (allFin (fun i => (allFin (fun j => binWidth (n.log2+1) ((op i j).val+1))).flatten)).flatten

def groupIso : Prop := inP fun x => ∃ (n m : Nat) (a : Table n) (b : Table m),
  groupTable a ∧ groupTable b ∧ x=tableCode a ++ tableCode b ∧ ∃ h : Fin n ≃ Fin m, ∀ i j, h (a i j)=b (h i) (h j)

def chainAt (n r : Nat) := ∃ f : Fin (r+1) → Nat, f 0=1 ∧ f (Fin.last r)=n ∧ StrictMono f ∧
  ∀ i : Fin (r+1), 0 < i.val → ∃ j k, j < i ∧ k < i ∧ f i = f j+f k

def additionChain : Prop := ∃ (m : Machine) (C k : Nat), ∀ n, 0 < n → ∃ r,
  chainAt n r ∧ (∀ s, chainAt n s → r ≤ s) ∧
    detRun m (bin n) (C*((bin n).length+1)^k) = some (true,bin r)

/-- Separate input tapes carry a left marker, the bits and a right marker.
The output tape starts blank. The other tapes are ordinary work tapes. -/
def mulInitial (m : Machine) (x y : Bits) : Config m :=
  let framed := fun (bits : Bits) (p : Int) =>
    if p = 0 then (3 : Fin (m.g+3)) else if p = (bits.length : Int)+1 then 4
    else if 0 < p then match bits[(p-1).toNat]? with
      | some true => 2 | some false => 1 | none => 0
    else 0
  ⟨0, fun _ => 0, fun i p =>
    if i.val = 0 then framed x p else if i.val = 1 then framed y p else 0, []⟩

def mulHalt (m : Machine) : Nat → Config m → Option (Config m)
  | 0, _ => none
  | t+1, c => match m.transition c.state (fun i => c.tape i (c.head i)) false with
    | .stop _ => some c
    | .move q w d _ => mulHalt m t {
        state := q
        head := fun i => max 0 (c.head i + ((d i).val : Int) - 1)
        tape := fun i p => if 2 ≤ i.val ∧ p = c.head i then w i else c.tape i p
        outRev := [] }

def mulOutput (m : Machine) (c : Config m) (out : Fin (m.tapes+1)) (bits : Bits) : Prop :=
  ∀ j : Nat, c.tape out j = match bits[j]? with
    | some true => 2 | some false => 1 | none => 0

def intMulRate (q : ℝ) : Prop :=
  let achievable := {a : ℝ | 0 ≤ a ∧ ∃ (m : Machine) (out : Fin (m.tapes+1)) (K : ℝ) (n₀ : Nat),
    2 ≤ m.g ∧ 2 ≤ out.val ∧ K>0 ∧ 1 ≤ n₀ ∧ ∀ n, 1 ≤ n → ∀ x y : Nat, x < 2^n → y < 2^n →
      ∃ t c, mulHalt m t (mulInitial m (binWidth n x) (binWidth n y)) = some c ∧
        mulOutput m c out (binWidth (2*n) (x*y)) ∧
        (n₀ ≤ n → (t:ℝ) ≤ K*n*(Real.log (n+2) / Real.log 2)^a)}
  |q-sInf achievable| ≤ 1/100

def primeByLength : Prop := ∃ (m : Machine) (C k : Nat), 1≤C ∧ 1≤k ∧ ∀ n, 2≤n → ∃ p : Nat,
  Nat.Prime p ∧ 2^(n-1) ≤ p ∧ p < 2^n ∧ detRun m (List.replicate n true) (C*n^k) = some (true,bin p)


def factorization : Prop := ∃ (m : Machine) (C k : Nat), 1 ≤ C ∧ ∀ x : Bits,
  let t := C * (x.length+1)^k
  let valid := ∃ N : Nat, 0 < N ∧ x = bin N
  (∀ r, ∃ b y, run m t r (initial m x) = some (b,y) ∧ (¬valid → y = [false])) ∧
  (∀ N : Nat, 0 < N → x = bin N → coinsOK m x t (fun result =>
    ∃ f : List (Nat × Nat), f.Pairwise (fun a b => a.1 < b.1) ∧
    (∀ a ∈ f, Nat.Prime a.1 ∧ 0 < a.2) ∧ (f.map (fun a => a.1^a.2)).prod = N ∧
    result.2 = true :: seqCode (fun a => code a.1 ++ code a.2) f))

def entry (n : Nat) := List.replicate (bin n).length true ++ [false] ++ bin n

def dlogInput (x : Bits) (p g h : Nat) := Nat.Prime p ∧ 0 < g ∧ g < p ∧ 0 < h ∧ h < p ∧
  (∀ a, 0 < a → a < p → ∃ e, e < p-1 ∧ g^e % p=a) ∧ x=entry p ++ entry g ++ entry h

def discreteLog : Prop := randomPoly (fun x => ∃ p g h, dlogInput x p g h)
  (fun x y => ∀ p g h, dlogInput x p g h → ∃ e, e < p-1 ∧ g^e % p=h ∧ y=bin e) false

def leastNonresidue : Prop := ∀ ε : ℝ, 0 < ε → ∃ P : Nat, ∀ p, P≤p → Nat.Prime p → p%2=1 →
  ∃ a : Nat, 0 < a ∧ a < p ∧ (∀ z : Nat, z^2%p ≠ a) ∧ (a:ℝ) ≤ (p:ℝ)^ε

/-- The reflexive-symmetric-transitive closure of replacements in all left/right contexts. -/
inductive Rewrite {α : Type} (u v : List α) : List α → List α → Prop where
  | refl (s) : Rewrite u v s s
  | replace (l r) : Rewrite u v (l++u++r) (l++v++r)
  | symm {a b} : Rewrite u v a b → Rewrite u v b a
  | trans {a b c} : Rewrite u v a b → Rewrite u v b c → Rewrite u v a c

def monoidWord : Prop := decidableTM fun x => ∃ (n : Nat) (u v a b : List (Fin n)),
  x=code n ++ (([u,v,a,b].map (seqCode (fun i => code i.val))).flatten) ∧ Rewrite u v a b

abbrev Monom (n : Nat) := Int × (Fin n → Nat)
def polyInput {n : Nat} (p : List (Monom n)) := code n ++ seqCode (fun t => signed t.1 ++ (allFin (fun i => code (t.2 i))).flatten) p

def rationalHilbert10 : Prop := decidableTM fun x => ∃ n, 0 < n ∧ ∃ p : List (Monom n), x=polyInput p ∧
  ∃ y : Fin n → ℚ, (p.map (fun t => (t.1:ℚ) * ∏ i, (y i)^(t.2 i))).sum = 0

end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/Codes.lean -/
section
namespace TCS500.Full.D
noncomputable section
open scoped BigOperators
abbrev Word (n : Nat) := Fin n → Bool

def hamming {n} (x y : Word n) := countTrue (fun i => x i ≠ y i)
def separated {n} (C : Finset (Word n)) (δ : ℝ) := C.Nonempty ∧
  ∀ x ∈ C, ∀ y ∈ C, x≠y → δ*n ≤ (hamming x y:ℝ)
def linearCode {n} (C : Finset (Word n)) := (fun _ => false) ∈ C ∧
  ∀ x ∈ C, ∀ y ∈ C, (fun i => xor (x i) (y i)) ∈ C

def lg (x : ℝ) := Real.log x / Real.log 2
def codeRate (δ : ℝ) (linear : Bool) : ℝ := Filter.limsup (fun n : Nat =>
  sSup {r : ℝ | ∃ C : Finset (Word n), separated C δ ∧ (linear = true → linearCode C) ∧ r = lg C.card / n}) Filter.atTop

def binaryRate (g : ℝ → ℝ) : Prop := ∀ δ, 0 < δ → δ < 1/2 → |g δ - codeRate δ false| ≤ 1/100
def nonlinearGap : Prop := ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ codeRate δ true < codeRate δ false

def gvGap : Prop := ∃ δ η : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < η ∧ ∀ N : Nat, 1 ≤ N → ∃ n, N ≤ n ∧
  ∃ C : Finset (Word n), separated C δ ∧ 1 + δ*lg δ + (1-δ)*lg (1-δ) + η ≤ lg C.card / n

def deletionRate (q : ℝ) : Prop :=
  let ach := {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ N : Nat, 1 ≤ N → ∃ n, N ≤ n ∧
    ∃ C : Finset (Word n), C.Nonempty ∧ (2:ℝ)^(r*n) ≤ C.card ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
    ∀ s : Bits, s.Sublist (allFin x) → s.Sublist (allFin y) → s.length + ⌊p*n⌋₊ < n}
  |q-sSup ach| ≤ 1/100

/-- Index each outcome by an atom, so arbitrary real probabilities and randomized decoders are included. -/
def law {α : Type} [Fintype α] (p : α → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def maskTrace {n} (x z : Word n) : Bits := ((List.finRange n).filter fun i => z i).map x

def traceSamples : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ K a : Nat, 0 < a ∧ ∀ n : Nat, 2 ≤ n →
  ∃ m : Nat, m ≤ K*n^a ∧ ∃ dec : (Fin m → Bits) → Word n → ℝ,
    (∀ obs, law (dec obs)) ∧ ∀ x : Word n,
    2/3 ≤ ∑ mask : Fin m → Word n, (∏ j, ∏ i, if mask j i then 1-δ else δ) *
      dec (fun j => maskTrace x (mask j)) x

inductive QueryTree (I : Type) where
  | leaf (b : Bool)
  | query (i : I) (no yes : QueryTree I)

def QueryTree.depth {I} : QueryTree I → Nat
  | .leaf _ => 0 | .query _ a b => 1+max a.depth b.depth

def QueryTree.read {I} (f : I → Bool) : QueryTree I → Bool
  | .leaf b => b | .query i a b => if f i then b.read f else a.read f

/-- Finite mixture suffices because the input-coordinate set, labels and depth are finite. -/
def testTree {I : Type} (t : Nat) (spec : (I → Bool) → Bool → Prop) :=
  ∃ (m : Nat) (p : Fin m → ℝ) (a : Fin m → QueryTree I), law p ∧ (∀ j, (a j).depth ≤ t) ∧
  ∀ f b, spec f b → 2/3 ≤ ∑ j, if (a j).read f = b then p j else 0

def localDecode : Prop := ∃ (q : Nat) (C d δ : ℝ), 1 ≤ q ∧ 1 ≤ C ∧ 1 ≤ d ∧ 0 < δ ∧ δ < 1/2 ∧
  ∀ k : Nat, 1 ≤ k → ∃ n, k ≤ n ∧ (n:ℝ) ≤ C*(k:ℝ)^d ∧ ∃ enc : Word k → Word n,
    Function.Injective enc ∧ ∀ i, testTree q (fun z b => ∃ x, (hamming z (enc x):ℝ) < δ*n ∧ x i=b)

def monoDist {n} (f : Word n → Bool) : ℝ := sInf {d | ∃ g : Word n → Bool, Monotone g ∧
  d = (countTrue (fun x => f x ≠ g x):ℝ)/2^n}

def tolerantMono : Prop := ∀ a b : ℚ, 0 < a → a < b → b ≤ 1/2 → ∃ C q : Nat, ∀ n : Nat, 1 ≤ n →
  testTree (C*(n+1)^q) (fun (f : Word n → Bool) v => (v=true ∧ monoDist f ≤ (a:ℝ)) ∨ (v=false ∧ (b:ℝ) ≤ monoDist f))

end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/Circuits.lean -/
section
namespace TCS500.Full.D
noncomputable section
open scoped BigOperators
inductive Operator where | plus | minus | times deriving DecidableEq
inductive Source (V K : Type) where | var (v : V) | scalar (c : K) | prev (i : Nat)
structure Gate (V K : Type) where
  op : Operator
  a : Source V K
  b : Source V K

def Source.value {V K R : Type} [Zero R] (v : V → R) (c : K → R) (old : List R) : Source V K → R
  | .var i => v i | .scalar z => c z | .prev i => old.getD i 0

def Source.legal {V K} (len : Nat) : Source V K → Prop | .prev i => i < len | _ => True

def gates {V K R : Type} [Ring R] (v : V → R) (c : K → R) (p : List (Gate V K)) : List R :=
  p.foldl (fun old g =>
    let a := g.a.value v c old
    let b := g.b.value v c old
    old ++ [match g.op with | .plus => a+b | .minus => a-b | .times => a*b]) []

def goodGates {V K} (p : List (Gate V K)) := ∀ i (h : i < p.length), (p[i].a.legal i ∧ p[i].b.legal i)

abbrev Vars (n : Nat) := Fin n × Fin n
abbrev Poly (V : Type) := MvPolynomial V ℂ

def cresult {V : Type} (p : List (Gate V ℂ)) (o : Source V ℂ) : Poly V :=
  o.value MvPolynomial.X MvPolynomial.C (gates MvPolynomial.X MvPolynomial.C p)

def permPoly (n : Nat) : Poly (Vars n) := ∑ σ : Equiv.Perm (Fin n), ∏ i, MvPolynomial.X (i,σ i)
def detPoly (n : Nat) : Poly (Vars n) := Matrix.det (fun i j => MvPolynomial.X (i,j))

def matrixMultTwo : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : Nat, 2 ≤ n →
  ∃ (p : List (Gate (Bool × Vars n) ℂ)) (out : Vars n → Source (Bool × Vars n) ℂ),
  goodGates p ∧ (p.length:ℝ) ≤ C*(n:ℝ)^(2+ε) ∧ ∀ i j, (out (i,j)).legal p.length ∧
  cresult p (out (i,j)) = ∑ k, MvPolynomial.X (false,(i,k)) * MvPolynomial.X (true,(k,j))

def vpVnp : Prop := ∃ B k : Nat, B>0 ∧ k>0 ∧ ∀ n : Nat, n>0 → ∃ (p : List (Gate (Vars n) ℂ)) (o : Source (Vars n) ℂ),
  goodGates p ∧ o.legal p.length ∧ p.length ≤ B*(n+1)^k ∧ cresult p o = permPoly n

inductive Formula (V : Type) where
  | var (i : V) | const (x : ℂ) | add (a b : Formula V) | mul (a b : Formula V) | sub (a b : Formula V)

def Formula.size {V} : Formula V → Nat
  | .var _ | .const _ => 1
  | .add x y | .mul x y | .sub x y => 1+x.size+y.size

def Formula.eval {V} : Formula V → Poly V
  | .var i => MvPolynomial.X i | .const c => MvPolynomial.C c
  | .add x y => x.eval+y.eval | .sub x y => x.eval-y.eval | .mul x y => x.eval*y.eval

def Formula.noSub {V} : Formula V → Prop
  | .var _ | .const _ => True | .sub _ _ => False
  | .add x y | .mul x y => x.noSub ∧ y.noSub

def permanentFormulas : Prop := ∀ K C : Nat, K>0 → C>0 → ∃ n : Nat, n>0 ∧ ∀ f : Formula (Vars n),
  f.noSub → f.eval=permPoly n → K*n^C < f.size

def determinantFormulas : Prop := ∃ K C : Nat, K>0 ∧ C>0 ∧ ∀ n : Nat, n>0 →
  ∃ f : Formula (Vars n), f.size ≤ K*(n+1)^C ∧ f.eval=detPoly n

def permanentDet : Prop := ¬∃ B k : Nat, 1 ≤ B ∧ 1 ≤ k ∧ ∀ n : Nat, 1 ≤ n →
  ∃ m : Nat, 1 ≤ m ∧ m ≤ B*(n+1)^k ∧ ∃ (a : Fin m → Fin m → ℂ) (b : Fin m → Fin m → Vars n → ℂ),
  permPoly n = Matrix.det (fun i j => MvPolynomial.C (a i j) + ∑ v, MvPolynomial.C (b i j v) * MvPolynomial.X v)

def tau : Prop := ∃ C : Nat, 1 ≤ C ∧ ∀ (p : List (Gate Unit Unit)) (o : Source Unit Unit),
  goodGates p → o.legal p.length →
  let val := fun z : Int => o.value (fun _ => z) (fun _ => 1) (gates (fun _ => z) (fun _ => (1:Int)) p)
  (∃ z, val z ≠ 0) → ∀ roots : Finset Int, (∀ z ∈ roots, val z=0) → roots.card ≤ (1+p.length)^C

def rankAtMost {I : Type} (T : I → I → I → ℂ) (r : Nat) :=
  ∃ a b c : Fin r → I → ℂ, ∀ i j k, T i j k = ∑ h, a h i * b h j * c h k

def tensorSuperlinear : Prop := ∃ (F : (n : Nat) → Fin n → Fin n → Fin n → ℚ) (m : Machine) (C k : Nat),
  (∀ n, 1 ≤ n → detRun m (List.replicate n true) (C*(n+1)^k) = some (true,
    (allFin (fun i => (allFin (fun j => (allFin (fun l => ratCode (F n i j l))).flatten)).flatten)).flatten)) ∧
  ∀ B : ℝ, 0 < B → ∃ N : Nat, 1 ≤ N ∧ ∀ n, N ≤ n → ∀ r, rankAtMost (fun i j k => (F n i j k:ℂ)) r → B*n ≤ r

def concise {n : Nat} (T : Fin n → Fin n → Fin n → ℂ) := ∀ v : Fin n → ℂ,
  ((∀ j k, ∑ i, v i*T i j k = 0) ∨ (∀ i k, ∑ j, v j*T i j k = 0) ∨ (∀ i j, ∑ k, v k*T i j k = 0)) → ∀ i, v i=0

def asymptoticRank : Prop := ∀ n : Nat, 0 < n → ∀ T : Fin n → Fin n → Fin n → ℂ, concise T →
  sInf {v : ℝ | ∃ k : Nat, 0 < k ∧ ∃ r, rankAtMost (fun a b c : Fin k → Fin n => ∏ i, T (a i) (b i) (c i)) r ∧
    v=(r:ℝ)^(1/(k:ℝ))} = n

/-- A topological list includes every input and constant as its own node. -/
inductive CircuitNode (V K : Type) where
  | var (i : V)
  | scalar (z : K)
  | binary (op : Operator) (left right : Nat)

def validNodes {V K : Type} (p : List (CircuitNode V K)) (out : Nat) : Prop :=
  out < p.length ∧ ∀ i : Fin p.length, match p[i] with
    | .binary _ a b => a < i.val ∧ b < i.val
    | _ => True

def additionsAndProducts {V K : Type} (p : List (CircuitNode V K)) : Prop :=
  ∀ g ∈ p, match g with | .binary .minus _ _ => False | _ => True

def nodeWireCount {V K : Type} (p : List (CircuitNode V K)) : Nat :=
  (p.map fun g => match g with | .binary _ _ _ => 2 | _ => 0).sum

def evalNodes {V K R : Type} (zero : R) (var : V → R) (scalar : K → R)
    (applyOp : Operator → R → R → R) (p : List (CircuitNode V K)) (out : Nat) : R :=
  (p.foldl (fun (old : List R) g => old ++ [match g with
    | .var i => var i | .scalar z => scalar z
    | .binary op a b => applyOp op (old.getD a zero) (old.getD b zero)]) []).getD out zero

def polyNodes {V R : Type} [CommRing R] (p : List (CircuitNode V R)) (out : Nat) :
    MvPolynomial V R :=
  evalNodes 0 MvPolynomial.X MvPolynomial.C
    (fun op a b => match op with | .plus => a+b | .minus => a-b | .times => a*b) p out

def nodeCode {n} : CircuitNode (Fin n) Int → Bits
  | .var i => [false,false] ++ code (i.val+1)
  | .scalar z => [false,true] ++ signed z
  | .binary op a b => [true] ++ code (match op with | .plus => 0 | .minus => 1 | .times => 2)
      ++ code a ++ code b

def pit : Prop := inP fun x => ∃ (n : Nat) (p : List (CircuitNode (Fin n) Int)) (o : Nat),
  validNodes p o ∧ x = List.replicate n true ++ [false] ++ seqCode nodeCode p ++ code o ∧
    polyNodes p o = 0

end
end TCS500.Full.D
end


/-- The TCS-6623 predicate from this collection of definitions. -/
noncomputable def TCS500_D_Foundations := @TCS500.Full.D.traceSamples


