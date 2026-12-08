-- Prove2me | Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations
-- name    : TCS500_A_Foundations
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:41:11.459634+00:00
-- url     : https://prove2.me/theorems/59d04fc9-8a36-5937-a660-4117fc7edd1d
-- title:
--   TCS500 · Turing machines, Boolean circuits and finite graphs
-- statement:
--   Defines deterministic and branching multitape computation on bit strings, Boolean circuit size, and finite graph encodings and reachability.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0001, TCS-0004, TCS-0015, TCS-0016, TCS-0017, TCS-0018, TCS-0019, TCS-0020, TCS-0021, TCS-0946, TCS-1012, TCS-1056, TCS-1338, TCS-4786, TCS-4988, TCS-5705, TCS-6006, TCS-6530, TCS-6531, TCS-6532, TCS-6533, TCS-6534, TCS-6535, TCS-6574, TCS-6662, TCS-6783, TCS-6817, TCS-7061, TCS-7075, TCS-7158, TCS-7161, TCS-7243, TCS-7524.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Computation.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Circuits.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Finite.lean

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Lattice
import Std

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupA/Computation.lean -/
section
/-! A read-only endmarked input, finitely many two-way work tapes, finite transition
tables, and a write-only output port. A split chooses one of exactly two moves.
A run reports the interval of visited cells on each tape, including its initial cell. -/
namespace AtlasA

abbrev Bits := List Bool
abbrev Lang := Bits → Prop
def pack (x : Bits) : Bits := List.replicate x.length true ++ false :: x
def pair (x y : Bits) := pack x ++ y
def tuple (xs : List Bits) := xs.flatMap pack
def bin (n : Nat) : Bits := (List.range (n.log2+1)).reverse.map n.testBit
def codeNat (n : Nat) := pack (bin n)
def logSize (n : Nat) := (n+1).log2+1

inductive Motion | left | stay | right deriving DecidableEq
def shift (p : Int) : Motion → Int
  | .left => p-1 | .stay => p | .right => p+1

inductive InSym | left | right | bit (b : Bool)
inductive Operation (Q Γ I : Type) where
  | halt (answer : Bool)
  | step (state : Q) (input : Motion) (write : I → Γ) (move : I → Motion) (emit : Option Bool)
inductive Branch (A : Type) where
  | one (a : A)
  | two (a b : A)
structure TM where
  states : Nat
  symbols : Nat
  tapes : Nat
  table : Fin (states+1) → InSym → (Fin tapes → Fin (symbols+1)) →
    Branch (Operation (Fin (states+1)) (Fin (symbols+1)) (Fin tapes))

structure Config (M : TM) where
  q : Fin (M.states+1)
  p : Int
  head : Fin M.tapes → Int
  tape : Fin M.tapes → Int → Fin (M.symbols+1)
  lo : Fin M.tapes → Int
  hi : Fin M.tapes → Int
  trail : Bits
  outRev : Bits

def initial (M : TM) : Config M :=
  ⟨0,0,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,[],[]⟩
def symbolAt (x : Bits) (i : Int) : InSym :=
  if i ≤ 0 then .left else match x[i.toNat-1]? with | none => .right | some b => .bit b

def spaceUsed {M : TM} (s : Config M) : Nat :=
  (List.ofFn fun i => (s.hi i - s.lo i + 1).toNat).sum

structure Result where
  yes : Bool
  work : Nat
  path : Bits
  output : Bits
  deriving DecidableEq

def TM.exec (M : TM) (x : Bits) (oracle : Nat → Bool) : Nat → Config M → Option Result
  | 0, _ => none
  | fuel+1, s =>
    let selection := M.table s.q (symbolAt x s.p) fun i => s.tape i (s.head i)
    let (op, trail) := match selection with
      | .one op => (op, s.trail)
      | .two a b => let pick := oracle s.trail.length; (if pick then b else a, pick :: s.trail)
    match op with
    | .halt yes => some ⟨yes, spaceUsed s, trail, s.outRev.reverse⟩
    | .step q idir write move emit =>
      let head i := shift (s.head i) (move i)
      M.exec x oracle fuel {
        q, p := max 0 (min ((x.length+1 : Nat) : Int) (shift s.p idir)), head
        tape := fun i j => if j = s.head i then write i else s.tape i j
        lo := fun i => min (s.lo i) (head i), hi := fun i => max (s.hi i) (head i)
        trail, outRev := match emit with | none => s.outRev | some b => b :: s.outRev }

def Deterministic (M : TM) := ∀ q a t, ∃ op, M.table q a t = .one op
abbrev Budget := Option (Nat → Nat)
def within (b : Budget) (n v : Nat) : Prop := ∀ f, b = some f → v ≤ f n

def Class (det : Bool) (time space : Budget) (L : Lang) : Prop :=
  ∃ M : TM, (det = true → Deterministic M) ∧ ∀ x,
    (∀ choices, ∃ t r, M.exec x choices t (initial M) = some r ∧
      within time x.length t ∧ within space x.length r.work) ∧
    (L x ↔ ∃ choices t r, M.exec x choices t (initial M) = some r ∧ r.yes = true)

def poly (c d n : Nat) := (c+1)*(n+1)^(d+1)
def P (L : Lang) := ∃ c d, Class true (some (poly c d)) none L
def NP (L : Lang) := ∃ c d, Class false (some (poly c d)) none L
def ExpClass (det : Bool) (L : Lang) := ∃ c d : Nat,
  Class det (some fun n => (c+1)*2^((n+1)^(d+1))) none L
def LogClass (det : Bool) (L : Lang) := ∃ c : Nat,
  Class det none (some fun n => (c+1)*logSize n) L
def PSpace (L : Lang) := ∃ c d, Class true none (some (poly c d)) L
def Complement (L : Lang) : Lang := fun x => ¬ L x
def FTime (time : Nat → Nat) (f : Bits → Bits) : Prop :=
  ∃ M : TM, Deterministic M ∧ ∀ x, ∃ r,
    M.exec x (fun _ => false) (time x.length) (initial M) = some r ∧ r.output = f x
def FP (f : Bits → Bits) := ∃ c d, FTime (poly c d) f
def Computed (f : Bits → Bits) := ∃ M : TM, Deterministic M ∧ ∀ x, ∃ t r,
  M.exec x (fun _ => false) t (initial M) = some r ∧ r.output = f x
def Recursive (L : Lang) := Class true none none L
def Reduction (A B : Lang) := ∃ f, FP f ∧ ∀ x, A x ↔ B (f x)
def CompleteNP (L : Lang) := NP L ∧ ∀ A, NP A → Reduction A L

def blocks (p : Nat) : Nat → Bool → List Bits → (List Bits → Prop) → Prop
  | 0, _, acc, accept => accept acc.reverse
  | k+1, existential, acc, accept =>
    if existential then ∃ y : Bits, y.length = p ∧ blocks p k false (y::acc) accept
    else ∀ y : Bits, y.length = p → blocks p k true (y::acc) accept
def Sigma (k : Nat) (L : Lang) := ∃ (R : Lang) (a b : Nat), P R ∧ ∀ x,
  L x ↔ blocks ((a+1)*(x.length+1)^b) k true [] (fun ys => R (tuple (x::ys)))
def PH (L : Lang) := ∃ k, Sigma k L

def TCS0001 := ∀ L, NP L → P L
def TCS6530 := ∀ L, PSpace L → P L
def TCS6532 := ∀ k, ∃ L, Sigma (k+1) L ∧ ¬ Sigma k L
def TCS7524 := ∀ L, ExpClass false L → ExpClass false (Complement L)
def TCS6531 := ∀ L, P L → LogClass true L
def TCS7158 := ∀ L, PSpace L → PH L
def TCS0018 := ∃ L, NP L ∧ NP (Complement L) ∧ ¬ P L
def TCS6534 := ∀ A B, CompleteNP A → CompleteNP B →
  ∃ f g, FP f ∧ FP g ∧ (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧ ∀ x, A x ↔ B (f x)

def TFNP (R : Bits → Bits → Prop) := (∃ V : Lang, P V ∧ ∀ x y, R x y ↔ V (pair x y)) ∧
  (∀ x, ∃ y, R x y) ∧ ∃ c d, ∀ x y, R x y → y.length ≤ poly c d x.length
def searchReduce (R S : Bits → Bits → Prop) := ∃ f g, FP f ∧ FP g ∧ ∀ x z,
  S (f x) z → R x (g (pair x z))
def TCS4988 := ∃ Q, TFNP Q ∧ ∀ R, TFNP R → searchReduce R Q

def UL (L : Lang) := ∃ (M : TM) (c a b : Nat), ∀ x,
  (∀ choices, ∃ t r, M.exec x choices t (initial M) = some r ∧
    t ≤ poly a b x.length ∧ r.work ≤ (c+1)*logSize x.length) ∧
  ((L x) ↔ ∃ ch t r, M.exec x ch t (initial M) = some r ∧ r.yes = true) ∧
  (∀ ch t r ch' t' r', M.exec x ch t (initial M) = some r →
    M.exec x ch' t' (initial M) = some r' → r.yes = true → r'.yes = true → r.path = r'.path)

end AtlasA
end


/- Source: Atlas500/GroupA/Circuits.lean -/
section
namespace AtlasA
inductive Basis | dm | b2 | tc (ties : Bool) | acc (m : Nat) | paidDM deriving DecidableEq
inductive Kind | and | or | neg | majority | mod (m : Nat) | binary (truth : Fin 4 → Bool) | const (v : Bool)
structure Gate where
  kind : Kind
  wires : List Nat
structure Circuit where
  gates : List Gate
  outs : List Nat

def Gate.legal (b : Basis) (g : Gate) : Prop :=
  match g.kind, b with
  | .and, .tc _ | .or, .tc _ | .and, .acc _ | .or, .acc _ | .majority, .tc _ => g.wires ≠ []
  | .mod m, .acc k => m = k ∧ g.wires ≠ []
  | .and, _ | .or, _ => g.wires.length = 2
  | .neg, _ => g.wires.length = 1
  | .binary _, .b2 => g.wires.length = 2
  | .const _, .paidDM => g.wires = []
  | _, _ => False

def initials (b : Basis) (xs : List α) (z o : α) := if b = .paidDM then xs else xs ++ [z,o]
def Circuit.valid (C : Circuit) (n : Nat) (b : Basis) : Prop :=
  let first := n + (if b = .paidDM then 0 else 2)
  (∀ i : Fin C.gates.length, let g := C.gates[i.val]
    g.legal b ∧ ∀ j ∈ g.wires, j < first+i.val) ∧ ∀ j ∈ C.outs, j < first+C.gates.length

def Kind.eval (k : Kind) (strict : Bool) (v : Bits) : Bool :=
  match k with
  | .and => v.all id | .or => v.any id | .neg => !v[0]?.getD false
  | .majority => if strict then 2*v.count true > v.length else 2*v.count true ≥ v.length
  | .mod m => v.count true % m = 0
  | .binary f => f ⟨((v[0]?.getD false).toNat*2+(v[1]?.getD false).toNat)%4, Nat.mod_lt _ (by decide)⟩
  | .const b => b

def Circuit.eval (C : Circuit) (basis : Basis) (xs : Bits) : Bits :=
  let vals := C.gates.foldl (fun prev g => prev ++ [g.kind.eval (basis == .tc false)
    (g.wires.map fun i => prev.getD i false)]) (initials basis xs false true)
  C.outs.map fun i => vals.getD i false
def Circuit.depth (C : Circuit) (b : Basis) (n : Nat) : Nat :=
  let d := C.gates.foldl (fun prev g => prev ++ [1+ (g.wires.map fun i => prev.getD i 0).foldl max 0])
    (initials b (List.replicate n 0) 0 0)
  (C.outs.map fun i => d.getD i 0).foldl max 0
def Circuit.cost (C : Circuit) (withWires : Bool) :=
  C.gates.length + if withWires then (C.gates.map fun g => g.wires.length).sum else 0
def hasCircuit (b : Basis) (wires : Bool) (n size dep : Nat) (L : Lang) :=
  ∃ C : Circuit, C.valid n b ∧ C.cost wires ≤ size ∧ C.depth b n ≤ dep ∧
    C.outs.length = 1 ∧ ∀ x : Bits, x.length = n → (C.eval b x = [true] ↔ L x)
def Ppoly (L : Lang) := ∃ c k, ∀ n, hasCircuit .dm false n (poly c k n) (poly c k n) L
def thresholdClass (ties : Bool) (L : Lang) := ∃ c k d : Nat, ∀ n,
  hasCircuit (.tc ties) true n (poly c k n) d L
def NCone (L : Lang) := ∃ c k d : Nat, ∀ n, hasCircuit .dm true n (poly c k n) (d*logSize n) L

def TCS0021 := ∃ L, NP L ∧ ¬ Ppoly L
def TCS0020 := ∃ L, ExpClass true L ∧ ¬ Ppoly L
def TCS6535 := ∃ L, NCone L ∧ ¬ thresholdClass false L
def TCS7161 := ∃ L, ExpClass false L ∧ ¬ thresholdClass true L
def TCS1056 := ¬ ∃ mod depth c k : Nat, mod ≥ 2 ∧ ∀ n, hasCircuit (.acc mod) false n
  (poly c k n) depth (fun x => 2*x.count true ≥ x.length)

def TCS0015 := ∃ f : Bits → Bits, FP f ∧ (∀ x, (f x).length=x.length) ∧
  ∀ c n₀ : Nat, ∃ n ≥ max 1 n₀, ∀ C : Circuit, C.valid n .b2 →
  (∀ x : Bits, x.length=n → C.eval .b2 x = f x) → C.gates.length > c*n

def allBits : Nat → List Bits
  | 0 => [[]]
  | n+1 => (allBits n).map (false :: ·) ++ (allBits n).map (true :: ·)

def MCSP : Lang := fun x => ∃ (n s : Nat) (t : Bits), n ≥ 1 ∧ t.length = 2^n ∧ s ≤ t.length ∧
  x = pair t (bin s) ∧ ∃ C : Circuit, C.valid n .dm ∧ C.outs.length = 1 ∧ C.gates.length ≤ s ∧
    ((allBits n).map fun a => (C.eval .dm a).getD 0 false) = t
def TCS4786 := CompleteNP MCSP

inductive Formula (n : Nat) where
  | lit (i : Fin n) (polarity : Bool) | const (b : Bool)
  | and (f g : Formula n) | or (f g : Formula n)
def Formula.eval {n} : Formula n → Bits → Bool
  | .lit i b, x => x.getD i.val false == b | .const b, _ => b
  | .and f g, x => f.eval x && g.eval x | .or f g, x => f.eval x || g.eval x
def Formula.leaves {n} : Formula n → Nat
  | .lit .. => 1 | .const _ => 0 | .and f g | .or f g => f.leaves + g.leaves
noncomputable def fs (n : Nat) (f : Bits → Bool) : Nat :=
  sInf {k | ∃ T : Formula n, T.leaves = k ∧ ∀ x : Bits, x.length = n → T.eval x = f x}
def nonconstant (n : Nat) (f : Bits → Bool) := ∃ x y : Bits,
  x.length=n ∧ y.length=n ∧ f x ≠ f y
def TCS0017 := ∃ D : Nat, D ≥ 1 ∧ ∀ n m : Nat, n ≥ 1 → m ≥ 1 → ∀ f g : Bits → Bool,
  nonconstant n f → nonconstant m g → fs m g * fs n f ≤ D * fs (m*n)
    (fun x => g ((List.range m).map fun i => f ((x.drop (i*n)).take n)))
def TCS0019 := ∃ (f : Nat → Bits → Bool) (c : Nat), (∀ n ≥ 1, hasCircuit .dm false n (c*n)
  (c*n) (fun x => f n x = true)) ∧ ∀ k n₀ : Nat, ∃ n ≥ max 1 n₀, fs n (f n) > n^k

def enc3 : Fin 3 → Bits := fun x => [x.val=2, x.val=1]
def TCS7243 := ∃ c : Nat, ∀ n ≥ 1, ∃ C : Circuit, C.valid (2*n) .paidDM ∧ C.gates.length ≤ c*n ∧
  ∀ xs : List (Fin 3), xs.length=n → C.eval .paidDM (xs.flatMap enc3) =
    ((xs.filter (· != 2)) ++ List.replicate (xs.count 2) 2).flatMap enc3

def selections : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (selections k xs).map (x::·) ++ selections (k+1) xs
def clauses (n : Nat) : List (List (Nat × Bool)) :=
  (List.range 4).flatMap fun k => (selections k (List.range n)).flatMap fun ids =>
    (allBits k).map fun signs => ids.zip signs
def truth3SAT (n : Nat) : Lang := fun table => ∃ assignment : Bits, assignment.length=n ∧
  ∀ item ∈ (clauses n).zip table, item.2=true → ∃ l ∈ item.1, assignment.getD l.1 false ≠ l.2
def TCS0016 := ∃ (d n₀ : Nat), d ≥ 1 ∧ ∀ n ≥ max 1 n₀, ∀ C : Circuit,
  C.valid (clauses n).length .b2 → C.outs.length=1 →
  (∀ x : Bits, x.length=(clauses n).length → (C.eval .b2 x = [true] ↔ truth3SAT n x)) →
  2^n ≤ C.gates.length^d

end AtlasA
end


/- Source: Atlas500/GroupA/Finite.lean -/
section
namespace AtlasA
open scoped BigOperators
abbrev V (n : Nat) := Fin n
abbrev Graph (n : Nat) := V n → V n → Bool
def simple {n} (g : Graph n) := (∀ i, g i i=false) ∧ ∀ i j, g i j=g j i
def matrix {n} (g : Graph n) := (List.ofFn fun i => List.ofFn (g i)).flatten
def graphCode {n} (g : Graph n) := codeNat n ++ matrix g
def fixed (w a : Nat) := (List.range w).reverse.map a.testBit
def directedCode {n} (g : Graph n) (s t : V n) :=
  List.replicate n true ++ [false] ++ matrix g ++ fixed n.log2.succ (s.val+1) ++ fixed n.log2.succ (t.val+1)
def walk {n} (g : Graph n) (s t : V n) (vs : List (V n)) :=
  (s::vs).getLast?=some t ∧ (s::vs).IsChain (fun a b => g a b = true)
def reachable {n} (g : Graph n) (s t : V n) := ∃ vs, walk g s t vs
def ReachLang : Lang := fun x => ∃ (n : Nat) (g : Graph n) (s t : V n), x=directedCode g s t ∧ reachable g s t
/-- Matrix reachability, with a self-delimiting binary size and fixed-width
one-based vertex fields. LogClass bounds space even on malformed strings. -/
def TCS0004 := LogClass true fun x => ∃ (n : Nat) (g : Graph n) (s t : V n),
  x=codeNat n ++ matrix g ++ fixed n.log2.succ (s.val+1) ++ fixed n.log2.succ (t.val+1) ∧
  reachable g s t

/-- Every vertex is listed, including isolated vertices. Edge order and
duplicate edge records have no effect on reachability. UL counts distinct
accepting branches and bounds the space and time of every branch. -/
def TCS6533 := UL fun x => ∃ (n : Nat) (vs : List (V n)) (es : List (V n × V n)) (s t : V n),
  vs.Perm (List.finRange n) ∧
  x=tuple [tuple (vs.map fun v => bin (v.val+1)),
    tuple (es.map fun (i,j) => pair (bin (i.val+1)) (bin (j.val+1))), bin (s.val+1), bin (t.val+1)] ∧
  reachable (fun i j => decide ((i,j) ∈ es)) s t
def TCS6817 := ∃ a k c : Nat, Class true (some (poly c a))
  (some fun n => (c+1)*(logSize n)^(k+1)) ReachLang

def edges {n} (g : Graph n) := ((Finset.univ : Finset (V n × V n)).filter fun p => p.1<p.2 ∧ g p.1 p.2).card
def subgraph {n} (h g : Graph n) := ∀ i j, h i j=true → g i j=true
def connected {n} (g : Graph n) := ∀ i j, reachable g i j
noncomputable def distance {n} (g : Graph n) (i j : V n) : Nat := sInf {d | ∃ p, walk g i j p ∧ p.length=d}
def TCS6783 := ∃ C : Nat, ∀ n ≥ 2, ∀ g : Graph n, simple g → connected g →
  ∃ h : Graph n, simple h ∧ subgraph h g ∧ connected h ∧ (edges h)^3 ≤ C*n^4 ∧
    ∀ i j, distance h i j ≤ distance g i j + 4

def induced {n m} (f : V n → V m) (g : Graph n) (h : Graph m) :=
  Function.Injective f ∧ ∀ i j, g i j = h (f i) (f j)
def forbiddenFree {n} (g : Graph n) (F : List ((k : Nat) × Graph k)) :=
  ∀ f ∈ F, ¬ ∃ e, induced e f.2 g
def deletion (F : List ((k : Nat) × Graph k)) : Lang := fun x =>
  ∃ (n : Nat) (g h : Graph n) (k : Nat), x=graphCode g ++ codeNat k ∧ simple g ∧ simple h ∧
  subgraph h g ∧ edges g - edges h ≤ k ∧ forbiddenFree h F
def TCS7061 := ∀ F, (∀ f ∈ F, simple f.2) → P (deletion F) ∨ CompleteNP (deletion F)
def afterDeletionConnected {n} (g : Graph n) (remove : Finset (V n)) :=
  ∀ i ∉ remove, ∀ j ∉ remove, ∃ vs, walk g i j vs ∧ ∀ v ∈ vs, v ∉ remove
def augments {n} (g h : Graph n) (k : Nat) :=
  simple h ∧ subgraph g h ∧ ∀ del, del.card<k → afterDeletionConnected h del
def TCS7075 := ∃ f, FP f ∧ ∀ (n : Nat) (g : Graph n) (k : Nat), simple g → 1≤k → k<n →
  ∃ h : Graph n, augments g h k ∧ f (graphCode g ++ codeNat k)=bin (edges h-edges g) ∧
    ∀ other : Graph n, augments g other k → edges h-edges g ≤ edges other-edges g

structure Switch (n : Nat) where
  origin : V n
  dest : Bool → V n → V n ⊕ Bool
def destinationCode {n} : V n ⊕ Bool → Nat
  | .inl i => i.val | .inr b => n+b.toNat
def Switch.encode {n} (g : Switch n) := codeNat n ++ codeNat g.origin.val ++
  ([false,true].flatMap fun b => (List.ofFn fun v => codeNat (destinationCode (g.dest b v))).flatten)
def Switch.terminates {n} (g : Switch n) := ∀ v : V n, ∃ choices : Bits,
  ∃ b : Bool, choices.foldl (fun (pos : V n ⊕ Bool) bit => match pos with
    | .inl p => g.dest bit p | .inr d => .inr d) (.inl v) = .inr b
def Switch.pos {n} (g : Switch n) : Nat → (V n ⊕ Bool) × (V n → Bool)
  | 0 => (.inl g.origin, fun _ => false)
  | t+1 => let (p, sw) := g.pos t
           match p with | .inr d => (.inr d, sw)
                        | .inl v => (g.dest (sw v) v, fun u => if u=v then !(sw v) else sw u)
def TCS6006 := P fun x => ∃ (n : Nat) (g : Switch n), x=g.encode ∧ g.terminates ∧ ∃ t, (g.pos t).1 = .inr true

def HWeight (n : Nat) := Finset (V n) → ℝ
noncomputable def cut {n} (h : HWeight n) (s : Finset (V n)) : ℝ :=
  ∑ e : Finset (V n), if (e ∩ s).Nonempty ∧ (e \ s).Nonempty then h e else 0
def goodH {n} (h : HWeight n) := (∀ e, 0 ≤ h e) ∧ ∀ e, e.card<2 → h e=0
open scoped Classical in
def TCS0946 : Prop := ∃ C : ℝ, 0<C ∧ ∀ n ≥ 2, ∀ h : HWeight n, goodH h →
  ∀ ε : ℝ, 0<ε → ε<1/2 → ∃ h' : HWeight n, goodH h' ∧
    (Finset.univ.filter fun e => 0 < h' e).card * ε^2 ≤ C*n ∧
    ∀ s, (1-ε)*cut h s ≤ cut h' s ∧ cut h' s ≤ (1+ε)*cut h s
noncomputable def chainLength {m} (S : Finset (Finset (V m))) := sSup {k : Nat |
  ∃ (a : Fin k → V m) (A : Fin k → Finset (V m)), Function.Injective a ∧ Function.Injective A ∧
  (∀ i, A i ∈ S ∧ a i ∈ A i) ∧ ∀ i j, i<j → a j ∉ A i}
def TCS1338 : Prop := ∃ C : ℝ, 0<C ∧ ∀ m ≥ 1, ∀ S : Finset (Finset (V m)),
  ∀ w : V m → ℝ, (∀ i, 0 ≤ w i) → ∀ ε : ℝ, 0<ε → ε<1 →
  ∃ u : V m → ℝ, (∀ i, 0 ≤ u i) ∧ (Finset.univ.filter (fun i => u i>0)).card * ε^2 ≤ C * chainLength S ∧
    ∀ A ∈ S, (1-ε)*(∑ i ∈ A, w i) ≤ ∑ i ∈ A, u i ∧ (∑ i ∈ A, u i) ≤ (1+ε)*(∑ i ∈ A, w i)

def TCS5705 : Prop := ∀ fam : (n : Nat) → Graph n → Prop,
  (∀ n g, fam n g → simple g) →
  (∀ n m g h, fam m h → (∃ e, induced e g h) → fam n g) →
  (∃ c : Nat, ∀ n ≥ 1, Nat.card {g : Graph n // fam n g} ≤ n.factorial * c^n) →
  ∃ (M : TM) (D : Bits → Bits) (K : Nat), Deterministic M ∧ Computed D ∧
    ∀ n ≥ 1, ∀ g, fam n g → ∃ label : V n → Bits,
      (∀ i, (label i).length ≤ K*logSize n) ∧
      (∃ t r, M.exec (graphCode g) (fun _ => false) t (initial M)=some r ∧ r.output=tuple (List.ofFn label)) ∧
      ∀ i j, i≠j → D (pair (label i) (label j)) = [g i j]

def ucode (n : Nat) := pack (bin (n+1))
def ratCode (r : ℚ) := [decide (r.num < 0)] ++ ucode r.num.natAbs ++ ucode r.den
def TCS6662 : Prop := ∃ (M : TM) (C B b : Nat), Deterministic M ∧ C ≥ 1 ∧ B≥1 ∧ b≥1 ∧
  ∀ N ≥ 2, ∀ s ≥ 2, s ≤ N → ∃ (m : Nat) (A : V m → V N → ℚ) (r : Result),
    1 ≤ m ∧ (m : ℝ) ≤ C * s * (1+Real.log ((N : ℝ)/s)) ∧
    M.exec (ucode N ++ ucode s) (fun _ => false) (B*N^b) (initial M)=some r ∧
    r.output = ucode m ++ (List.ofFn fun i => (List.ofFn fun j => ratCode (A i j)).flatten).flatten ∧
    ∀ x : V N → ℝ, (Finset.univ.filter fun j => x j ≠ 0).card ≤ s →
    let y := ∑ i : V m, (∑ j : V N, (A i j : ℝ)*x j)^2
    (2/3 : ℝ)*(∑ j, x j^2) ≤ y ∧ y ≤ (4/3 : ℝ)*(∑ j, x j^2)
def TCS1012 : Prop := ∀ δ R : ℚ, 0<δ → δ<1/2 → 0<R →
  (R : ℝ)<1+δ*Real.logb 2 δ+(1-δ)*Real.logb 2 (1-δ) →
  ∃ (E D : Bits → Bits) (N : Nat → Nat), FP E ∧ FP D ∧ ∀ (m : Nat), m ≥ 1 →
  (m : ℝ) ≥ R*N m ∧ N m ≥ m ∧ (∀ x : Bits, x.length=m → (E x).length=N m) ∧
  (∀ x y : Bits, x.length=m → y.length=m → E x=E y → x=y) ∧
  ∀ y : Bits, y.length=N m → ∃ xs : List Bits, xs.Nodup ∧ D (pair (List.replicate m true) y)=tuple xs ∧
    ∀ x, x ∈ xs ↔ x.length=m ∧ (((E x).zip y).countP (fun p => p.1 != p.2) : ℝ) ≤ δ*N m

abbrev RawQ := Int × Nat
def rawQCode (q : RawQ) := [decide (q.1<0)] ++ codeNat q.1.natAbs ++ codeNat q.2
noncomputable def rawQVal (q : RawQ) : ℝ := (q.1 : ℝ) / q.2
def TCS6574 : Prop := P fun input => ∃ n m : Nat, n ≥ 1 ∧ ∃ A : V (m+1) → V n → V n → RawQ,
  input = codeNat n ++ codeNat m ++ (List.ofFn fun k => (List.ofFn fun i =>
    (List.ofFn fun j => rawQCode (A k i j)).flatten).flatten).flatten ∧
  (∀ k i j, 0 < (A k i j).2 ∧ rawQVal (A k i j) = rawQVal (A k j i)) ∧
  ∃ x : V m → ℝ, ∀ z : V n → ℝ, 0 ≤ ∑ i, ∑ j, z i * z j *
    (rawQVal (A 0 i j) + ∑ k : V m, x k * rawQVal (A k.succ i j))
end AtlasA
end


/-- The TCS-0001 predicate from this collection of definitions. -/
noncomputable def TCS500_A_Foundations := @AtlasA.TCS0001


