-- Prove2me | Definitions.hex_43.hex_cc.Def_P06EdgeLift
-- name    : P06EdgeLift
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:08:20.979542+00:00
-- url     : https://prove2.me/theorems/43cc8f07-aab5-5c82-a740-fc370d948cff
-- title:
--   Rank-one edge gates, source words and a coefficient separator
-- statement:
--   Edges are variables. The allowed sources are edge plus endpoint product and the two endpoint Boolean families. Sparse monomials are edge multisets, with the Boolean rank-one test determined by endpoint supports. The lower bound uses arbitrary words in the same twenty-two input and source symbols of a two-by-three biclique.
-- source:
--   P06 rank-one edge lifting, 12 December 2026, biclique degree overhead and the two-by-three sharpness example.

import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace P06EdgeLift.Biclique
abbrev Edge := ℕ × ℕ
abbrev Term := Multiset Edge
abbrev Graph := ℕ → ℕ → Prop
abbrev Key := Finset (ℕ ⊕ ℕ)

def Rect (G : Graph) := ∀ i j k l, G i j → G k l → G k j → G i l

def Fits (G : Graph) (s : Term) := ∀ e ∈ s, G e.1 e.2

def key (s : Term) : Key :=
  (s.map (fun e => Sum.inl e.1)).toFinset ∪ (s.map (fun e => Sum.inr e.2)).toFinset


/-- A sparse polynomial, with multiplicities interpreted modulo two.
    A Boolean input is specified by its set of active endpoints. -/
def Vanishes (p : List Term) := ∀ s : Key, (p.filter (fun t => decide (key t ⊆ s))).length % 2 = 0

/-- Four genuine input families (left, right, edge and constraint data).
    The grammar below uses only degree-one placeholders for the two
    endpoint Boolean families and the rank-one gate family. -/
structure Env (R : Type) where
  p : ℕ → R
  q : ℕ → R
  u : Edge → R
  g : Edge → R
  bp : ℕ → R
  bq : ℕ → R

def Env.strong {R : Type} [CommRing R] (v : Env R) : Env R :=
  { v with
    g := fun e => v.u e + v.p e.1 * v.q e.2
    bp := fun i => v.p i * v.p i + v.p i
    bq := fun j => v.q j * v.q j + v.q j }

def Env.weak {R : Type} [CommRing R] (v : Env R) : Env R :=
  { v with g := fun _ => 0, bp := fun _ => 0, bq := fun _ => 0 }

/-- The local macros are fixed polynomials, not equations in a quotient. -/
inductive Move where
  | dup (e : Edge)
  | swap (i j k l : ℕ)
  | path (i j k l : ℕ)

def Move.legal (G : Graph) : Move → Prop
  | .dup e => G e.1 e.2
  | .swap i j k l | .path i j k l => G i j ∧ G k l ∧ G i l ∧ G k j

def Move.degree : Move → ℕ
  | .dup _ | .swap .. => 2
  | .path .. => 3

def boolPoly {R : Type} [CommRing R] (v : Env R) (e : Edge) : R :=
  v.g e * v.g e + v.g e + v.bp e.1 * v.bq e.2 + v.q e.2 * v.bp e.1 + v.p e.1 * v.bq e.2

def swapPoly {R : Type} [CommRing R] (v : Env R) (a b c d : Edge) : R :=
  v.u a*v.g b+v.g a*v.u b+v.g a*v.g b + (v.u c*v.g d+v.g c*v.u d+v.g c*v.g d)

def Move.eval {R : Type} [CommRing R] (v : Env R) : Move → R
  | .dup e => boolPoly v e
  | .swap i j k l => swapPoly v (i,j) (k,l) (i,l) (k,j)
  | .path i j k l => swapPoly v (i,j) (k,l) (i,l) (k,j) * (1+v.u (i,l)) +
      v.u (k,j) * boolPoly v (i,l)

abbrev ProofTerm := Term × Move

def Allowed (G : Graph) (d : ℕ) (w : List ProofTerm) :=
  ∀ m ∈ w, Fits G m.1 ∧ m.2.legal G ∧ m.1.card + m.2.degree ≤ d

def value {R : Type} [CommRing R] (v : Env R) (s : Term) := (s.map v.u).prod

def run {R : Type} [CommRing R] (v : Env R) (w : List ProofTerm) :=
  (w.map (fun m => value v m.1 * m.2.eval v)).sum

def Upper := ∀ (G : Graph) (d : ℕ) (p : List Term), Rect G →
    (∀ s ∈ p, Fits G s ∧ s.card ≤ d) → Vanishes p →
    ∃ w : List ProofTerm, Allowed G (d+1) w ∧ w.length ≤ 4*p.length*d ∧
    ∀ (R : Type) [CommRing R] [CharP R 2] (v : Env R),
      run v.weak w = 0 ∧ run v.strong w = (p.map (value v)).sum
end P06EdgeLift.Biclique

namespace P06EdgeLift
inductive K23Atom where
  | p0
  | p1
  | q0
  | q1
  | q2
  | u00
  | u01
  | u02
  | u10
  | u11
  | u12
  | g00
  | g01
  | g02
  | g10
  | g11
  | g12
  | bp0
  | bp1
  | bq0
  | bq1
  | bq2
  deriving DecidableEq
def isK23Source : K23Atom → Prop
  | .g00 | .g01 | .g02 | .g10 | .g11 | .g12 => True
  | .bp0 | .bp1 | .bq0 | .bq1 | .bq2 => True
  | _ => False
def k23Atoms : List K23Atom :=
  [.p0, .p1, .q0, .q1, .q2, .u00, .u01, .u02, .u10, .u11, .u12,
   .g00, .g01, .g02, .g10, .g11, .g12, .bp0, .bp1, .bq0, .bq1, .bq2]

def k23AtomAt (i : Nat) : K23Atom := k23Atoms[i]?.getD .p0

def multisetsBound : Nat → Nat → Nat → List (List K23Atom)
  | _, _, 0 => [[]]
  | bound, start, k + 1 =>
      (List.range (bound - start)).flatMap fun offset =>
        (multisetsBound bound (start + offset) k).map
          fun w => k23AtomAt (start + offset) :: w
def dualGroupWords (largest : Nat) : List (List K23Atom) :=
  [[k23AtomAt largest]] ++
    ((multisetsBound (largest + 1) 0 1).map fun w => w ++ [k23AtomAt largest]) ++
    ((multisetsBound (largest + 1) 0 2).map fun w => w ++ [k23AtomAt largest])

def encodeExponents : List Nat → Nat
  | [] => 0
  | a :: rest => a + 9 * encodeExponents rest

def dualExponentPoints : List (List Nat) :=
  [[1,2,1,1,1,0,0,0,0,0,0],
   [0,2,0,1,1,1,0,0,0,0,0],
   [0,2,1,0,1,0,1,0,0,0,0],
   [0,2,1,1,0,0,0,1,0,0,0],
   [1,1,0,1,1,0,0,0,1,0,0],
   [0,1,0,0,1,0,1,0,1,0,0],
   [0,1,0,1,0,0,0,1,1,0,0],
   [1,1,1,0,1,0,0,0,0,1,0],
   [0,1,0,0,1,1,0,0,0,1,0],
   [0,1,1,0,0,0,0,1,0,1,0],
   [1,0,0,0,1,0,0,0,1,1,0],
   [0,0,0,0,0,0,0,1,1,1,0],
   [1,1,1,1,0,0,0,0,0,0,1],
   [0,1,0,1,0,1,0,0,0,0,1],
   [0,1,1,0,0,0,1,0,0,0,1],
   [1,0,0,1,0,0,0,0,1,0,1],
   [0,0,0,0,0,0,1,0,1,0,1],
   [1,0,1,0,0,0,0,0,0,1,1],
   [0,0,0,0,0,1,0,0,0,1,1]]

def dualExponentCodes : List Nat := dualExponentPoints.map encodeExponents

def atomMonomialCodes : K23Atom → List Nat
  | .p0 => [1]
  | .p1 => [9]
  | .q0 => [81]
  | .q1 => [729]
  | .q2 => [6561]
  | .u00 => [59049]
  | .u01 => [531441]
  | .u02 => [4782969]
  | .u10 => [43046721]
  | .u11 => [387420489]
  | .u12 => [3486784401]
  | .g00 => [59049, 82]
  | .g01 => [531441, 730]
  | .g02 => [4782969, 6562]
  | .g10 => [43046721, 90]
  | .g11 => [387420489, 738]
  | .g12 => [3486784401, 6570]
  | .bp0 => [2, 1]
  | .bp1 => [18, 9]
  | .bq0 => [162, 81]
  | .bq1 => [1458, 729]
  | .bq2 => [13122, 6561]

def expandK23Word : List K23Atom → List Nat
  | [] => [0]
  | a :: w =>
      (atomMonomialCodes a).flatMap fun x =>
        (expandK23Word w).map fun y => x + y

def xorFold (bits : List Bool) : Bool := bits.foldr xor false
def dualWordValue (w : List K23Atom) : Bool :=
  (expandK23Word w).foldr
    (fun code parity => xor (code ∈ dualExponentCodes) parity) false
def dualGroupReplay (largest : Nat) : Bool :=
  (dualGroupWords largest).all fun w => !(dualWordValue w)
def CanonicalSourceWord (w : List K23Atom) : Prop :=
  ∃ i : Fin 11, w ∈ dualGroupWords (i.val + 11) ∧
    w.length ≤ 3 ∧ ∃ a ∈ w, isK23Source a

def dualSourceValue : List (List K23Atom) → Bool
  | [] => false
  | w :: ws => xor (dualWordValue w) (dualSourceValue ws)
def k23TargetWordTerms : List (List K23Atom) :=
  [[.u00, .u01, .u12], [.u00, .u11, .u12]]

def ordinaryExpansion (cert : List (List K23Atom)) : List Nat :=
  cert.flatMap expandK23Word

def coefficientParity (terms : List Nat) (code : Nat) : Bool :=
  xorFold (terms.map fun t => decide (t = code))

def coefficientwiseEqual (p q : List Nat) : Prop :=
  ∀ code, coefficientParity p code = coefficientParity q code

def coefficientDual (terms : List Nat) : Bool :=
  xorFold (dualExponentCodes.map fun code => coefficientParity terms code)

def directPolynomialDual (terms : List Nat) : Bool :=
  xorFold (terms.map fun code => decide (code ∈ dualExponentCodes))
structure K23DualReplay : Prop where
  group11 : dualGroupReplay 11 = true
  group12 : dualGroupReplay 12 = true
  group13 : dualGroupReplay 13 = true
  group14 : dualGroupReplay 14 = true
  group15 : dualGroupReplay 15 = true
  group16 : dualGroupReplay 16 = true
  group17 : dualGroupReplay 17 = true
  group18 : dualGroupReplay 18 = true
  group19 : dualGroupReplay 19 = true
  group20 : dualGroupReplay 20 = true
  group21 : dualGroupReplay 21 = true

/-- Interpret all genuine edge and endpoint Boolean sources in a common
    commutative algebra. The underlying 11 inputs are unrestricted. -/
def actual {R : Type} [CommRing R] (f : K23Atom → R) : K23Atom → R
  | .g00 => f .u00 + f .p0 * f .q0
  | .g01 => f .u01 + f .p0 * f .q1
  | .g02 => f .u02 + f .p0 * f .q2
  | .g10 => f .u10 + f .p1 * f .q0
  | .g11 => f .u11 + f .p1 * f .q1
  | .g12 => f .u12 + f .p1 * f .q2
  | .bp0 => f .p0 * f .p0 + f .p0
  | .bp1 => f .p1 * f .p1 + f .p1
  | .bq0 => f .q0 * f .q0 + f .q0
  | .bq1 => f .q1 * f .q1 + f .q1
  | .bq2 => f .q2 * f .q2 + f .q2
  | a => f a

def formula {R : Type} [CommRing R] (f : K23Atom → R) (w : List (List K23Atom)) : R :=
  (w.map fun t => (t.map (actual f)).prod).sum

def Lower := ∀ w : List (List K23Atom),
    (∀ t ∈ w, t.length ≤ 3 ∧ ∃ a ∈ t, isK23Source a) →
    ¬ (∀ (R : Type) [CommRing R] [CharP R 2] (f : K23Atom → R),
      formula f w = f .u00*f .u01*f .u12+f .u00*f .u11*f .u12)

open Biclique in
def Cubic := ∃ w : List ProofTerm, Allowed (fun i j => i<2 ∧ j<3) 4 w ∧
  ∀ (R : Type) [CommRing R] [CharP R 2] (v : Env R),
    run v.weak w = 0 ∧ run v.strong w =
      v.u (0,0)*v.u (0,1)*v.u (1,2)+v.u (0,0)*v.u (1,1)*v.u (1,2)
end P06EdgeLift


