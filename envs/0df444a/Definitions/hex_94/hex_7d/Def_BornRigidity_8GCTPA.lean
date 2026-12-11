-- Prove2me | Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA
-- name    : BornRigidity_8GCTPA
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T02:30:36.299565+00:00
-- url     : https://prove2.me/theorems/947d7ff4-44ab-514d-a6dc-3fc2a2368727
-- title:
--   Core Lean 4 Definitions for Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and A
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above** (`ARR-2026-0DZQ2WNKPW8GCTPA`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/BornRigidity.lean` ([AIRR.SCIENCE record `ARR-2026-0DZQ2WNKPW8GCTPA`](https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean (definitions)

/-
  BornRigidity.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-0DZQ2WNKPW8GCTPA (v2):
  "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace
   Rank-One POVM Orbits in Dimension Five and Above"

  Zero sorry, zero warnings (-DwarningAsError=true), zero native_decide,
  zero custom axioms. Every theorem is kernel-checked in pure Lean 4.36.0.
-/

namespace BornRigidity

/-! ## 1. Structural reduced rational arithmetic (kernel-reducible, zero Mathlib) -/

structure Q where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

/-- Structurally recursive Euclidean gcd (reduces cleanly inside the Lean kernel). -/
def gcdFuel : Nat -> Nat -> Nat -> Nat
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => gcdFuel fuel b (a % b)

def qNorm (n : Int) (d : Nat) : Q :=
  if d == 0 then ⟨0, 1⟩
  else
    let g := gcdFuel 256 n.natAbs d
    if g == 0 then ⟨0, 1⟩ else ⟨n / (g : Int), d / g⟩

def qOfNat (n : Nat) : Q := ⟨(n : Int), 1⟩
def qAdd (a b : Q) : Q := qNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
def qSub (a b : Q) : Q := qNorm (a.num * (b.den : Int) - b.num * (a.den : Int)) (a.den * b.den)
def qMul (a b : Q) : Q := qNorm (a.num * b.num) (a.den * b.den)
def qDiv (a b : Q) : Q :=
  if b.num >= 0 then qNorm (a.num * (b.den : Int)) (a.den * b.num.natAbs)
  else qNorm (-(a.num * (b.den : Int))) (a.den * b.num.natAbs)

def qLe (a b : Q) : Bool := decide (a.num * (b.den : Int) <= b.num * (a.den : Int))
def qLt (a b : Q) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))

/-! ## 2. Exact binomials and core combinatorial/algebraic identities -/

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-! ## 3. Global equal-trace optimality in all dimensions d >= 5 (Theorem 5.2) -/

/-! ## 4. Structurally recursive exact rational Legendre & Jacobi recurrences -/

def legendreAux (x : Q) : Nat -> Nat -> Q -> Q -> List Q
  | 0, _, _, pCurr => [pCurr]
  | fuel + 1, n, pPrev, pCurr =>
    let num1 := qMul (qMul (qOfNat (2 * n + 1)) x) pCurr
    let num2 := qMul (qOfNat n) pPrev
    let pNext := qDiv (qSub num1 num2) (qOfNat (n + 1))
    pCurr :: legendreAux x fuel (n + 1) pCurr pNext

def legendreSeq (x : Q) (kMax : Nat) : List Q :=
  match kMax with
  | 0 => [qOfNat 1]
  | k' + 1 => qOfNat 1 :: legendreAux x k' 1 (qOfNat 1) x

def stepContiguous (dim : Nat) (oneMinusT : Q) : Nat -> List Q -> List Q
  | _, [] => []
  | _, [_] => []
  | k, a :: b :: rest =>
    let coeff := qNorm ((dim - 2 : Nat) : Int) (2 * k + dim - 1)
    let val := qDiv (qMul coeff (qSub a b)) oneMinusT
    val :: stepContiguous dim oneMinusT (k + 1) (b :: rest)

def qSeqDim3 (t : Q) (kMax : Nat) : List Q :=
  let x := qSub (qMul (qOfNat 2) t) (qOfNat 1)
  let oneMinusT := qSub (qOfNat 1) t
  stepContiguous 3 oneMinusT 0 (legendreSeq x (kMax + 1))

def qSeqDim4 (t : Q) (kMax : Nat) : List Q :=
  let oneMinusT := qSub (qOfNat 1) t
  stepContiguous 4 oneMinusT 0 (qSeqDim3 t (kMax + 1))

def gSimp4Seq (kMax : Nat) : List Q :=
  let t := qNorm 1 16
  let qs := qSeqDim4 t kMax
  qs.map fun q => qMul (qNorm 16 5) (qAdd (qOfNat 1) (qMul (qOfNat 4) q))

def gSimp3Seq (kMax : Nat) : List Q :=
  let t := qNorm 1 9
  let qs := qSeqDim3 t kMax
  qs.map fun q => qMul (qNorm 9 4) (qAdd (qOfNat 1) (qMul (qOfNat 3) q))

def listGetQ : List Q -> Nat -> Q
  | [], _ => qOfNat 0
  | x :: _, 0 => x
  | _ :: rest, i + 1 => listGetQ rest i

/-! ## 5. Exact global solution in dimension d = 4 (Theorem 5.4) -/

/-! ## 6. Dimension d = 3: exact simplex gap and N = 5 witness (Theorem 5.5) -/

/-- Theorem 13: Validity, completeness, and tail constant of the R = 14 integer-Bloch
    Naimark-complement 5-outcome equal-trace tight frame F_{3,5}^* in C^3. -/
def witnessVecs : List (Int × Int × Int) :=
  [(-1, -2, 3), (2, 3, 1), (1, -2, -3), (1, 3, -2), (-3, -2, 1)]

def dot3 (a b : Int × Int × Int) : Int :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def witnessPairDots : List Int :=
  let v := witnessVecs
  [ dot3 (v.getD 0 (0,0,0)) (v.getD 1 (0,0,0)),
    dot3 (v.getD 0 (0,0,0)) (v.getD 2 (0,0,0)),
    dot3 (v.getD 0 (0,0,0)) (v.getD 3 (0,0,0)),
    dot3 (v.getD 0 (0,0,0)) (v.getD 4 (0,0,0)),
    dot3 (v.getD 1 (0,0,0)) (v.getD 2 (0,0,0)),
    dot3 (v.getD 1 (0,0,0)) (v.getD 3 (0,0,0)),
    dot3 (v.getD 1 (0,0,0)) (v.getD 4 (0,0,0)),
    dot3 (v.getD 2 (0,0,0)) (v.getD 3 (0,0,0)),
    dot3 (v.getD 2 (0,0,0)) (v.getD 4 (0,0,0)),
    dot3 (v.getD 3 (0,0,0)) (v.getD 4 (0,0,0)) ]

def witnessOverlaps : List Q :=
  witnessPairDots.map fun u => qNorm (2 * (14 + u)) (9 * 14)

def witnessCTail : Q :=
  let s := witnessOverlaps.foldl (fun acc t => qAdd acc (qDiv (qOfNat 1) (qSub (qOfNat 1) t))) (qOfNat 0)
  qMul (qNorm 18 25) s

end BornRigidity


