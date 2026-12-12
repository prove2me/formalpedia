-- Prove2me | Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V
-- name    : HeilmannLiebCommutators_991A0V
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T20:03:09.419458+00:00
-- url     : https://prove2.me/theorems/1574cca2-54b1-5220-8189-52095e8a64b8
-- title:
--   Core Lean 4 Definitions for Universal Heilmann-Lieb Matching Factorization, Orthogonal-Unitary Euler-Rolle Interlacing, and Complete Resolution of F
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Heilmann-Lieb Matching Factorization, Orthogonal-Unitary Euler-Rolle Interlacing, and Complete Resolution of Finite Free Commutator Real-Rootedness up to Dimension Six** (`ARR-2026-5PE27FMFNK991A0V`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/HeilmannLiebCommutators.lean` ([AIRR.SCIENCE record `ARR-2026-5PE27FMFNK991A0V`](https://airr.science/papers/ARR-2026-5PE27FMFNK991A0V/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Heilmann-Lieb Matching Factorization, Orthogonal-Unitary Euler-Rolle Interlacing, and Complete Resolution of Finite Free Commutator Real-Rootedness up", AIRR.SCIENCE record ARR-2026-5PE27FMFNK991A0V, https://airr.science/papers/ARR-2026-5PE27FMFNK991A0V/ — src/lean/HeilmannLiebCommutators.lean (definitions)

/-
  HeilmannLiebCommutators.lean
  Zero-import (Init-only) constructive Lean 4.36.0 formalization of:
    1. Heilmann-Lieb Matching Polynomial Identities, Leading-Degree Descent & Cycle Collapse (Thms 1-11)
    2. Selberg Constants for Haar U(d) and O(d), Euler-Rolle Interlacing, & Clausen-Legendre Boundary (Thms 12-20)
    3. Universal Real-Rootedness of Finite Free Commutators for d = 4, 5, 6 (Conjecture 5.3) (Thms 21-45)
       including Constructive Integer-Schur-Complement Gram PSD Certification & Constructive Int Ring Engine.
  Guaranteed: 0 sorry, 0 grind, 0 Classical.choice, -DwarningAsError=true.
-/

namespace HeilmannLiebCommutators

-- ============================================================================
-- SECTION 0A: CONSTRUCTIVE INT ARITHMETIC & SCHUR-COMPLEMENT GRAM PSD ENGINE
-- ============================================================================

/-- Exact integer dot product of two equal-length lists. -/
def dot : List Int → List Int → Int
  | [], [] => 0
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

/-- Exact integer quadratic form `v^T G v = ∑_i v_i * dot(G_i, v)`. -/
def quadFormAux : List (List Int) → List Int → List Int → Int
  | [], [], _ => 0
  | row :: rows, vi :: vs, v => vi * dot row v + quadFormAux rows vs v
  | _, _, _ => 0

def quadForm (G : List (List Int)) (v : List Int) : Int :=
  quadFormAux G v v

/-- Strip first column of a matrix, returning `(firstCol, submatrix)`. -/
def splitFirstCol : List (List Int) → Option (List Int × List (List Int))
  | [] => some ([], [])
  | [] :: _ => none
  | (c :: row) :: rest =>
    match splitFirstCol rest with
    | none => none
    | some (col, sub) => some (c :: col, row :: sub)

/-- Exact division-free integer Schur complement: `S_{ij} = a * C_{ij} - b_i * b_j`. -/
def schurRow (a bi : Int) : List Int → List Int → List Int
  | [], [] => []
  | bj :: bs, cij :: cs => (a * cij - bi * bj) :: schurRow a bi bs cs
  | _, _ => []

def schurMatFull (a : Int) (bFull : List Int) : List Int → List (List Int) → List (List Int)
  | [], [] => []
  | bi :: bs, row :: rows => schurRow a bi bFull row :: schurMatFull a bFull bs rows
  | _, _ => []

/-- Exact Bareiss-divided integer Schur complement: `S_{ij} = (a * C_{ij} - b_i * b_j) / prev`. -/
def schurRowDiv (a prev bi : Int) : List Int → List Int → List Int
  | [], [] => []
  | bj :: bs, cij :: cs => ((a * cij - bi * bj) / prev) :: schurRowDiv a prev bi bs cs
  | _, _ => []

def schurMatDiv (a prev : Int) (bFull : List Int) : List Int → List (List Int) → List (List Int)
  | [], [] => []
  | bi :: bs, row :: rows => schurRowDiv a prev bi bFull row :: schurMatDiv a prev bFull bs rows
  | _, _ => []

def scaleRow (k : Int) (row : List Int) : List Int := row.map (k * ·)
def scaleMat (k : Int) (M : List (List Int)) : List (List Int) := M.map (scaleRow k)

/-- Zero-axiom constructive Int / List Int / Matrix Int boolean equality. -/
def intEq : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.beq m n
  | .negSucc m, .negSucc n => Nat.beq m n
  | _, _ => false

def listIntEq : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => intEq x y && listIntEq xs ys
  | _, _ => false

def matIntEq : List (List Int) → List (List Int) → Bool
  | [], [] => true
  | r :: rs, s :: ss => listIntEq r s && matIntEq rs ss
  | _, _ => false

def intNonneg : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

def intPos : Int → Bool
  | .ofNat (_ + 1) => true
  | _ => false

/-- Constructive structurally-recursive Bareiss-divided integer Schur-complement PD check. -/
def isIntPDBareiss : Nat → Int → List (List Int) → Bool
  | 0, _, _ => false
  | _, _, [] => true
  | _ + 1, _, [] :: _ => false
  | fuel + 1, prev, (a :: b) :: rest =>
    match intPos a && intPos prev with
    | false => false
    | true =>
      match splitFirstCol rest with
      | none => false
      | some (col, sub) =>
        match listIntEq col b && Nat.beq b.length sub.length with
        | false => false
        | true =>
          let sFull := schurMatFull a b b sub
          let sDiv := schurMatDiv a prev b b sub
          match matIntEq (scaleMat prev sDiv) sFull with
          | true => isIntPDBareiss fuel a sDiv
          | false => false

def isIntPD (G : List (List Int)) : Bool := isIntPDBareiss (G.length + 1) 1 G

/-- Check that every row in `G` has length `n` (zero-axiom structural recursion). -/
def allRowsLen (n : Nat) : List (List Int) → Bool
  | [] => true
  | r :: rs => Nat.beq r.length n && allRowsLen n rs

def isSquareMat (n : Nat) (G : List (List Int)) : Bool :=
  Nat.beq G.length n && allRowsLen n G

-- ============================================================================
-- SECTION 0B: CONSTRUCTIVE MULTIVARIATE INT RING NORMALIZER (ZERO CLASSICAL.CHOICE)
-- ============================================================================

/-- Multivariate integer polynomial expressions in variables `0, 1, 2, ...`. -/
inductive PExpr where
  | c : Int → PExpr
  | v : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr
  | pow : PExpr → Nat → PExpr

def evalE (env : Nat → Int) : PExpr → Int
  | .c k => k
  | .v i => env i
  | .add a b => evalE env a + evalE env b
  | .sub a b => evalE env a - evalE env b
  | .neg a => -(evalE env a)
  | .mul a b => evalE env a * evalE env b
  | .pow a n => (evalE env a) ^ n

/-- A monomial is a sorted list of variable indices (with repetition for powers). -/
def evalMon (env : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: is => env i * evalMon env is

def insertVar (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertVar x ys

def mergeMon : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => insertVar x (mergeMon xs ys)

def cmpMon : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match Nat.blt x y with
    | true => .lt
    | false =>
      match Nat.beq x y with
      | true => cmpMon xs ys
      | false => .gt

/-- Sparse canonical multivariate polynomial: list of `(coeff, sortedVarList)`. -/
def evalMP (env : Nat → Int) : List (Int × List Nat) → Int
  | [] => 0
  | (c, m) :: ts => c * evalMon env m + evalMP env ts

def insertTerm (c : Int) (m : List Nat) : List (Int × List Nat) → List (Int × List Nat)
  | [] => match intEq c 0 with | true => [] | false => [(c, m)]
  | (c', m') :: ts =>
    match cmpMon m m' with
    | .lt => match intEq c 0 with | true => (c', m') :: ts | false => (c, m) :: (c', m') :: ts
    | .eq =>
      let s := c + c'
      match intEq s 0 with | true => ts | false => (s, m') :: ts
    | .gt => (c', m') :: insertTerm c m ts

def addMP : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | [], q => q
  | (c, m) :: ts, q => insertTerm c m (addMP ts q)

def negMP (p : List (Int × List Nat)) : List (Int × List Nat) :=
  p.map (fun (c, m) => (-c, m))

def mulTermMP (c : Int) (m : List Nat) : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | (c', m') :: ts => insertTerm (c * c') (mergeMon m m') (mulTermMP c m ts)

def mulMP : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | [], _ => []
  | (c, m) :: ts, q => addMP (mulTermMP c m q) (mulMP ts q)

def powMP (p : List (Int × List Nat)) : Nat → List (Int × List Nat)
  | 0 => [(1, [])]
  | n + 1 => mulMP (powMP p n) p

def normE : PExpr → List (Int × List Nat)
  | .c k => match intEq k 0 with | true => [] | false => [(k, [])]
  | .v i => [(1, [i])]
  | .add a b => addMP (normE a) (normE b)
  | .sub a b => addMP (normE a) (negMP (normE b))
  | .neg a => negMP (normE a)
  | .mul a b => mulMP (normE a) (normE b)
  | .pow a n => powMP (normE a) n

/-- Sugar helpers for concise PExpr construction. -/
abbrev peAdd (a b : PExpr) : PExpr := .add a b
abbrev peSub (a b : PExpr) : PExpr := .sub a b
abbrev peMul (a b : PExpr) : PExpr := .mul a b
abbrev peSq (a : PExpr) : PExpr := .mul a a
abbrev pePow (a : PExpr) (n : Nat) : PExpr := .pow a n

/-- Evaluate `quadForm G (vExprs)` symbolically as a `PExpr`! -/
def dotE : List Int → List PExpr → PExpr
  | [], [] => .c 0
  | c :: cs, e :: es => .add (.mul (.c c) e) (dotE cs es)
  | _, _ => .c 0

def quadFormAuxE : List (List Int) → List PExpr → List PExpr → PExpr
  | [], [], _ => .c 0
  | row :: rows, ei :: es, v => .add (.mul ei (dotE row v)) (quadFormAuxE rows es v)
  | _, _, _ => .c 0

def quadFormE (G : List (List Int)) (v : List PExpr) : PExpr :=
  quadFormAuxE G v v

-- ============================================================================
-- SECTION 1: HEILMANN-LIEB MATCHING POLYNOMIALS, DESCENT & CYCLE COLLAPSE
-- ============================================================================

def M1_4 (a1 a2 a3 a4 : Int) : Int :=
  (a1-a2)*(a1-a2) + (a1-a3)*(a1-a3) + (a1-a4)*(a1-a4) +
  (a2-a3)*(a2-a3) + (a2-a4)*(a2-a4) + (a3-a4)*(a3-a4)

def M2_4 (a1 a2 a3 a4 : Int) : Int :=
  (a1-a2)*(a1-a2)*(a3-a4)*(a3-a4) +
  (a1-a3)*(a1-a3)*(a2-a4)*(a2-a4) +
  (a1-a4)*(a1-a4)*(a2-a3)*(a2-a3)

def M2_5 (a1 a2 a3 a4 a5 : Int) : Int :=
  M2_4 a2 a3 a4 a5 + M2_4 a1 a3 a4 a5 + M2_4 a1 a2 a4 a5 +
  M2_4 a1 a2 a3 a5 + M2_4 a1 a2 a3 a4

def M2_6 (a1 a2 a3 a4 a5 a6 : Int) : Int :=
  M2_4 a1 a2 a3 a4 + M2_4 a1 a2 a3 a5 + M2_4 a1 a2 a3 a6 +
  M2_4 a1 a2 a4 a5 + M2_4 a1 a2 a4 a6 + M2_4 a1 a2 a5 a6 +
  M2_4 a1 a3 a4 a5 + M2_4 a1 a3 a4 a6 + M2_4 a1 a3 a5 a6 +
  M2_4 a1 a4 a5 a6 + M2_4 a2 a3 a4 a5 + M2_4 a2 a3 a4 a6 +
  M2_4 a2 a3 a5 a6 + M2_4 a2 a4 a5 a6 + M2_4 a3 a4 a5 a6

def M3_6 (a1 a2 a3 a4 a5 a6 : Int) : Int :=
  (a1-a2)*(a1-a2) * M2_4 a3 a4 a5 a6 +
  (a1-a3)*(a1-a3) * M2_4 a2 a4 a5 a6 +
  (a1-a4)*(a1-a4) * M2_4 a2 a3 a5 a6 +
  (a1-a5)*(a1-a5) * M2_4 a2 a3 a4 a6 +
  (a1-a6)*(a1-a6) * M2_4 a2 a3 a4 a5

-- Closed zero-let symbolic builders matching the Int definitions above!
abbrev M1_4E (a1 a2 a3 a4 : PExpr) : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd (peSq (peSub a1 a2)) (peSq (peSub a1 a3)))
                             (peSq (peSub a1 a4))) (peSq (peSub a2 a3)))
               (peSq (peSub a2 a4))) (peSq (peSub a3 a4))

abbrev M2_4E (a1 a2 a3 a4 : PExpr) : PExpr :=
  peAdd (peAdd (peMul (peMul (peMul (peSub a1 a2) (peSub a1 a2)) (peSub a3 a4)) (peSub a3 a4))
               (peMul (peMul (peMul (peSub a1 a3) (peSub a1 a3)) (peSub a2 a4)) (peSub a2 a4)))
        (peMul (peMul (peMul (peSub a1 a4) (peSub a1 a4)) (peSub a2 a3)) (peSub a2 a3))

abbrev M2_5E (a1 a2 a3 a4 a5 : PExpr) : PExpr :=
  peAdd (peAdd (peAdd (peAdd (M2_4E a2 a3 a4 a5) (M2_4E a1 a3 a4 a5))
                      (M2_4E a1 a2 a4 a5))
               (M2_4E a1 a2 a3 a5))
        (M2_4E a1 a2 a3 a4)

abbrev M2_6E (a1 a2 a3 a4 a5 a6 : PExpr) : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd
    (M2_4E a1 a2 a3 a4) (M2_4E a1 a2 a3 a5)) (M2_4E a1 a2 a3 a6))
    (M2_4E a1 a2 a4 a5)) (M2_4E a1 a2 a4 a6)) (M2_4E a1 a2 a5 a6))
    (M2_4E a1 a3 a4 a5)) (M2_4E a1 a3 a4 a6)) (M2_4E a1 a3 a5 a6))
    (M2_4E a1 a4 a5 a6)) (M2_4E a2 a3 a4 a5)) (M2_4E a2 a3 a4 a6))
    (M2_4E a2 a3 a5 a6)) (M2_4E a2 a4 a5 a6)) (M2_4E a3 a4 a5 a6)

abbrev M3_6E (a1 a2 a3 a4 a5 a6 : PExpr) : PExpr :=
  peAdd (peAdd (peAdd (peAdd
    (peMul (peSq (peSub a1 a2)) (M2_4E a3 a4 a5 a6))
    (peMul (peSq (peSub a1 a3)) (M2_4E a2 a4 a5 a6)))
    (peMul (peSq (peSub a1 a4)) (M2_4E a2 a3 a5 a6)))
    (peMul (peSq (peSub a1 a5)) (M2_4E a2 a3 a4 a6)))
    (peMul (peSq (peSub a1 a6)) (M2_4E a2 a3 a4 a5))

def mkEnv6 (a1 a2 a3 a4 a5 a6 : Int) : Nat → Int
  | 0 => a1 | 1 => a2 | 2 => a3 | 3 => a4 | 4 => a5 | 5 => a6 | _ => 0

def psumE (k : Nat) : List PExpr → PExpr
  | [] => .c 0
  | x :: xs => xs.foldl (fun acc y => peAdd acc (pePow y k)) (pePow x k)

abbrev negSum3 : PExpr := PExpr.neg (peAdd (peAdd (.v 0) (.v 1)) (.v 2))
abbrev negSum4 : PExpr := PExpr.neg (peAdd (peAdd (peAdd (.v 0) (.v 1)) (.v 2)) (.v 3))
abbrev negSum5 : PExpr := PExpr.neg (peAdd (peAdd (peAdd (peAdd (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4))

def e01L : PExpr := M1_4E (.v 0) (.v 1) (.v 2) negSum3
def e01R : PExpr := peMul (.c 4) (peAdd (peAdd (peAdd (peSq (.v 0)) (peSq (.v 1))) (peSq (.v 2))) (peSq negSum3))

def e02L : PExpr := peMul (.c 2) (M2_4E (.v 0) (.v 1) (.v 2) negSum3)
def e02R : PExpr :=
  peSub (peMul (.c 7) (peSq (psumE 2 [.v 0, .v 1, .v 2, negSum3])))
        (peMul (.c 12) (psumE 4 [.v 0, .v 1, .v 2, negSum3]))

def sqdiff_eL : PExpr := peSq (peSub (.v 0) (.v 1))
def sqdiff_eR : PExpr := peAdd (peSub (pePow (.v 0) 2) (peMul (peMul (.c 2) (.v 0)) (.v 1))) (pePow (.v 1) 2)

def quartdiff_eL : PExpr := peSq (peSq (peSub (.v 0) (.v 1)))
def quartdiff_eR : PExpr :=
  peAdd (peSub (peAdd (peSub (pePow (.v 0) 4) (peMul (peMul (.c 4) (pePow (.v 0) 3)) (.v 1)))
                      (peMul (peMul (.c 6) (pePow (.v 0) 2)) (pePow (.v 1) 2)))
               (peMul (peMul (.c 4) (.v 0)) (pePow (.v 1) 3)))
        (pePow (.v 1) 4)

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

def sumSqList : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqList xs

def sumPairsList : List Int → Int
  | [] => 0
  | x :: xs => x * sumList xs + sumPairsList xs

def p1L : List Int → Int
  | [] => 0
  | x :: xs => x + p1L xs

def p2L : List Int → Int
  | [] => 0
  | x :: xs => x^2 + p2L xs

def p3L : List Int → Int
  | [] => 0
  | x :: xs => x^3 + p3L xs

def p4L : List Int → Int
  | [] => 0
  | x :: xs => x^4 + p4L xs

def sumQuartFrom (x : Int) : List Int → Int
  | [] => 0
  | y :: ys => ((x - y) * (x - y)) * ((x - y) * (x - y)) + sumQuartFrom x ys

def sumQuartDiff : List Int → Int
  | [] => 0
  | x :: xs => sumQuartFrom x xs + sumQuartDiff xs

def sqlinL : PExpr := peSq (peAdd (peMul (.v 0) (pePow (.v 1) 2)) (.v 2))
def sqlinR : PExpr :=
  peAdd (peAdd (peMul (peSq (.v 0)) (pePow (.v 1) 4)) (peMul (peMul (.c 2) (.v 0)) (peMul (pePow (.v 1) 2) (.v 2)))) (peSq (.v 2))

def e05L : PExpr := peMul (.c 3) (M3_6E (.v 0) (.v 1) (.v 2) (.neg (.v 0)) (.neg (.v 1)) (.neg (.v 2)))
def e05R : PExpr :=
  peAdd (peSub (peSub (peMul (.c 18) (pePow (psumE 2 [.v 0, .v 1, .v 2, .neg (.v 0), .neg (.v 1), .neg (.v 2)]) 3))
                      (peMul (peMul (.c 96) (psumE 2 [.v 0, .v 1, .v 2, .neg (.v 0), .neg (.v 1), .neg (.v 2)]))
                             (psumE 4 [.v 0, .v 1, .v 2, .neg (.v 0), .neg (.v 1), .neg (.v 2)])))
               (peMul (.c 38) (pePow (psumE 3 [.v 0, .v 1, .v 2, .neg (.v 0), .neg (.v 1), .neg (.v 2)]) 2)))
        (peMul (.c 120) (psumE 6 [.v 0, .v 1, .v 2, .neg (.v 0), .neg (.v 1), .neg (.v 2)]))

def e09L : PExpr :=
  peSub (M2_4E (.v 0) (.v 1) (.v 2) (.v 3))
        (peMul (peMul (.v 3) (.v 3))
          (peAdd (peAdd (peSq (peSub (.v 0) (.v 1))) (peSq (peSub (.v 0) (.v 2)))) (peSq (peSub (.v 1) (.v 2)))))
def e09R : PExpr :=
  peAdd
    (peMul (peMul (.c (-2)) (.v 3))
      (peAdd (peAdd (peMul (peSq (peSub (.v 0) (.v 1))) (.v 2)) (peMul (peSq (peSub (.v 0) (.v 2))) (.v 1)))
             (peMul (peSq (peSub (.v 1) (.v 2))) (.v 0))))
    (peAdd (peAdd (peMul (peMul (peSq (peSub (.v 0) (.v 1))) (.v 2)) (.v 2))
                  (peMul (peMul (peSq (peSub (.v 0) (.v 2))) (.v 1)) (.v 1)))
           (peMul (peMul (peSq (peSub (.v 1) (.v 2))) (.v 0)) (.v 0)))

def e10L : PExpr :=
  peSub (M2_5E (.v 0) (.v 1) (.v 2) (.v 3) (.v 4))
        (peMul (peMul (peMul (.c 2) (.v 4)) (.v 4)) (M1_4E (.v 0) (.v 1) (.v 2) (.v 3)))
def e10R : PExpr :=
  peAdd (peAdd (M2_4E (.v 0) (.v 1) (.v 2) (.v 3))
    (peMul (peMul (.c (-2)) (.v 4))
      (peAdd (peAdd (peAdd (peAdd (peAdd
        (peMul (peSq (peSub (.v 0) (.v 1))) (peAdd (.v 2) (.v 3)))
        (peMul (peSq (peSub (.v 0) (.v 2))) (peAdd (.v 1) (.v 3))))
        (peMul (peSq (peSub (.v 0) (.v 3))) (peAdd (.v 1) (.v 2))))
        (peMul (peSq (peSub (.v 1) (.v 2))) (peAdd (.v 0) (.v 3))))
        (peMul (peSq (peSub (.v 1) (.v 3))) (peAdd (.v 0) (.v 2))))
        (peMul (peSq (peSub (.v 2) (.v 3))) (peAdd (.v 0) (.v 1))))))
    (peAdd (peAdd (peAdd (peAdd (peAdd
      (peMul (peSq (peSub (.v 0) (.v 1))) (peAdd (peSq (.v 2)) (peSq (.v 3))))
      (peMul (peSq (peSub (.v 0) (.v 2))) (peAdd (peSq (.v 1)) (peSq (.v 3)))))
      (peMul (peSq (peSub (.v 0) (.v 3))) (peAdd (peSq (.v 1)) (peSq (.v 2)))))
      (peMul (peSq (peSub (.v 1) (.v 2))) (peAdd (peSq (.v 0)) (peSq (.v 3)))))
      (peMul (peSq (peSub (.v 1) (.v 3))) (peAdd (peSq (.v 0)) (peSq (.v 2)))))
      (peMul (peSq (peSub (.v 2) (.v 3))) (peAdd (peSq (.v 0)) (peSq (.v 1)))))

abbrev cyc4Term (x y z w : PExpr) : PExpr :=
  peMul (peMul (peMul (peSub x y) (peSub y z)) (peSub z w)) (peSub w x)

def e11L : PExpr :=
  .neg (peAdd (peAdd (peAdd (peAdd (peAdd
    (cyc4Term (.v 0) (.v 1) (.v 2) (.v 3)) (cyc4Term (.v 0) (.v 1) (.v 3) (.v 2)))
    (cyc4Term (.v 0) (.v 2) (.v 1) (.v 3))) (cyc4Term (.v 0) (.v 2) (.v 3) (.v 1)))
    (cyc4Term (.v 0) (.v 3) (.v 1) (.v 2))) (cyc4Term (.v 0) (.v 3) (.v 2) (.v 1)))
def e11R : PExpr := .neg (M2_4E (.v 0) (.v 1) (.v 2) (.v 3))

-- ============================================================================
-- SECTION 2: SELBERG CONSTANTS, EULER-ROLLE LADDER & CLAUSEN-LEGENDRE (THMS 12-20)
-- ============================================================================

def ff : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => n * ff (n - 1) k

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def ffInt (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * ffInt (x - 1) k

def e16L : PExpr := peAdd (peSub (peMul (.c 36) (pePow (.v 0) 2)) (peMul (.c 12) (.v 0))) (.c 1)
def e16R : PExpr := peSq (peSub (peMul (.c 6) (.v 0)) (.c 1))

def e17L : PExpr :=
  peSub (peAdd (peSub (peMul (.c 400) (pePow (.v 0) 3)) (peMul (.c 180) (pePow (.v 0) 2))) (peMul (.c 24) (.v 0))) (.c 1)
def e17R : PExpr :=
  peMul (peSub (peMul (.c 4) (.v 0)) (.c 1)) (pePow (peSub (peMul (.c 10) (.v 0)) (.c 1)) 2)

def e18L : PExpr :=
  peAdd (peSub (peAdd (peSub (peMul (.c 4900) (pePow (.v 0) 4)) (peMul (.c 2800) (pePow (.v 0) 3)))
                       (peMul (.c 540) (pePow (.v 0) 2))) (peMul (.c 40) (.v 0))) (.c 1)
def e18R : PExpr :=
  pePow (peAdd (peSub (peMul (.c 70) (pePow (.v 0) 2)) (peMul (.c 20) (.v 0))) (.c 1)) 2

def e19L : PExpr :=
  peSub (peAdd (peSub (peAdd (peSub (peMul (.c 63504) (pePow (.v 0) 5)) (peMul (.c 44100) (pePow (.v 0) 4)))
                              (peMul (.c 11200) (pePow (.v 0) 3))) (peMul (.c 1260) (pePow (.v 0) 2)))
                (peMul (.c 60) (.v 0))) (.c 1)
def e19R : PExpr :=
  peMul (peSub (peMul (.c 4) (.v 0)) (.c 1))
        (pePow (peAdd (peSub (peMul (.c 126) (pePow (.v 0) 2)) (peMul (.c 28) (.v 0))) (.c 1)) 2)

def e20L : PExpr :=
  peAdd (peSub (peAdd (peSub (peAdd (peSub (peMul (.c 853776) (pePow (.v 0) 6))
                                            (peMul (.c 698544) (pePow (.v 0) 5)))
                                     (peMul (.c 220500) (pePow (.v 0) 4)))
                              (peMul (.c 33600) (pePow (.v 0) 3)))
                       (peMul (.c 2520) (pePow (.v 0) 2))) (peMul (.c 84) (.v 0))) (.c 1)
def e20R : PExpr :=
  pePow (peSub (peAdd (peSub (peMul (.c 924) (pePow (.v 0) 3)) (peMul (.c 378) (pePow (.v 0) 2)))
                       (peMul (.c 42) (.v 0))) (.c 1)) 2

-- ============================================================================
-- SECTION 3: RESOLUTION OF CONJECTURE 5.3 FOR d = 4, 5, 6 (THMS 21-45)
-- ============================================================================

def e21L : PExpr :=
  peSub (peMul (.c 4) (psumE 4 [.v 0, .v 1, .v 2, .v 3])) (peSq (psumE 2 [.v 0, .v 1, .v 2, .v 3]))
def e21R : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd
    (peSq (peSub (pePow (.v 0) 2) (pePow (.v 1) 2)))
    (peSq (peSub (pePow (.v 0) 2) (pePow (.v 2) 2))))
    (peSq (peSub (pePow (.v 0) 2) (pePow (.v 3) 2))))
    (peSq (peSub (pePow (.v 1) 2) (pePow (.v 2) 2))))
    (peSq (peSub (pePow (.v 1) 2) (pePow (.v 3) 2))))
    (peSq (peSub (pePow (.v 2) 2) (pePow (.v 3) 2)))

abbrev z311 : PExpr := .neg (peAdd (.c 3) (.v 0))
def e23L : PExpr :=
  peSub (peMul (.c 30) (peAdd (peAdd (.c 3) (pePow (.v 0) 4)) (pePow z311 4)))
        (peMul (peMul (.c 7) (peAdd (peAdd (.c 3) (pePow (.v 0) 2)) (pePow z311 2)))
               (peAdd (peAdd (.c 3) (pePow (.v 0) 2)) (pePow z311 2)))
def e23R : PExpr :=
  peMul (peMul (.c 8) (peSq (peAdd (peMul (.c 2) (.v 0)) (.c 3))))
        (peAdd (peAdd (pePow (.v 0) 2) (peMul (.c 3) (.v 0))) (.c 21))

def e23qL : PExpr := peMul (.c 4) (peAdd (peAdd (pePow (.v 0) 2) (peMul (.c 3) (.v 0))) (.c 21))
def e23qR : PExpr := peAdd (peSq (peAdd (peMul (.c 2) (.v 0)) (.c 3))) (.c 75)

abbrev z221 : PExpr := .neg (peAdd (.c 2) (peMul (.c 2) (.v 0)))
def e24L : PExpr :=
  peSub (peMul (.c 30) (peAdd (peAdd (.c 2) (peMul (.c 2) (pePow (.v 0) 4))) (pePow z221 4)))
        (peMul (peMul (.c 7) (peAdd (peAdd (.c 2) (peMul (.c 2) (pePow (.v 0) 2))) (pePow z221 2)))
               (peAdd (peAdd (.c 2) (peMul (.c 2) (pePow (.v 0) 2))) (pePow z221 2)))
def e24R : PExpr :=
  peMul (peMul (.c 8) (peSq (peAdd (peMul (.c 2) (.v 0)) (.c 3))))
        (peSq (peAdd (peMul (.c 3) (.v 0)) (.c 2)))

abbrev sym4_e1 : PExpr := peAdd (peAdd (peAdd (.v 0) (.v 1)) (.v 2)) (.v 3)
abbrev sym4_e2 : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd (peMul (.v 0) (.v 1)) (peMul (.v 0) (.v 2))) (peMul (.v 0) (.v 3)))
                      (peMul (.v 1) (.v 2))) (peMul (.v 1) (.v 3))) (peMul (.v 2) (.v 3))
abbrev sym4_e3 : PExpr :=
  peAdd (peAdd (peAdd (peMul (peMul (.v 0) (.v 1)) (.v 2)) (peMul (peMul (.v 0) (.v 1)) (.v 3)))
               (peMul (peMul (.v 0) (.v 2)) (.v 3))) (peMul (peMul (.v 1) (.v 2)) (.v 3))
abbrev sym4_e4 : PExpr := peMul (peMul (peMul (.v 0) (.v 1)) (.v 2)) (.v 3)

def e27L : PExpr := psumE 4 [.v 0, .v 1, .v 2, .v 3]
def e27R : PExpr :=
  peSub (peAdd (peAdd (peSub (pePow sym4_e1 4) (peMul (peMul (.c 4) (pePow sym4_e1 2)) sym4_e2))
                      (peMul (.c 2) (pePow sym4_e2 2)))
               (peMul (peMul (.c 4) sym4_e1) sym4_e3))
        (peMul (.c 4) sym4_e4)

def qmulL : PExpr :=
  peMul (peAdd (peSub (pePow (.v 0) 2) (peMul (.v 1) (.v 0))) (.v 2))
        (peAdd (peSub (pePow (.v 0) 2) (peMul (.v 3) (.v 0))) (.v 4))
def qmulR : PExpr :=
  peAdd (peSub (peAdd (peSub (pePow (.v 0) 4)
                             (peMul (peAdd (.v 1) (.v 3)) (pePow (.v 0) 3)))
                      (peMul (peAdd (peAdd (.v 2) (.v 4)) (peMul (.v 1) (.v 3))) (pePow (.v 0) 2)))
               (peMul (peAdd (peMul (.v 1) (.v 4)) (peMul (.v 2) (.v 3))) (.v 0)))
        (peMul (.v 2) (.v 4))

def q2L : PExpr := peMul (peSub (.v 0) (.v 1)) (peSub (.v 0) (.v 2))
def q2R : PExpr := peAdd (peSub (pePow (.v 0) 2) (peMul (peAdd (.v 1) (.v 2)) (.v 0))) (peMul (.v 1) (.v 2))

def e28_p2L : PExpr := psumE 2 [.v 0, .v 1, .v 2, .v 3]
def e28_p2R : PExpr := peSub (pePow sym4_e1 2) (peMul (.c 2) sym4_e2)

def e28_p3L : PExpr := psumE 3 [.v 0, .v 1, .v 2, .v 3]
def e28_p3R : PExpr :=
  peAdd (peSub (pePow sym4_e1 3) (peMul (peMul (.c 3) sym4_e1) sym4_e2)) (peMul (.c 3) sym4_e3)

abbrev n_p2 : PExpr := peSub (pePow (.v 0) 2) (peMul (.c 2) (.v 1))
abbrev n_p3 : PExpr := peAdd (peSub (pePow (.v 0) 3) (peMul (peMul (.c 3) (.v 0)) (.v 1))) (peMul (.c 3) (.v 2))
abbrev n_p4 : PExpr :=
  peSub (peAdd (peAdd (peSub (pePow (.v 0) 4) (peMul (peMul (.c 4) (pePow (.v 0) 2)) (.v 1)))
                      (peMul (.c 2) (pePow (.v 1) 2)))
               (peMul (peMul (.c 4) (.v 0)) (.v 2)))
        (peMul (.c 4) (.v 3))
abbrev n_p5 : PExpr :=
  peSub (peAdd (peSub (peMul (.v 0) n_p4) (peMul (.v 1) n_p3)) (peMul (.v 2) n_p2)) (peMul (.v 3) (.v 0))

def e28_newtonL : PExpr :=
  peSub (peAdd (peSub (peMul (.v 0) n_p5) (peMul (.v 1) n_p4)) (peMul (.v 2) n_p3)) (peMul (.v 3) n_p2)
def e28_newtonR : PExpr :=
  peSub (peAdd (peSub (peAdd (peSub (peAdd (peSub (pePow (.v 0) 6)
    (peMul (peMul (.c 6) (pePow (.v 0) 4)) (.v 1)))
    (peMul (peMul (.c 9) (pePow (.v 0) 2)) (pePow (.v 1) 2)))
    (peMul (.c 2) (pePow (.v 1) 3)))
    (peMul (peMul (.c 6) (pePow (.v 0) 3)) (.v 2)))
    (peMul (peMul (peMul (.c 12) (.v 0)) (.v 1)) (.v 2)))
    (peMul (.c 3) (pePow (.v 2) 2)))
    (peMul (peMul (.c 6) (peSub (pePow (.v 0) 2) (.v 1))) (.v 3))

def e28_step1L : PExpr :=
  peMul (peSub (peAdd (peSub (peMul (.v 1) (pePow (.v 0) 3)) (peMul (.v 2) (pePow (.v 0) 2))) (peMul (.v 3) (.v 0))) (.v 4)) (.v 0)
def e28_step1R : PExpr :=
  peSub (peAdd (peSub (peMul (.v 1) (pePow (.v 0) 4)) (peMul (.v 2) (pePow (.v 0) 3))) (peMul (.v 3) (pePow (.v 0) 2))) (peMul (.v 4) (.v 0))
def e28_step2L : PExpr := peMul e28_step1R (.v 0)
def e28_step2R : PExpr :=
  peSub (peAdd (peSub (peMul (.v 1) (pePow (.v 0) 5)) (peMul (.v 2) (pePow (.v 0) 4))) (peMul (.v 3) (pePow (.v 0) 3))) (peMul (.v 4) (pePow (.v 0) 2))

abbrev z411 : PExpr := .neg (peAdd (.c 4) (.v 0))
abbrev p411 (k : Nat) : PExpr := peAdd (peAdd (.c 4) (pePow (.v 0) k)) (pePow z411 k)
abbrev z321 : PExpr := .neg (peAdd (.c 3) (peMul (.c 2) (.v 0)))
abbrev p321 (k : Nat) : PExpr := peAdd (peAdd (.c 3) (peMul (.c 2) (pePow (.v 0) k))) (pePow z321 k)
abbrev z222 : PExpr := .neg (peAdd (.c 1) (.v 0))
abbrev p222 (k : Nat) : PExpr := peAdd (peAdd (.c 2) (peMul (.c 2) (pePow (.v 0) k))) (peMul (.c 2) (pePow z222 k))

abbrev phiLE (p2 p3 p4 p6 : PExpr) : PExpr :=
  peAdd (peSub (peSub (peMul (.c 60) p6) (peMul (.c 19) (pePow p3 2))) (peMul (peMul (.c 16) p2) p4)) (pePow p2 3)

abbrev phiU3E (p2 p3 p4 p6 : PExpr) : PExpr :=
  peSub (peMul (peMul (.c 45) (pePow (peSub (peMul (.c 7) (pePow p2 2)) (peMul (.c 10) p4)) 2))
               (peSub (peMul (.c 3) (pePow p2 2)) (peMul (.c 2) p4)))
        (peMul (peMul (.c 640) (pePow p2 3))
               (peAdd (peSub (peSub (peMul (.c 18) (pePow p2 3))
                                    (peMul (peMul (.c 96) p2) p4))
                             (peMul (.c 38) (pePow p3 2)))
                      (peMul (.c 120) p6)))

def e29L : PExpr := phiLE (p411 2) (p411 3) (p411 4) (p411 6)
def e29R : PExpr :=
  peMul (peMul (peMul (.c 64) (peSq (peAdd (.v 0) (.c 2)))) (peAdd (peSq (peAdd (.v 0) (.c 2))) (.c 6)))
        (peAdd (peSq (peAdd (.v 0) (.c 2))) (.c 36))

def e30L : PExpr := phiLE (p321 2) (p321 3) (p321 4) (p321 6)
def e30R : PExpr :=
  peMul (peMul (peMul (.c 36) (peSq (peAdd (.v 0) (.c 1)))) (peSq (peAdd (.v 0) (.c 2))))
        (peAdd (peAdd (peMul (.c 49) (pePow (.v 0) 2)) (peMul (.c 122) (.v 0))) (.c 129))
def e30qL : PExpr := peMul (.c 49) (peAdd (peAdd (peMul (.c 49) (pePow (.v 0) 2)) (peMul (.c 122) (.v 0))) (.c 129))
def e30qR : PExpr := peAdd (peSq (peAdd (peMul (.c 49) (.v 0)) (.c 61))) (.c 2600)

def e31L : PExpr := phiLE (p222 2) (p222 3) (p222 4) (p222 6)
def e31R : PExpr :=
  peMul (peMul (peMul (.c 12) (peSq (peSub (.v 0) (.c 1)))) (peSq (peAdd (.v 0) (.c 2))))
        (peSq (peAdd (peMul (.c 2) (.v 0)) (.c 1)))

def e32L : PExpr := phiU3E (p411 2) (p411 3) (p411 4) (p411 6)
def e32R : PExpr :=
  peMul (peMul (peMul (.c 23040) (peSq (peSq (peSub (.v 0) (.c 1)))))
               (peSq (peSq (peAdd (.v 0) (.c 5)))))
        (peAdd (peSq (peAdd (peAdd (pePow (.v 0) 2) (peMul (.c 4) (.v 0))) (.c 7))) (.c 36))

-- Compact integer Gram matrices from c4_sos_certs.json (certified by isIntPD_sound!)
def G_s321 : List (List Int) :=
  [[54, 12, -22, -8], [12, 134, 112, 24], [-22, 112, 170, 52], [-8, 24, 52, 22]]

def G_s222 : List (List Int) :=
  [[1406, 2109, 346, -708], [2109, 14656, 12541, 346], [346, 12541, 14656, 2109], [-708, 346, 2109, 1406]]

def G_p0 : List (List Int) :=
  [[48, 8, 2, 10], [8, 60, 22, -8], [2, 22, 44, 14], [10, -8, 14, 22]]

def G_p1 : List (List Int) :=
  [[32, -16, 2, 0], [-16, 212, -24, 0], [2, -24, 152, -8], [0, 0, -8, 38]]

def G_p2 : List (List Int) :=
  [[896, 0, -92, 78, 12], [0, 2984, 490, 140, 302], [-92, 490, 1520, 330, -126],
   [78, 140, 330, 620, 204], [12, 302, -126, 204, 238]]

def G_p3 : List (List Int) :=
  [[700, 0, 48, 98], [0, 816, 60, -142], [48, 60, 374, 102], [98, -142, 102, 262]]

def G_p4 : List (List Int) :=
  [[304, 0, -82], [0, 224, 34], [-82, 34, 270]]

def mon1E (k : Nat) : List PExpr :=
  (List.range k).map (fun i => pePow (.v 0) i)

def s321_p2 : PExpr := peAdd (peAdd (peMul (.c 6) (pePow (.v 0) 2)) (peMul (.c 12) (.v 0))) (.c 12)
def s321_p3 : PExpr :=
  peAdd (peAdd (peAdd (peMul (.c (-6)) (pePow (.v 0) 3)) (peMul (.c (-36)) (pePow (.v 0) 2))) (peMul (.c (-54)) (.v 0))) (.c (-24))
def s321_p4 : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peMul (.c 18) (pePow (.v 0) 4)) (peMul (.c 96) (pePow (.v 0) 3)))
                      (peMul (.c 216) (pePow (.v 0) 2))) (peMul (.c 216) (.v 0))) (.c 84)
def s321_p6 : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd (peAdd
    (peMul (.c 66) (pePow (.v 0) 6)) (peMul (.c 576) (pePow (.v 0) 5))) (peMul (.c 2160) (pePow (.v 0) 4)))
    (peMul (.c 4320) (pePow (.v 0) 3))) (peMul (.c 4860) (pePow (.v 0) 2))) (peMul (.c 2916) (.v 0))) (.c 732)

def s321E : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd (peAdd
    (peMul (.c 11) (pePow (.v 0) 6)) (peMul (.c 52) (pePow (.v 0) 5))) (peMul (.c 109) (pePow (.v 0) 4)))
    (peMul (.c 104) (pePow (.v 0) 3))) (peMul (.c 45) (pePow (.v 0) 2))) (peMul (.c 12) (.v 0))) (.c 27)
def e33L : PExpr := phiU3E s321_p2 s321_p3 s321_p4 s321_p6
def e33R : PExpr :=
  peMul (peMul (peMul (.c 622080) (peSq (peSq (peSub (.v 0) (.c 1))))) (peSq (peAdd (.v 0) (.c 1)))) s321E

def s222_p2 : PExpr := peAdd (peAdd (peMul (.c 4) (pePow (.v 0) 2)) (peMul (.c 4) (.v 0))) (.c 4)
def s222_p3 : PExpr := peAdd (peMul (.c (-6)) (pePow (.v 0) 2)) (peMul (.c (-6)) (.v 0))
def s222_p4 : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peMul (.c 4) (pePow (.v 0) 4)) (peMul (.c 8) (pePow (.v 0) 3)))
                      (peMul (.c 12) (pePow (.v 0) 2))) (peMul (.c 8) (.v 0))) (.c 4)
def s222_p6 : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd (peAdd
    (peMul (.c 4) (pePow (.v 0) 6)) (peMul (.c 12) (pePow (.v 0) 5))) (peMul (.c 30) (pePow (.v 0) 4)))
    (peMul (.c 40) (pePow (.v 0) 3))) (peMul (.c 30) (pePow (.v 0) 2))) (peMul (.c 12) (.v 0))) (.c 4)

def s222E : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd (peAdd
    (peMul (.c 703) (pePow (.v 0) 6)) (peMul (.c 2109) (pePow (.v 0) 5))) (peMul (.c 7674) (pePow (.v 0) 4)))
    (peMul (.c 11833) (pePow (.v 0) 3))) (peMul (.c 7674) (pePow (.v 0) 2))) (peMul (.c 2109) (.v 0))) (.c 703)
def e34L : PExpr := phiU3E s222_p2 s222_p3 s222_p4 s222_p6
def e34R : PExpr :=
  peMul (peMul (.c 7680) (pePow (peAdd (peAdd (pePow (.v 0) 2) (.v 0)) (.c 1)) 3)) s222E

def e34qL : PExpr := peMul (.c 4) (peAdd (peAdd (pePow (.v 0) 2) (.v 0)) (.c 1))
def e34qR : PExpr := peAdd (peSq (peAdd (peMul (.c 2) (.v 0)) (.c 1))) (.c 3)

def e35L : PExpr :=
  phiU3E (peAdd (.c 4) (peMul (.c 2) (.v 0))) (.c 0)
         (peAdd (.c 4) (peMul (.c 2) (pePow (.v 0) 2)))
         (peAdd (.c 4) (peMul (.c 2) (pePow (.v 0) 3)))
def e35R : PExpr :=
  peMul (peMul (peMul (.c 7680) (peSq (peSub (.v 0) (.c 1))))
               (peAdd (peAdd (pePow (.v 0) 2) (peMul (.c 4) (.v 0))) (.c 19)))
        (peAdd (peAdd (peMul (.c 3) (pePow (.v 0) 2)) (peMul (.c 32) (.v 0))) (.c 37))

def p0E : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd (peAdd
    (peMul (.c 11) (pePow (.v 0) 6)) (peMul (.c 14) (pePow (.v 0) 5))) (peMul (.c 14) (pePow (.v 0) 4)))
    (peMul (.c 32) (pePow (.v 0) 3))) (peMul (.c 32) (pePow (.v 0) 2))) (peMul (.c 8) (.v 0))) (.c 24)
def p1E : PExpr :=
  peAdd (peSub (peAdd (peSub (peAdd (peSub
    (peMul (.c 19) (pePow (.v 0) 6)) (peMul (.c 8) (pePow (.v 0) 5))) (peMul (.c 76) (pePow (.v 0) 4)))
    (peMul (.c 24) (pePow (.v 0) 3))) (peMul (.c 108) (pePow (.v 0) 2))) (peMul (.c 16) (.v 0))) (.c 16)
def p2E_3111 : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd
    (peMul (.c 119) (pePow (.v 0) 8)) (peMul (.c 204) (pePow (.v 0) 7))) (peMul (.c 184) (pePow (.v 0) 6)))
    (peMul (.c 632) (pePow (.v 0) 5))) (peMul (.c 912) (pePow (.v 0) 4))) (peMul (.c 568) (pePow (.v 0) 3)))
    (peMul (.c 1400) (pePow (.v 0) 2))) (.c 448)
def p3E_3111 : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd
    (peMul (.c 131) (pePow (.v 0) 6)) (peMul (.c 102) (pePow (.v 0) 5))) (peMul (.c 45) (pePow (.v 0) 4)))
    (peMul (.c 158) (pePow (.v 0) 3))) (peMul (.c 456) (pePow (.v 0) 2))) (.c 350)
def p4E_3111 : PExpr :=
  peAdd (peAdd (peAdd
    (peMul (.c 135) (pePow (.v 0) 4)) (peMul (.c 34) (pePow (.v 0) 3)))
    (peMul (.c 30) (pePow (.v 0) 2))) (.c 152)

abbrev vq3111 : PExpr := peAdd (peMul (.c 3) (pePow (.v 0) 2)) (.v 1)
abbrev vw3111 : PExpr := peMul (.c 2) (pePow (.v 0) 3)

def e41L : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd
    (pePow vq3111 6) (peMul (.c 2) (pePow vq3111 5))) (peMul (peMul (.c 17) (pePow vq3111 4)) vw3111))
    (peMul (.c 152) (pePow vq3111 4))) (.neg (peMul (peMul (.c 4) (pePow vq3111 3)) (pePow vw3111 2))))
    (peMul (peMul (.c 316) (pePow vq3111 3)) vw3111)) (peMul (.c 1400) (pePow vq3111 3)))
    (peMul (peMul (.c 279) (pePow vq3111 2)) (pePow vw3111 2))) (peMul (peMul (.c 2556) (pePow vq3111 2)) vw3111))
    (peMul (.c 4032) (pePow vq3111 2))) (peMul (peMul (.c 1782) vq3111) (pePow vw3111 2)))
    (peMul (peMul (.c 8640) vq3111) vw3111)) (peMul (.c 3456) vq3111))
    (peMul (.c 675) (pePow vw3111 3))) (peMul (.c 4752) (pePow vw3111 2))) (peMul (.c 12096) vw3111)

def c0_3111 : PExpr := peMul (peMul (peMul (.c 27) (pePow (.v 0) 2)) (peSq (peSq (peAdd (.v 0) (.c 2))))) p0E
def c1_3111 : PExpr := peMul (peMul (peMul (.c 54) (peSq (peAdd (.v 0) (.c 2)))) (peAdd (pePow (.v 0) 2) (.c 1))) p1E
def c2_3111 : PExpr := peMul (.c 9) p2E_3111
def c3_3111 : PExpr := peMul (.c 4) p3E_3111
def c4_3111 : PExpr := p4E_3111
def c5_3111 : PExpr := peMul (.c 2) (peAdd (peMul (.c 9) (pePow (.v 0) 2)) (.c 1))

def e41R : PExpr :=
  peAdd (peAdd (peAdd (peAdd (peAdd (peAdd c0_3111 (peMul c1_3111 (.v 1)))
    (peMul c2_3111 (pePow (.v 1) 2))) (peMul c3_3111 (pePow (.v 1) 3))) (peMul c4_3111 (pePow (.v 1) 4)))
    (peMul c5_3111 (pePow (.v 1) 5))) (pePow (.v 1) 6)

/-- Zero-let symbolic expression of Q_2211(R, S). -/
def Q2211E (vR vS : PExpr) : PExpr :=
  peAdd (peAdd (peAdd (peAdd
    (peAdd (peAdd (peAdd (peAdd (peAdd
      (peMul (.c 703) (pePow vR 6)) (peMul (.c (-650)) (peMul (pePow vR 5) vS)))
      (peMul (.c 26478) (pePow vR 5))) (peMul (.c (-587)) (peMul (pePow vR 4) (pePow vS 2))))
      (peMul (.c 31806) (peMul (pePow vR 4) vS))) (peMul (.c 191673) (pePow vR 4)))
    (peAdd (peAdd (peAdd
      (peMul (.c 356) (peMul (pePow vR 3) (pePow vS 3))) (peMul (.c 11052) (peMul (pePow vR 3) (pePow vS 2))))
      (peMul (.c 200556) (peMul (pePow vR 3) vS))) (peMul (.c 517860) (pePow vR 3))))
    (peAdd (peAdd (peAdd (peAdd
      (peMul (.c 137) (peMul (pePow vR 2) (pePow vS 4))) (peMul (.c (-5796)) (peMul (pePow vR 2) (pePow vS 3))))
      (peMul (.c 30510) (peMul (pePow vR 2) (pePow vS 2)))) (peMul (.c 243756) (peMul (pePow vR 2) vS)))
      (peMul (.c 605313) (pePow vR 2))))
    (peAdd (peAdd (peAdd (peAdd (peAdd
      (peMul (.c 38) (peMul vR (pePow vS 5))) (peMul (.c (-1242)) (peMul vR (pePow vS 4))))
      (peMul (.c 11772) (peMul vR (pePow vS 3)))) (peMul (.c (-12852)) (peMul vR (pePow vS 2))))
      (peMul (.c (-254178)) (peMul vR vS))) (peMul (.c 651726) vR)))
    (peAdd (peAdd (peAdd (peAdd (peAdd (peAdd
      (peMul (.c 3) (pePow vS 6)) (peMul (.c (-90)) (pePow vS 5))) (peMul (.c 945) (pePow vS 4)))
      (peMul (.c (-4860)) (pePow vS 3))) (peMul (.c 32805) (pePow vS 2))) (peMul (.c (-275562)) vS))
      (.c 885735))

def allCoeffsNonneg : List (Int × List Nat) → Bool
  | [] => true
  | (c, _) :: ts => intNonneg c && allCoeffsNonneg ts

def e42 : PExpr := Q2211E (peAdd (.v 0) (.v 1)) (.v 0)

-- Exact 4-block integer Putinar Gram matrices for Cone B: 2*Q_2211(R, R+t+9) = G1 + 2R*G2 + 2(t+9)*G3 + 2R(t+9)*G4!
def G_B1 : List (List Int) :=
  [[450, 37, -18688, -3152, -140, -5730, -289],
   [37, 6, -70, -550, -46, -146, -28],
   [-18688, -70, 2699100, -74960, -37466, 705542, 34932],
   [-3152, -550, -74960, 108958, 8502, -564, 11544],
   [-140, -46, -37466, 8502, 1548, -21692, 175],
   [-5730, -146, 705542, -564, -21692, 1163128, 24854],
   [-289, -28, 34932, 11544, 175, 24854, 3456]]

def G_B2 : List (List Int) :=
  [[2056, -147, -6534, -4025, 8508],
   [-147, 148, -43, 704, -5],
   [-6534, -43, 38956, 1017, -48709],
   [-4025, 704, 1017, 17661, -1946],
   [8508, -5, -48709, -1946, 62208]]

def G_B3 : List (List Int) :=
  [[35, -552, 83, -172],
   [-552, 66050, -3172, 19907],
   [83, -3172, 479, -2333],
   [-172, 19907, -2333, 41246]]

def G_B4 : List (List Int) :=
  [[552, 143, -10007, -158],
   [143, 102, -2100, -187],
   [-10007, -2100, 237464, 4121],
   [-158, -187, 4121, 1169]]

def coneB_v1 : List PExpr :=
  [pePow (.v 1) 2, pePow (.v 1) 3, .v 0, peMul (.v 0) (.v 1), peMul (.v 0) (pePow (.v 1) 2),
   pePow (.v 0) 2, peMul (pePow (.v 0) 2) (.v 1)]
def coneB_v2 : List PExpr :=
  [.v 1, pePow (.v 1) 2, .v 0, peMul (.v 0) (.v 1), pePow (.v 0) 2]
def coneB_v3 : List PExpr :=
  [pePow (.v 1) 2, .v 0, peMul (.v 0) (.v 1), pePow (.v 0) 2]
def coneB_v4 : List PExpr :=
  [.v 1, pePow (.v 1) 2, .v 0, peMul (.v 0) (.v 1)]
def coneB_L : PExpr :=
  peMul (.c 2) (Q2211E (.v 0) (peAdd (.v 0) (peAdd (.v 1) (.c 9))))
def coneB_R : PExpr :=
  peAdd (peAdd (peAdd
    (quadFormE G_B1 coneB_v1)
    (peMul (peMul (.c 2) (.v 0)) (quadFormE G_B2 coneB_v2)))
    (peMul (peMul (.c 2) (peAdd (.v 1) (.c 9))) (quadFormE G_B3 coneB_v3)))
    (peMul (peMul (peMul (.c 2) (.v 0)) (peAdd (.v 1) (.c 9))) (quadFormE G_B4 coneB_v4))

def e44L : PExpr :=
  peSub (peMul (.c 64) (peAdd (.c 1) (peMul (.c 2) (.v 0))))
    (peMul (peMul (.c 9) (pePow (peAdd (.c 1) (.v 0)) 2)) (peSub (.c 7) (peMul (.c 3) (pePow (.v 0) 2))))
def e44R : PExpr :=
  peMul (pePow (peSub (peMul (.c 3) (.v 0)) (.c 1)) 2)
    (peAdd (peAdd (peMul (.c 3) (pePow (.v 0) 2)) (peMul (.c 8) (.v 0))) (.c 1))

def e45L : PExpr :=
  peSub (peMul (.c 4) (peSub (peMul (.c 4) (peSub (.c 1) (pePow (.v 0) 2))) (.c 3)))
    (peMul (peMul (.c 3) (pePow (peAdd (.c 1) (.v 0)) 2)) (peSub (.c 1) (peMul (.c 2) (.v 0))))
def e45R : PExpr :=
  peMul (peMul (peSub (.c 1) (.v 0)) (peSub (.c 1) (peMul (.c 2) (.v 0))))
    (peAdd (peMul (.c 3) (.v 0)) (.c 1))

end HeilmannLiebCommutators


