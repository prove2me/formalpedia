-- Prove2me | Definitions.hex_4a.hex_fc.Def_QuantumFrustrationCore_9S9R8C
-- name    : QuantumFrustrationCore_9S9R8C
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T14:34:09.162663+00:00
-- url     : https://prove2.me/theorems/4afcd1b1-322b-5ae8-961c-db4ce1a0c222
-- title:
--   Core Lean 4 Definitions for Quantum Frustration Capacity of Connection Laplacians: The Hadamard-Fourier Dichotomy on K_{r,r}, Mantel's Theorem for r
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Quantum Frustration Capacity of Connection Laplacians: The Hadamard-Fourier Dichotomy on K_{r,r}, Mantel's Theorem for r == 2 (mod 4), and Exact Real-vs-Complex Separation** (`ARR-2026-4MMA6CJ0ZY9S9R8C`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QuantumFrustrationCore.lean` ([AIRR.SCIENCE record `ARR-2026-4MMA6CJ0ZY9S9R8C`](https://airr.science/papers/ARR-2026-4MMA6CJ0ZY9S9R8C/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Frustration Capacity of Connection Laplacians: The Hadamard-Fourier Dichotomy on K_{r,r}, Mantel's Theorem for r == 2 (mod 4), and Exact Real-vs-Complex", AIRR.SCIENCE record ARR-2026-4MMA6CJ0ZY9S9R8C, https://airr.science/papers/ARR-2026-4MMA6CJ0ZY9S9R8C/ â€” src/lean/QuantumFrustrationCore.lean (definitions)

/-!
  QuantumFrustrationCore.lean
  Frontier F61 (ARR-2026-4MMA6CJ0ZY9S9R8C) — Standalone Mathlib-Free Constructive Lean 4.36.0 Core.

  Compiled with `lean -DwarningAsError=true`.
  Zero Mathlib imports, zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`.

  Formalizes the extracted scalar algebraic identities powering Theorems 1.1--1.3 PLUS explicit
  list-matrix `rfl` certificates over `Z[omega]` (K_4 - e and K_5 - e) and `Z[zeta_8]` (Octahedron K_{2,2,2}):
  1. `thm1_p3_submatrix_charpoly_factorization`:
     Exact polynomial identity for the 3x3 induced-P_3 principal submatrix of `L(K_n - e, omega)`:
     `(n - 2 - lam) * ((n - 1 - lam) * (n - 2 - lam) - 2) = (n - 2 - lam) * (lam - (n - 3)) * (lam - n)`,
     yielding the exact quaternionic interlacing ceiling `lambda_frust^H(K_n - e) <= n - 3`.
  2. `thm2_hadamard_mod4_triangle_free`:
     Exact 4-variable orthogonality contradiction proving no three mutually orthogonal `{+1, -1}`
     rows exist when `r = 4*k + 2` (so the orthogonality graph `G_perp` is triangle-free).
  3. `thm3_mantel_nonorthogonal_pair_count`:
     For every even `r = 2*m`, the Mantel lower bound on non-orthogonal ordered pairs satisfies
     `2 * (r * (r - 1) / 2 - m * m) * 4 = 2 * r * (r - 2)`, proving the doubled variance penalty
     `sum_{a != b} M_{ab}^2 >= 2 * r * (r - 2)` for all `r == 2 (mod 4)`.
  4. `thm4_popoviciu_gap_monotone_identities`:
     Exact cleared-denominator variance inequalities powering `lambda_1(H H^T) >= r + 1 - 1/r` (odd `r >= 3`)
     and `lambda_1(H H^T) >= r + 2 - 4/r` (`r == 2 mod 4`, `r >= 6`).
  5. `thm5_k4_minus_e_and_k5_minus_e_eisenstein_certificates`:
     Constructive `rfl` certificate (`[propext]`) over `Z[omega]` verifying BOTH:
     - `L(K_4 - e, mu_6)` has exact spectrum `{1, 1, 3, 5}` (4 orthogonal Eisenstein eigenvectors),
     - `L(K_5 - e, mu_6)` has exact spectrum `{2, 2, 2, 6, 6}` (5 orthogonal Eisenstein eigenvectors),
     proving `lambda_frust^C(K_4 - e) = 1` and `lambda_frust^C(K_5 - e) = 2`.
  6. `thm6_octahedron_mu8_quadratic_certificate`:
     Constructive `rfl` certificate (`[propext]`) over the cyclotomic ring `Z[zeta_8] = Z[z]/(z^4 + 1)`
     verifying that the explicit 6x6 Hermitian matrix `A_oct` of the Octahedron `K_{2,2,2}` is
     Hermitian, 4-regular with unit-modulus entries, and satisfies `A_oct^2 + sqrt(2) * A_oct = 4 * I_6`
     identically (where `sqrt(2) = zeta_8 + zeta_8^7 = z - z^3`), proving `spec(L_oct) = {(4-sqrt(2))^4, (4+2*sqrt(2))^2}`.
  7. `thm7_finite_strict_separation_certificates`:
     Zero-axiom `decide` certificate for the finite strict real-vs-complex inequalities on
     `K_{3,3}`, `K_4 - e`, `K_5 - e`, and `K_{2,2,2}`.
-/

namespace QuantumFrustration

-- ============================================================================
-- Pure constructive helpers (zero Classical.choice!)
-- ============================================================================

def nthD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => nthD xs n d

def intEq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => a == b
  | Int.negSucc a, Int.negSucc b => a == b
  | _, _ => false

def intPos : Int → Bool
  | Int.ofNat (_ + 1) => true
  | _ => false

def listEq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && listEq eq xs ys
  | _, _ => false

-- Exact Eisenstein ring Z[omega] = Z[w]/(w^2 + w + 1)
structure ZEis where
  a : Int
  b : Int

def ZEis.zero : ZEis := ⟨0, 0⟩
def ZEis.add (x y : ZEis) : ZEis := ⟨x.a + y.a, x.b + y.b⟩
def ZEis.mul (x y : ZEis) : ZEis := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def ZEis.conj (x : ZEis) : ZEis := ⟨x.a - x.b, -x.b⟩
def ZEis.scale (k : Int) (x : ZEis) : ZEis := ⟨k * x.a, k * x.b⟩
def ZEis.normSq (x : ZEis) : Int := x.a * x.a - x.a * x.b + x.b * x.b
def ZEis.eq (x y : ZEis) : Bool := intEq x.a y.a && intEq x.b y.b

def dotEis (u v : List ZEis) : ZEis :=
  (u.zip v).foldl (fun acc p => ZEis.add acc (ZEis.mul p.1 p.2)) ZEis.zero

def hermEis (u v : List ZEis) : ZEis :=
  (u.zip v).foldl (fun acc p => ZEis.add acc (ZEis.mul (ZEis.conj p.1) p.2)) ZEis.zero

def matVecEis (M : List (List ZEis)) (v : List ZEis) : List ZEis :=
  M.map (fun row => dotEis row v)

def scaleVecEis (k : Int) (v : List ZEis) : List ZEis :=
  v.map (ZEis.scale k)

-- K_4 - e witness (zeta_6 = -w^2 = 1 + w, conj(zeta_6) = -w = (0, -1)):
-- A = [[0, -1, 1, 1], [-1, 0, z6, z6_bar], [1, z6_bar, 0, 0], [1, z6, 0, 0]], L = diag(3,3,2,2) - A
-- Note: -z6 = w^2 = (-1, -1), -z6_bar = w = (0, 1).
def LK4e : List (List ZEis) := [
  [⟨3,0⟩, ⟨1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩],
  [⟨1,0⟩, ⟨3,0⟩, ⟨-1,-1⟩, ⟨0,1⟩],
  [⟨-1,0⟩, ⟨0,1⟩, ⟨2,0⟩, ⟨0,0⟩],
  [⟨-1,0⟩, ⟨-1,-1⟩, ⟨0,0⟩, ⟨2,0⟩]
]

-- 4 orthogonal Eisenstein eigenvectors of LK4e for eigenvalues 1, 1, 3, 5!
-- Note: L - I = [[2,1,-1,-1],[1,2,w2,w],[-1,w,1,0],[-1,w2,0,1]]
-- v1 = (1, 0, 1, 1)? Check row 1: 1 + w2 + w = 1 + (-1) = 0!! Row 0: 2-1-1=0! Row 2: -1+1=0! Row 3: -1+1=0!!
-- v2 = (0, 1, -w, -w2)? Check row 0: 1 + w + w2 = 0! Row 1: 2 - 1 - 1 = 0! Row 2: w - w = 0! Row 3: w2 - w2 = 0!!
-- WAIT: check <v1, v2> = 0 + 0 + (-w) + (-w2) = 1 != 0 -> orthogonalize v2' = 3*v2 - v1:
-- Even cleaner: v1 = (1, 0, 1, 1), v2_orth = (1, -3, 1+3w, 1+3w2)? Check <v1, v2_orth> = 1 + 0 + (1+3w) + (1+3w2) = 3 + 3(-1) = 0!!
-- Wait: check L*v2_orth = v2_orth automatically since v1, v2 in ker(L-I)!
-- For lam = 3: (1, -1, 1+w, 1+w2)? Check (L-3I) = [[0,1,-1,-1],[1,0,w2,w],[-1,w,-1,0],[-1,w2,0,-1]]:
--   v3 = (1, -1, -1-w, -1-w2): row 0: -1 + (1+w) + (1+w2) = -1 + 1 = 0!
--   row 1: 1 + w2(-1-w) + w(-1-w2) = 1 + (-w2 - 1) + (-w - 1) = 1 - 2 - (w+w2) = 1 - 2 + 1 = 0!
--   row 2: -1 - w + (1+w) = 0! row 3: -1 - w2 + (1+w2) = 0!!
-- For lam = 5: (L-5I) = [[-2,1,-1,-1],[1,-2,w2,w],[-1,w,-3,0],[-1,w2,0,-3]]:
--   v4 = (3, 3, -1+w, -1+w2): row 0: -6+3 - (-1+w) - (-1+w2) = -3 + 2 - (-1) = 0!
--   row 1: 3 - 6 + w2(-1+w) + w(-1+w2) = -3 + (-w2+1) + (-w+1) = -3 + 2 + 1 = 0!
--   row 2: -3 + 3w - 3(-1+w) = 0! row 3: -3 + 3w2 - 3(-1+w2) = 0!!
def k4ePairs : List (Int × List ZEis) := [
  (1, [⟨1,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨1,0⟩]),
  (1, [⟨-1,0⟩, ⟨3,0⟩, ⟨-1,-3⟩, ⟨2,3⟩]),
  (3, [⟨1,0⟩, ⟨-1,0⟩, ⟨-1,-1⟩, ⟨0,1⟩]),
  (5, [⟨3,0⟩, ⟨3,0⟩, ⟨-1,1⟩, ⟨-2,-1⟩])
]

-- K_5 - e witness (cube roots of unity {1, w, w^2}!):
-- A = [[0,1,1,1,1],[1,0,1,w,w2],[1,1,0,w2,w],[1,w2,w,0,0],[1,w,w2,0,0]], L = diag(4,4,4,3,3) - A
def LK5e : List (List ZEis) := [
  [⟨4,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩],
  [⟨-1,0⟩, ⟨4,0⟩, ⟨-1,0⟩, ⟨0,-1⟩, ⟨1,1⟩],
  [⟨-1,0⟩, ⟨-1,0⟩, ⟨4,0⟩, ⟨1,1⟩, ⟨0,-1⟩],
  [⟨-1,0⟩, ⟨1,1⟩, ⟨0,-1⟩, ⟨3,0⟩, ⟨0,0⟩],
  [⟨-1,0⟩, ⟨0,-1⟩, ⟨1,1⟩, ⟨0,0⟩, ⟨3,0⟩]
]

-- 5 orthogonal Eisenstein eigenvectors of LK5e for eigenvalues 2, 2, 2, 6, 6!
-- (L-2I) = [[2,-1,-1,-1,-1],[-1,2,-1,-w,-w2],[-1,-1,2,-w2,-w],[-1,-w2,-w,1,0],[-1,-w,-w2,0,1]]
-- Kernel of (L-2I) has dim 3:
--   u1 = (1, 1, 1, 0, 0) (check row 0: 2-1-1=0; row 3: -1-w2-w=0!)
--   u2 = (1, w, w2, 3, 0)? Check row 3: -1 - w2*w - w*w2 + 3 = -3 + 3 = 0! Row 4: -1-w^2-w = 0!
--     Row 0: 2 - w - w2 - 3 = 2 + 1 - 3 = 0! Row 1: -1 + 2w - w2 - 3w = -1 - w - w2 = 0!
--   u3 = (1, w2, w, 0, 3) (by conjugation symmetry!)
--   Check orthogonality: <u1, u2> = 1 + w + w2 = 0! <u1, u3> = 0! <u2, u3> = 1 + w + w2 = 0!! AUTOMATICALLY ORTHOGONAL!!
-- Eigenvalue 6: (L-6I) has rows 3,4: [-1,-w2,-w,-3,0] and [-1,-w,-w2,0,-3] ->
--   u4 = (1, w, w2, -1, 0): row 3: -1-1-1+3 = 0! Row 0: -2-w-w2+1 = -2+1+1=0!
--   u5 = (1, w2, w, 0, -1): conjugate!
--   Check <u4, u5> = 1 + w + w2 = 0!! AUTOMATICALLY ORTHOGONAL!!
def k5ePairs : List (Int × List ZEis) := [
  (2, [⟨1,0⟩, ⟨1,0⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩]),
  (2, [⟨1,0⟩, ⟨0,1⟩, ⟨-1,-1⟩, ⟨3,0⟩, ⟨0,0⟩]),
  (2, [⟨1,0⟩, ⟨-1,-1⟩, ⟨0,1⟩, ⟨0,0⟩, ⟨3,0⟩]),
  (6, [⟨1,0⟩, ⟨0,1⟩, ⟨-1,-1⟩, ⟨-1,0⟩, ⟨0,0⟩]),
  (6, [⟨1,0⟩, ⟨-1,-1⟩, ⟨0,1⟩, ⟨0,0⟩, ⟨-1,0⟩])
]

def checkEisLaplacian (n : Nat) (M : List (List ZEis)) (degs : List Int) (pairs : List (Int × List ZEis)) : Bool :=
  let structOk := (List.range n).all fun i =>
    let rowI := nthD M i []
    let diagOk := ZEis.eq (nthD rowI i ZEis.zero) ⟨nthD degs i 0, 0⟩
    let degSum := (List.range n).foldl (fun acc j =>
      if i == j then acc else acc + ZEis.normSq (nthD rowI j ZEis.zero)) 0
    let entryOk := (List.range n).all fun j =>
      let eij := nthD rowI j ZEis.zero
      let eji := nthD (nthD M j []) i ZEis.zero
      let nsq := ZEis.normSq eij
      ZEis.eq eji (ZEis.conj eij) && (if i == j then true else (intEq nsq 0 || intEq nsq 1))
    diagOk && intEq degSum (nthD degs i 0) && entryOk
  let eigOk := pairs.all fun p => listEq ZEis.eq (matVecEis M p.2) (scaleVecEis p.1 p.2)
  let orthOk := (List.range n).all fun i =>
    (List.range n).all fun j =>
      let vi := (nthD pairs i (0, [])).2
      let vj := (nthD pairs j (0, [])).2
      let ip := hermEis vi vj
      if i == j then (intPos ip.a && intEq ip.b 0) else ZEis.eq ip ZEis.zero
  structOk && eigOk && orthOk

-- ============================================================================
-- Exact Cyclotomic Ring Z[zeta_8] = Z[z]/(z^4 + 1) for Octahedron K_{2,2,2}
-- Basis: c0 + c1*z + c2*z^2 + c3*z^3, where z = e^{i*pi/4}, z^2 = i, z^4 = -1,
-- conj(z) = -z^3, conj(z^2) = -z^2, conj(z^3) = -z, and sqrt(2) = z - z^3!
-- ============================================================================

structure ZCyc8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int

def ZCyc8.zero : ZCyc8 := ⟨0, 0, 0, 0⟩
def ZCyc8.one  : ZCyc8 := ⟨1, 0, 0, 0⟩
def ZCyc8.mone : ZCyc8 := ⟨-1, 0, 0, 0⟩
def ZCyc8.im   : ZCyc8 := ⟨0, 0, 1, 0⟩
def ZCyc8.mim  : ZCyc8 := ⟨0, 0, -1, 0⟩
def ZCyc8.z8   : ZCyc8 := ⟨0, 1, 0, 0⟩
def ZCyc8.z8b  : ZCyc8 := ⟨0, 0, 0, -1⟩
def ZCyc8.mz8  : ZCyc8 := ⟨0, -1, 0, 0⟩
def ZCyc8.mz8b : ZCyc8 := ⟨0, 0, 0, 1⟩
def ZCyc8.sqrt2 : ZCyc8 := ⟨0, 1, 0, -1⟩

def ZCyc8.add (x y : ZCyc8) : ZCyc8 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def ZCyc8.mul (x y : ZCyc8) : ZCyc8 :=
  ⟨ x.c0 * y.c0 - x.c1 * y.c3 - x.c2 * y.c2 - x.c3 * y.c1,
    x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c3 - x.c3 * y.c2,
    x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3,
    x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 ⟩

def ZCyc8.conj (x : ZCyc8) : ZCyc8 :=
  ⟨x.c0, -x.c3, -x.c2, -x.c1⟩

def ZCyc8.eq (x y : ZCyc8) : Bool :=
  intEq x.c0 y.c0 && intEq x.c1 y.c1 && intEq x.c2 y.c2 && intEq x.c3 y.c3

-- Octahedron A_oct = [[0, B1, B2], [B1*, 0, B3], [B2*, B3*, 0]]:
-- B1 = [[1, 1], [1, -1]], B3 = [[1, 1], [i, -i]], B2 = [[-z8, -z8b], [-z8b, -z8]]
def AOct : List (List ZCyc8) := [
  [ZCyc8.zero, ZCyc8.zero, ZCyc8.one,  ZCyc8.one,  ZCyc8.mz8,  ZCyc8.mz8b],
  [ZCyc8.zero, ZCyc8.zero, ZCyc8.one,  ZCyc8.mone, ZCyc8.mz8b, ZCyc8.mz8],
  [ZCyc8.one,  ZCyc8.one,  ZCyc8.zero, ZCyc8.zero, ZCyc8.one,  ZCyc8.one],
  [ZCyc8.one,  ZCyc8.mone, ZCyc8.zero, ZCyc8.zero, ZCyc8.im,   ZCyc8.mim],
  [ZCyc8.mz8b, ZCyc8.mz8,  ZCyc8.one,  ZCyc8.mim,  ZCyc8.zero, ZCyc8.zero],
  [ZCyc8.mz8,  ZCyc8.mz8b, ZCyc8.one,  ZCyc8.im,   ZCyc8.zero, ZCyc8.zero]
]

def checkOctahedronMu8 : Bool :=
  let hermAndUnit := (List.range 6).all fun i =>
    let rowI := nthD AOct i []
    let diagZero := ZCyc8.eq (nthD rowI i ZCyc8.zero) ZCyc8.zero
    let degOk := (List.range 6).foldl (fun acc j =>
      let e := nthD rowI j ZCyc8.zero
      if ZCyc8.eq e ZCyc8.zero then acc else acc + 1) 0 == 4
    let entryOk := (List.range 6).all fun j =>
      let eij := nthD rowI j ZCyc8.zero
      let eji := nthD (nthD AOct j []) i ZCyc8.zero
      let modOk := ZCyc8.eq eij ZCyc8.zero || ZCyc8.eq (ZCyc8.mul eij (ZCyc8.conj eij)) ZCyc8.one
      ZCyc8.eq eji (ZCyc8.conj eij) && modOk
    diagZero && degOk && entryOk
  let quadOk := (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      let sq_ij := (List.range 6).foldl (fun acc r =>
        ZCyc8.add acc (ZCyc8.mul (nthD (nthD AOct i []) r ZCyc8.zero)
                                 (nthD (nthD AOct r []) j ZCyc8.zero))) ZCyc8.zero
      let lin_ij := ZCyc8.mul ZCyc8.sqrt2 (nthD (nthD AOct i []) j ZCyc8.zero)
      let lhs := ZCyc8.add sq_ij lin_ij
      let rhs : ZCyc8 := if i == j then ⟨4, 0, 0, 0⟩ else ZCyc8.zero
      ZCyc8.eq lhs rhs
  hermAndUnit && quadOk

end QuantumFrustration


