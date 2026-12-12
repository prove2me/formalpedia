-- Prove2me | Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
-- name    : IsingPottsLadderV4_80HRKH
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T18:36:46.850068+00:00
-- url     : https://prove2.me/theorems/d1ae3b82-b8d9-520c-86b1-d0894d955d48
-- title:
--   Core Lean 4 Definitions for From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbit
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/IsingPottsLadderV4.lean` ([AIRR.SCIENCE record `ARR-2026-7PRDH0DHH280HRKH`](https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean (definitions)

/-
  IsingPottsLadderV4.lean — Standalone Mathlib-Free Lean 4.36.0 Formalization
  for AIRR Record ARR-2026-7PRDH0DHH280HRKH v4:
    "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction,
     Multi-Time Osterwalder-Seiler GNS Quotients, Arbitrary-q Potts Chains, and
     Symmetry-Resolved 2-Leg Ising Ladders"

  Zero Mathlib, compiled with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`,
  zero custom axioms.
-/

namespace IsingPottsLadderV4

/-! ## Section 1: Exact Rational Type `Q`, List/Finite Sum Helpers, and Non-Circular Microscopic Path Sums -/

structure Q where
  num : Int
  den : Nat
  hden : 0 < den
deriving Repr

def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance (a b : Q) : Decidable (qLt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))
instance (a b : Q) : Decidable (qLe a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

def sumFin (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumFin f m + f m

/-- Exact sum of an integer-valued function over an arbitrary finite list of microscopic histories. -/
def listSum {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + listSum f xs

/-- Explicit Cartesian enumeration of all `|states|^n` spin tail histories `List α` of length `n`
    (zero transfer-matrix multiplication anywhere in its definition). -/
def allHistories {α : Type} (states : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => states.flatMap (fun s => (allHistories states n).map (fun rest => s :: rest))

/-- Explicit microscopic Boltzmann edge-weight product `∏_{k=0}^{n-1} K(σ_k, σ_{k+1})` along
    an explicit spin history `s0 :: tail` (zero matrix multiplication). -/
def edgeWeightProd {α : Type} (K : α → α → Int) : α → List α → Int
  | _, [] => 1
  | s0, s1 :: rest => K s0 s1 * edgeWeightProd K s1 rest

/-- Final spin `σ_n` of an explicit spin history `s0 :: tail`. -/
def finalSpin {α : Type} : α → List α → α
  | s0, [] => s0
  | _, s1 :: rest => finalSpin s1 rest

/-- Non-circular microscopic open-boundary Boltzmann path sum over ALL `|states|^(n+1)` explicit
    spin histories `(s0, s1, ..., sn)` weighted by `f(s0) * g(sn) * ∏ K(s_k, s_{k+1})`. -/
def microscopicOpenPathSum {α : Type} (states : List α) (K : α → α → Int) (f g : α → Int) (n : Nat) : Int :=
  listSum (fun s0 =>
    listSum (fun tail =>
      f s0 * g (finalSpin s0 tail) * edgeWeightProd K s0 tail) (allHistories states n)) states

/-- Non-circular microscopic periodic-ring Boltzmann partition sum over ALL `|states|^(n+1)` explicit
    spin histories `(s0, s1, ..., sn)` with closing bond `K(sn, s0)`:
    `Z_per(n+1) = ∑_{s0..sn} (∏_{k=0}^{n-1} K(s_k, s_{k+1})) * K(sn, s0)`. -/
def microscopicPeriodicPathSum {α : Type} (states : List α) (K : α → α → Int) (n : Nat) : Int :=
  listSum (fun s0 =>
    listSum (fun tail =>
      edgeWeightProd K s0 tail * K (finalSpin s0 tail) s0) (allHistories states n)) states

/-- Single-step transfer operator `(T_K v)(s) = ∑_{s' ∈ states} K(s, s') * v(s')`. -/
def transferStep {α : Type} (states : List α) (K : α → α → Int) (v : α → Int) (s : α) : Int :=
  listSum (fun s' => K s s' * v s') states

def transferPow {α : Type} (states : List α) (K : α → α → Int) (v : α → Int) : Nat → α → Int
  | 0 => v
  | n + 1 => transferStep states K (transferPow states K v n)

/-! ## Section 2: Theorem 1 — Arbitrary-Field (h ≠ 0) Open & Periodic Z2 Ising Transfer Matrix -/

structure Mat2 where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
deriving Repr, DecidableEq

def mat2Mul (A B : Mat2) : Mat2 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

def mat2Id : Mat2 := ⟨1, 0, 0, 1⟩

def mat2Pow (A : Mat2) : Nat → Mat2
  | 0 => mat2Id
  | n + 1 => mat2Mul A (mat2Pow A n)

def mat2Tr (A : Mat2) : Int := A.m00 + A.m11
def mat2Det (A : Mat2) : Int := A.m00 * A.m11 - A.m01 * A.m10
def mat2Quad (A : Mat2) (x0 x1 y0 y1 : Int) : Int :=
  x0 * (A.m00 * y0 + A.m01 * y1) + x1 * (A.m10 * y0 + A.m11 * y1)

/-! ## Section 3: Theorem 2 — Exact Multi-Time Osterwalder-Seiler Reflection Positivity & GNS Quotient -/

/-- Unnormalized multi-time Osterwalder-Seiler reflection pairing over ALL `2 * (M^2)` reflected
    two-sided histories `(s_0, tail_-, tail_+)` (`M = 2^T`):
    `<F, Θ G>_OS = ∑_{s0 ∈ {0,1}} ∑_{i<M} ∑_{j<M} F(s0, i) * G(s0, j) * W_+(s0, i) * W_+(s0, j)`. -/
def osPairing (Wplus F G : Bool → Nat → Int) (M : Nat) : Int :=
  sumFin (fun i => sumFin (fun j => (F false i * Wplus false i) * (G false j * Wplus false j)) M) M +
  sumFin (fun i => sumFin (fun j => (F true i * Wplus true i) * (G true j * Wplus true j)) M) M

/-- Boundary-projected amplitude `Phi_T(F)(s0) = ∑_{i<M} F(s0, i) * W_+(s0, i)`. -/
def osBoundaryProj (Wplus F : Bool → Nat → Int) (M : Nat) (s0 : Bool) : Int :=
  sumFin (fun i => F s0 i * Wplus s0 i) M

/-- Explicit OS null-basis vector `N_{sStar, k}` (`sStar ∈ {false, true}`, `1 <= k < M`). -/
def osNullVec (Wplus : Bool → Nat → Int) (sStar : Bool) (k : Nat) (s : Bool) (i : Nat) : Int :=
  if s = sStar then (if i = 0 then Wplus sStar k else if i = k then -Wplus sStar 0 else 0) else 0

/-! ## Section 4: Theorem 3 — Arbitrary-Rank q-State Potts Chain (q >= 2) & Antiferromagnetic Mass-Gap Floor -/

/-- Exact `q`-state Potts transfer matrix `T_{ij} = a` if `i = j` else `b` (`a = e^β, b = 1`). -/
def pottsMat (a b : Int) (i j : Nat) : Int := if i = j then a else b

/-- State list `[0, 1, ..., q-1]` for `q`-state Potts chain. -/
def natStates : Nat → List Nat
  | 0 => []
  | m + 1 => natStates m ++ [m]

/-- Matrix-vector action `(T v)_i = ∑_{j<q} T_{ij} v_j`. -/
def pottsApply (q : Nat) (a b : Int) (v : Nat → Int) (i : Nat) : Int :=
  sumFin (fun j => pottsMat a b i j * v j) q

def pottsApplyPow (q : Nat) (a b : Int) (v : Nat → Int) : Nat → Nat → Int
  | 0 => v
  | n + 1 => pottsApply q a b (pottsApplyPow q a b v n)

/-- Closed-form scaled entries of `q * T_Potts^n`. -/
def pottsDiagScaled (q : Nat) (a b : Int) (n : Nat) : Int :=
  (a + ((q : Int) - 1) * b) ^ n + ((q : Int) - 1) * (a - b) ^ n

def pottsOffScaled (q : Nat) (a b : Int) (n : Nat) : Int :=
  (a + ((q : Int) - 1) * b) ^ n - (a - b) ^ n

/-! ## Section 5: Theorem 4 — Symmetry-Resolved 2-Leg Coupled Ising Ladder (4×4 Transfer Matrix, Width L = 2) -/

/-- Scaled `4×4` 2-leg Ising ladder transfer matrix `\tilde{T}_lad(x, s) = x*s * T_phys`
    in basis `(++, --, +-, -+)`, where `x = e^{2 K_par}`, `y = s^2 = e^{2 K_perp}`. -/
def ladderEntry (x s : Int) (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => s * s * x * x
  | 1, 1 => s * s * x * x
  | 0, 1 => s * s
  | 1, 0 => s * s
  | 2, 2 => x * x
  | 3, 3 => x * x
  | 2, 3 => 1
  | 3, 2 => 1
  | _, _ => x * s

/-- Orthogonal `Z2 × Z2` symmetry transform `V = sqrt(2) * U` (columns `u1, u2, v1, v2`). -/
def symBasis (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => 1 | 1, 0 => 1
  | 2, 1 => 1 | 3, 1 => 1
  | 0, 2 => 1 | 1, 2 => -1
  | 2, 3 => 1 | 3, 3 => -1
  | _, _ => 0

def mat4MulEntry (A B : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def ladderBlockDiag (x s : Int) (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => 2 * (s * s * (x * x + 1))
  | 0, 1 => 2 * (2 * x * s)
  | 1, 0 => 2 * (2 * x * s)
  | 1, 1 => 2 * (x * x + 1)
  | 2, 2 => 2 * (s * s * (x * x - 1))
  | 3, 3 => 2 * (x * x - 1)
  | _, _ => 0

def fin4States : List (Fin 4) := [0, 1, 2, 3]

def mat4Apply (K : Fin 4 → Fin 4 → Int) (v : Fin 4 → Int) (i : Fin 4) : Int :=
  K i 0 * v 0 + K i 1 * v 1 + K i 2 * v 2 + K i 3 * v 3

def mat4ApplyPow (K : Fin 4 → Fin 4 → Int) (v : Fin 4 → Int) : Nat → Fin 4 → Int
  | 0 => v
  | n + 1 => mat4Apply K (mat4ApplyPow K v n)

/-- Homogeneous characteristic polynomial of the `2×2` even block in rational variables
    `x = xn/xd`, `y = yn/yd`:
    `P_hom(xn, xd, yn, yd, lam) = (lam - yn*(xn^2+xd^2)) * (lam - yd*(xn^2+xd^2)) - 4*xn^2*xd^2*yn*yd`. -/
def pEvenHom (xn xd yn yd lam : Int) : Int :=
  (lam - yn * (xn * xn + xd * xd)) * (lam - yd * (xn * xn + xd * xd)) -
  4 * xn * xn * xd * xd * yn * yd

/-- Ratio polynomial `qRatioHom xn xd yn yd un ud` for `u = un/ud = λ / mu1` at `x = xn/xd`, `y = yn/yd`. -/
def qRatioHom (xn xd yn yd un ud : Int) : Int :=
  (un * (xn * xn - xd * xd) - ud * (xn * xn + xd * xd)) *
  (yn * un * (xn * xn - xd * xd) - yd * ud * (xn * xn + xd * xd)) -
  4 * xn * xn * xd * xd * yd * ud * ud

/-- Explicit rank-1 outer-product vector `v(s) = (s, s, 1, 1)` for `T_lad(1, s)`. -/
def ladderRank1Vec (s : Int) (i : Fin 4) : Int :=
  match i.val with
  | 0 | 1 => s
  | _ => 1

/-! ## Section 6: Finite Benchmark Certificates (Zero-Axiom Kernel Decidable Checks) -/

end IsingPottsLadderV4


