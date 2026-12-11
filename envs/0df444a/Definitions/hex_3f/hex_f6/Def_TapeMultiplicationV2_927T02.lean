-- Prove2me | Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
-- name    : TapeMultiplicationV2_927T02
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T15:56:37.900016+00:00
-- url     : https://prove2.me/theorems/3ff6409e-cbed-5e32-a471-c12c96676194
-- title:
--   Core Lean 4 Definitions for Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence,
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certificates in Lean 4** (`ARR-2026-6W84HHWBAA927T02`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/TapeMultiplicationV2.lean` ([AIRR.SCIENCE record `ARR-2026-6W84HHWBAA927T02`](https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean (definitions)

/-
  TapeMultiplicationV2.lean
  Standalone zero-dependency Lean 4.36.0 kernel (0 sorry, 0 native_decide, 0 custom axioms, 0 warnings)
  for ARR-2026-6W84HHWBAA927T02 v2.
-/

namespace TapeMulV2

/-! Auxiliary arithmetic helpers (zero Mathlib) -/

/-! ============================================================================
    PILLAR 1: ARBITRARY-DEPTH DYADIC WALSH-HADAMARD THEORY & TRANSPOSITION
    ============================================================================ -/

inductive DyadicVec : Nat → Type
  | leaf : Int → DyadicVec 0
  | node : {k : Nat} → DyadicVec k → DyadicVec k → DyadicVec (k + 1)
  deriving Repr, DecidableEq

namespace DyadicVec

def add : {k : Nat} → DyadicVec k → DyadicVec k → DyadicVec k
  | 0, leaf x, leaf y => leaf (x + y)
  | _ + 1, node u₁ u₂, node v₁ v₂ => node (add u₁ v₁) (add u₂ v₂)

def sub : {k : Nat} → DyadicVec k → DyadicVec k → DyadicVec k
  | 0, leaf x, leaf y => leaf (x - y)
  | _ + 1, node u₁ u₂, node v₁ v₂ => node (sub u₁ v₁) (sub u₂ v₂)

def scale (c : Int) : {k : Nat} → DyadicVec k → DyadicVec k
  | 0, leaf x => leaf (c * x)
  | _ + 1, node u₁ u₂ => node (scale c u₁) (scale c u₂)

def hadamardMul : {k : Nat} → DyadicVec k → DyadicVec k → DyadicVec k
  | 0, leaf x, leaf y => leaf (x * y)
  | _ + 1, node u₁ u₂, node v₁ v₂ => node (hadamardMul u₁ v₁) (hadamardMul u₂ v₂)

def innerProd : {k : Nat} → DyadicVec k → DyadicVec k → Int
  | 0, leaf x, leaf y => x * y
  | _ + 1, node u₁ u₂, node v₁ v₂ => innerProd u₁ v₁ + innerProd u₂ v₂

def energy {k : Nat} (v : DyadicVec k) : Int :=
  innerProd v v

def l1Norm : {k : Nat} → DyadicVec k → Nat
  | 0, leaf x => x.natAbs
  | _ + 1, node u₁ u₂ => l1Norm u₁ + l1Norm u₂

def lInfNorm : {k : Nat} → DyadicVec k → Nat
  | 0, leaf x => x.natAbs
  | _ + 1, node u₁ u₂ => max (lInfNorm u₁) (lInfNorm u₂)

def support : {k : Nat} → DyadicVec k → Nat
  | 0, leaf x => if x = 0 then 0 else 1
  | _ + 1, node u₁ u₂ => support u₁ + support u₂

/-- Recursive butterfly Walsh-Hadamard transform H_k on Z^(2^k). -/
def wht : {k : Nat} → DyadicVec k → DyadicVec k
  | 0, leaf x => leaf x
  | _ + 1, node u₁ u₂ =>
      let w₁ := wht u₁
      let w₂ := wht u₂
      node (add w₁ w₂) (sub w₁ w₂)

/-- Recursive dyadic XOR-convolution (u *_\oplus v)_t = sum_s u_s v_{s xor t}. -/
def xorConv : {k : Nat} → DyadicVec k → DyadicVec k → DyadicVec k
  | 0, leaf x, leaf y => leaf (x * y)
  | _ + 1, node u₁ u₂, node v₁ v₂ =>
      node (add (xorConv u₁ v₁) (xorConv u₂ v₂))
           (add (xorConv u₁ v₂) (xorConv u₂ v₁))

/-! Uncertainty inequalities for arbitrary depth k -/

end DyadicVec

/-! Exact Rectangular M x N Transposition Involution & 2D Dyadic Block Factorization -/

def rectTranspose (M N idx : Nat) : Nat :=
  (idx % N) * M + idx / N

/-- Nested dyadic 2D matrix of shape 2^a x 2^b with definitional flattening into DyadicVec (b + a). -/
inductive DyadicMat : Nat → Nat → Type
  | rowLeaf {b : Nat} : DyadicVec b → DyadicMat 0 b
  | rowNode {a b : Nat} : DyadicMat a b → DyadicMat a b → DyadicMat (a + 1) b

namespace DyadicMat

def flatten : {a b : Nat} → DyadicMat a b → DyadicVec (b + a)
  | 0, _, rowLeaf v => v
  | _ + 1, _, rowNode m₁ m₂ => DyadicVec.node (flatten m₁) (flatten m₂)

def mapRows {a b : Nat} (f : DyadicVec b → DyadicVec b) : DyadicMat a b → DyadicMat a b
  | rowLeaf v => rowLeaf (f v)
  | rowNode m₁ m₂ => rowNode (mapRows f m₁) (mapRows f m₂)

def addMat : {a b : Nat} → DyadicMat a b → DyadicMat a b → DyadicMat a b
  | 0, _, rowLeaf u, rowLeaf v => rowLeaf (DyadicVec.add u v)
  | _ + 1, _, rowNode m₁ m₂, rowNode n₁ n₂ => rowNode (addMat m₁ n₁) (addMat m₂ n₂)

def subMat : {a b : Nat} → DyadicMat a b → DyadicMat a b → DyadicMat a b
  | 0, _, rowLeaf u, rowLeaf v => rowLeaf (DyadicVec.sub u v)
  | _ + 1, _, rowNode m₁ m₂, rowNode n₁ n₂ => rowNode (subMat m₁ n₁) (subMat m₂ n₂)

def whtCols : {a b : Nat} → DyadicMat a b → DyadicMat a b
  | 0, _, rowLeaf v => rowLeaf v
  | _ + 1, _, rowNode m₁ m₂ =>
      let w₁ := whtCols m₁
      let w₂ := whtCols m₂
      rowNode (addMat w₁ w₂) (subMat w₁ w₂)

/-- Convert a length-2^b vector into a 2^b x 1 dyadic column matrix. -/
def ofVecCol : {b : Nat} → DyadicVec b → DyadicMat b 0
  | 0, DyadicVec.leaf x => rowLeaf (DyadicVec.leaf x)
  | _ + 1, DyadicVec.node u v => rowNode (ofVecCol u) (ofVecCol v)

/-- Zip two 2^b x 2^a dyadic matrices column-wise into a 2^b x 2^(a+1) matrix. -/
def zipCols : {b a : Nat} → DyadicMat b a → DyadicMat b a → DyadicMat b (a + 1)
  | 0, _, rowLeaf u, rowLeaf v => rowLeaf (DyadicVec.node u v)
  | _ + 1, _, rowNode m₁ m₂, rowNode n₁ n₂ => rowNode (zipCols m₁ n₁) (zipCols m₂ n₂)

/-- Structural dyadic matrix transposition T : DyadicMat a b -> DyadicMat b a. -/
def transpose : {a b : Nat} → DyadicMat a b → DyadicMat b a
  | 0, _, rowLeaf v => ofVecCol v
  | _ + 1, _, rowNode m₁ m₂ => zipCols (transpose m₁) (transpose m₂)

end DyadicMat

/-! ============================================================================
    PILLAR 2: ARBITRARY-k PAIRWISE-COPRIME CRT, DYNAMIC RANGE & MERSENNE GCD
    ============================================================================ -/

/-- Constructive extended Euclidean algorithm returning (u, v) with a*u + b*v = gcd(a, b). -/
def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
      let (u', v') := extGcd (b % (a + 1)) (a + 1)
      (v' - ((b / (a + 1) : Nat) : Int) * u', u')
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

def listProd : List Nat → Nat
  | [] => 1
  | m :: ms => m * listProd ms

def AllPos : List Nat → Prop
  | [] => True
  | m :: ms => 0 < m ∧ AllPos ms

def CoprimeToAll (m : Nat) : List Nat → Prop
  | [] => True
  | n :: ns => Nat.gcd m n = 1 ∧ CoprimeToAll m ns

def PairwiseCoprime : List Nat → Prop
  | [] => True
  | m :: ms => CoprimeToAll m ms ∧ PairwiseCoprime ms

/-- Two-modulus constructive CRT combiner over Z using extGcd. -/
def crtPair (m₁ m₂ : Nat) (r₁ r₂ : Int) : Int :=
  let (u, v) := extGcd m₁ m₂
  r₁ * v * (m₂ : Int) + r₂ * u * (m₁ : Int)

def crtReconstructRaw : List (Nat × Int) → Int
  | [] => 0
  | (m, r) :: rest =>
      let xRest := crtReconstructRaw rest
      let mRest := listProd (rest.map Prod.fst)
      crtPair m mRest r xRest

def crtReconstruct (pairs : List (Nat × Int)) : Int :=
  crtReconstructRaw pairs % (listProd (pairs.map Prod.fst) : Int)

def SatisfiesResidues (X : Int) : List (Nat × Int) → Prop
  | [] => True
  | (m, r) :: rest => (m : Int) ∣ (X - r) ∧ SatisfiesResidues X rest

/-! Theorem 2.4: Inductive Mersenne-GCD Coprimality Law gcd(2^a - 1, 2^b - 1) = 2^(gcd a b) - 1 -/

/-! ============================================================================
    PILLAR 3: COMPLETE INTEGER NEWTON ISQRT CONVERGENCE & 2^k RECIPROCAL LAW
    ============================================================================ -/

def newtonStep (N s : Nat) : Nat :=
  (s + N / s) / 2

/-- Total well-founded integer Newton square-root algorithm (for N >= 1, s >= 1). -/
def newtonIsqrtAux (N s : Nat) : Nat :=
  if _ : 0 < s then
    let s' := newtonStep N s
    if _ : s' < s then
      newtonIsqrtAux N s'
    else
      s
  else
    0
termination_by s

/-- Clean total wrapper handling N = 0 as well as all N >= 1. -/
def newtonIsqrt (N : Nat) : Nat :=
  if N = 0 then 0 else newtonIsqrtAux N N

/-- Iterative cleared-integer Newton reciprocal step (S, x) |-> (S^2, x*(2*S - d*x)). -/
def newtonRecipIter (d : Int) : Nat → Int → Int → Int × Int
  | 0, S, x => (S, x)
  | k + 1, S, x =>
      let (Sk, xk) := newtonRecipIter d k S x
      (Sk * Sk, xk * (2 * Sk - d * xk))

/-! ============================================================================
    PILLAR 4: PELL UNPAID-ENTROPY HIERARCHY, EXACT F(m)=ceil(2*sqrt(m)) &
              CONSTRUCTIVE NON-ASYMPTOTIC Theta(n sqrt(log2 n)) SEPARATION
    ============================================================================ -/

/-- Pell-Lucas convergent sequence (P_j, Q_j) for sqrt(2):
    P_0 = 1, Q_0 = 1;  P_{j+1} = P_j + 2*Q_j, Q_{j+1} = P_j + Q_j. -/
def pellPair : Nat → Nat × Nat
  | 0 => (1, 1)
  | j + 1 =>
      let (p, q) := pellPair j
      (p + 2 * q, p + q)

/-! Theorem 4.2: Exact Discrete Product-Sum Optimality F(m) = ceil(2*sqrt(m)) -/

/-- Exact integer ceiling of 2*sqrt(m) computed via verified newtonIsqrt. -/
def ceilTwoSqrt (m : Nat) : Nat :=
  let r := newtonIsqrt (4 * m)
  if r * r = 4 * m then r else r + 1

/-! Theorem 4.3: TRUE Constructive Non-Asymptotic Theta(n * sqrt(log2 n)) Separation
    using real Nat.log2 and exact ceilTwoSqrt. -/

end TapeMulV2


