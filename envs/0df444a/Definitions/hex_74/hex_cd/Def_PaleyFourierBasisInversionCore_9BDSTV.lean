-- Prove2me | Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV
-- name    : PaleyFourierBasisInversionCore_9BDSTV
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T17:29:22.164843+00:00
-- url     : https://prove2.me/theorems/74cde01d-a3eb-5e4d-a181-dbe2f37ca8a0
-- title:
--   Core Lean 4 Definitions for Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optim
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order Paley Graphs** (`ARR-2026-2CJ7TX3JG69BDSTV`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/PaleyFourierBasisInversionCore.lean` ([AIRR.SCIENCE record `ARR-2026-2CJ7TX3JG69BDSTV`](https://airr.science/papers/ARR-2026-2CJ7TX3JG69BDSTV/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order P", AIRR.SCIENCE record ARR-2026-2CJ7TX3JG69BDSTV, https://airr.science/papers/ARR-2026-2CJ7TX3JG69BDSTV/ â€” src/lean/PaleyFourierBasisInversionCore.lean (definitions)

/-
  PaleyFourierBasisInversionCore.lean
  Standalone Mathlib-free constructive Lean 4.36.0 formalization for Frontier F70:
  "Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational
   Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order Paley Graphs"
  (ARR-2026-2CJ7TX3JG69BDSTV).

  Axiom discipline: zero sorryAx, zero Classical.choice, zero Lean.ofReduceBool.
-/

namespace F70PaleyBasis

def eqInt (a b : Int) : Bool := decide (a = b)

-- ============================================================================
-- Section 1: Universal Parametric Bose-Mesner Algebra A_q = span{I, B, J}
-- ============================================================================

/-- Element a*I + b*B + c*J in the 3-dimensional commutative Bose-Mesner algebra
    with B^2 = (q-1)*B, B*J = J*B = (q-1)*J, and J^2 = m*J. -/
structure BM where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

def bmAdd (x y : BM) : BM := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def bmSub (x y : BM) : BM := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def bmScale (k : Int) (x : BM) : BM := ⟨k * x.a, k * x.b, k * x.c⟩
def bmI (k : Int) : BM := ⟨k, 0, 0⟩

def bmMul (q m : Int) (x y : BM) : BM :=
  ⟨x.a * y.a,
   x.a * y.b + x.b * y.a + (q - 1) * x.b * y.b,
   x.a * y.c + x.c * y.a + (q - 1) * (x.b * y.c + x.c * y.b) + m * x.c * y.c⟩

-- Helper for universal Int polynomial cancellation via elementary Int distributivity

-- ============================================================================
-- Section 2: Concrete Finite-Field Certificates on P(9) (q=3) and P(25) (q=5)
-- ============================================================================

-- F_9 = F_3[t] / (t^2 + 1), represented as pairs (a, b) with a, b in {0, 1, 2}
-- Generator g = (1, 1) has order 8:
-- g^0=(1,0), g^1=(1,1), g^2=(0,2), g^3=(1,2), g^4=(2,0), g^5=(2,2), g^6=(0,1), g^7=(2,1)
def f9Pow : Nat → Nat × Nat
  | 0 => (1, 0) | 1 => (1, 1) | 2 => (0, 2) | 3 => (1, 2)
  | 4 => (2, 0) | 5 => (2, 2) | 6 => (0, 1) | _ => (2, 1)

def f9Add (x y : Nat × Nat) : Nat × Nat := ((x.1 + y.1) % 3, (x.2 + y.2) % 3)
def f9Sub (x y : Nat × Nat) : Nat × Nat := ((x.1 + 3 - y.1) % 3, (x.2 + 3 - y.2) % 3)

-- N_1 in F_9^* = {g^{2k} : k=0..3} = {(1,0), (0,2), (2,0), (0,1)} with eta = (+1, -1, +1, -1)
def f9_f1 (x : Nat × Nat) : Int :=
  if x == (1, 0) || x == (2, 0) then 1
  else if x == (0, 2) || x == (0, 1) then -1
  else 0

def f9_h (x : Nat × Nat) : Int := f9_f1 (f9Add x (1, 0))

-- H_nz[i, j] = h(g^{(i - j) mod 8}) for i, j in 0..7
def H9nz (i j : Nat) : Int := f9_h (f9Pow ((i + 8 - j) % 8))

-- T[j, i] = 1 iff Tr(g^{j - i}) = 0 iff first coord of g^{(j - i) mod 8} is 0
def T9 (j i : Nat) : Int :=
  if (f9Pow ((j + 8 - i) % 8)).1 == 0 then 1 else 0

-- Paley graph P(9) adjacency: x - y is a square in F_9^* = {(1,0),(0,2),(2,0),(0,1)}
def f9Elem (idx : Nat) : Nat × Nat :=
  if idx == 0 then (0, 0) else f9Pow (idx - 1)

def isSqF9 (x : Nat × Nat) : Bool :=
  x == (1, 0) || x == (0, 2) || x == (2, 0) || x == (0, 1)

def A9 (u v : Nat) : Int :=
  if isSqF9 (f9Sub (f9Elem u) (f9Elem v)) then 1 else 0

def H9full (u j : Nat) : Int :=
  if u == 0 then 1 else H9nz (u - 1) j

def checkP9Complete : Bool :=
  let idx8 := [0, 1, 2, 3, 4, 5, 6, 7]
  let idx9 := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  -- (1) Disjoint support of H9nz^T and T9, and exact sparse ternary inverse (H^T - T) H = 3 I_8
  let invOk := idx8.all fun a => idx8.all fun b =>
    let disj := eqInt (H9nz b a * T9 a b) 0
    let prod := idx8.foldl (fun acc x => acc + (H9nz x a - T9 a x) * H9nz x b) 0
    disj && eqInt prod (if a == b then 3 else 0)
  -- (2) Exact Gram on both eigenspaces + orthogonality H_sq^T H_nsq = 0
  let gramOk := [0, 1, 2, 3].all fun a => [0, 1, 2, 3].all fun b =>
    let gsq := idx9.foldl (fun acc u => acc + H9full u (2 * a) * H9full u (2 * b)) 0
    let gnsq := idx9.foldl (fun acc u => acc + H9full u (2 * a + 1) * H9full u (2 * b + 1)) 0
    let cross := idx9.foldl (fun acc u => acc + H9full u (2 * a) * H9full u (2 * b + 1)) 0
    let exp := if a == b then 4 else if (a + 4 - b) % 2 == 0 then 1 else 2
    eqInt gsq exp && eqInt gnsq exp && eqInt cross 0
  -- (3) Exact Paley P(9) eigenspace equations: A9 H_sq = (+1) H_sq and A9 H_nsq = (-2) H_nsq
  let eigOk := idx9.all fun u => [0, 1, 2, 3].all fun a =>
    let lhsSq := idx9.foldl (fun acc v => acc + A9 u v * H9full v (2 * a)) 0
    let lhsNsq := idx9.foldl (fun acc v => acc + A9 u v * H9full v (2 * a + 1)) 0
    eqInt lhsSq (H9full u (2 * a)) && eqInt lhsNsq ((-2) * H9full u (2 * a + 1))
  invOk && gramOk && eigOk

-- F_25 = F_5[t] / (t^2 - 2), generator g = (2, 1) has order 24
def f25Mul (x y : Nat × Nat) : Nat × Nat :=
  ((x.1 * y.1 + 2 * x.2 * y.2) % 5, (x.1 * y.2 + x.2 * y.1) % 5)

def f25Pow : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 => f25Mul (f25Pow n) (2, 1)

def f25Add (x y : Nat × Nat) : Nat × Nat := ((x.1 + y.1) % 5, (x.2 + y.2) % 5)

-- N_1 in F_25^* = {g^{4k} : k=0..5}, eta(g^{4k}) = (-1)^k
def f25_f1 (x : Nat × Nat) : Int :=
  if x == f25Pow 0 || x == f25Pow 8 || x == f25Pow 16 then 1
  else if x == f25Pow 4 || x == f25Pow 12 || x == f25Pow 20 then -1
  else 0

def f25_h (x : Nat × Nat) : Int := f25_f1 (f25Add x (1, 0))
def H25nz (i j : Nat) : Int := f25_h (f25Pow ((i + 24 - j) % 24))
def T25 (j i : Nat) : Int := if (f25Pow ((j + 24 - i) % 24)).1 == 0 then 1 else 0

-- By multiplicative circulant symmetry on F_25^*, Row 0 of (H^T - T)H = 5 e_0 proves all 24 rows!
def checkP25CirculantRow0 : Bool :=
  let idx24 := List.range 24
  let ordOk := (f25Pow 24 == (1, 0)) && !(f25Pow 12 == (1, 0)) && !(f25Pow 8 == (1, 0))
  let invRow0 := idx24.all fun b =>
    let disj := eqInt (H25nz b 0 * T25 0 b) 0
    let prod := idx24.foldl (fun acc x => acc + (H25nz x 0 - T25 0 x) * H25nz x b) 0
    disj && eqInt prod (if b == 0 then 5 else 0)
  -- Check exact circulant first row of G_sq on F_25 (add +1 from x=0) for all 12 square shifts 2b:
  let gramRow0 := (List.range 12).all fun b =>
    let ip := 1 + idx24.foldl (fun acc x => acc + H25nz x 0 * H25nz x (2 * b)) 0
    let exp := if b == 0 then 6 else if b % 3 == 0 then 1 else 2
    eqInt ip exp
  -- Check cross orthogonality row 0 (alpha=1 vs all 12 nonsquare shifts 2b+1):
  let crossRow0 := (List.range 12).all fun b =>
    let ip := 1 + idx24.foldl (fun acc x => acc + H25nz x 0 * H25nz x (2 * b + 1)) 0
    eqInt ip 0
  ordOk && invRow0 && gramRow0 && crossRow0

-- ============================================================================
-- Section 3: Exact Multiplicity, Trace, and Determinant-Exponent Identities
-- ============================================================================

end F70PaleyBasis


