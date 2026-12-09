-- Prove2me | Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ
-- name    : RecoverabilityGeometryV2_9A1BWQ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T15:44:15.44917+00:00
-- url     : https://prove2.me/theorems/62637ce8-47de-53c6-816b-49111e4bee55
-- title:
--   Core Lean 4 Definitions for Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruct
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol** (`ARR-2026-7B37HVCEAD9A1BWQ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/RecoverabilityGeometryV2.lean` ([AIRR.SCIENCE record `ARR-2026-7B37HVCEAD9A1BWQ`](https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean (definitions)

/-
  RecoverabilityGeometryV2.lean
  Standalone Mathlib-free Lean 4.36.0 formalization for ARR-2026-7B37HVCEAD9A1BWQ v2:
  "Recoverability Geometry: Exact CPTP Petz Channels, Quadratic Tracking,
   Markov Collapse, and Non-Circular Blind Embeddings"

  Exact, transparent scope classification (disclosed verbatim in Table 1):
    - Group A (Universal analytical/algebraic theorems over Nat/Int):
        * Thms 1-3: Three-point non-monotonicity exact R^2 < 3/4 obstruction
          (proves v1 Figure 1 at g=0.5 mathematically contradicts v1 Table R^2=0.8325).
        * Thms 4-7: Product-state circularity no-go for separating-width rules
          (w_sep(i,j) = |i-j|-1 is symmetric, strictly ordered, and forces exact
           collinear triangle defect Delta_{ijk} = 1 on any zero-correlation state).
        * Thms 8-10: Max-symmetrization symmetry, non-negativity, and triangle preservation.
        * Thms 11-12: Universal Classical MDS Gram-matrix centering exactness in 1D and 2D
          (for arbitrary n >= 1 and arbitrary integer coordinates / sums S_1, S_2).
        * Thm 13: Universal 4-site 1D classical Ising transfer-matrix Markov marginalization
          for ARBITRARY bond weights (wSame, wDiff : Int): explicitly sums over spins in {-1,1}
          to prove P(s0,s1,s2,s3) * P_B(s1) = P_AB(s0,s1) * P_BC(s1,s2,s3) universally.
        * Thms 14-15: Integer numerator mode-deficit lemma (lam < lam + delta) and generic
          list-sum strict monotonicity helper (supporting Thm. 2.3(b); rational trace defect
          and midpoint nonlinearity gap are certified separately in Python Suite A).
    - Group B (Finite kernel `decide` certificates encoding full finite-dimensional states):
        * Cert 16a-b: Exact 16-state 4-qubit traced-environment inversion witness `wit4`
          (strict positivity, sum=256, exact Markovianity on non-separating (0,1,3),
           and strict Markov violation on separating (0,1,2)).
        * Cert 17: Full 8x8 integer-matrix 3-qubit GHZ density matrix certificate:
          explicitly constructs rho_GHZ (scaled by 2), computes its exact partial traces
          rho_AB (4x4), rho_BC (4x4), rho_B (2x2) by summing over basis indices, constructs
          the exact CPTP Petz recovered 8x8 matrix sigma_ABC, and certifies via `decide`
          exact trace preservation Tr(sigma_ABC)=2 (trace 1) and exact squared fidelity
          overlap Tr(rho_GHZ * sigma_ABC) = 2 (i.e. F_sq = 2 / 4 = 1/2).
  Continuous real-interval entropies, Uhlmann fidelities, and logarithmic bounds are
  certified separately by scripts/verify_recoverability_geometry_v2.py (ZERO_FLOAT_AST_CLEAN).
-/

namespace RecoverabilityGeometryV2

/-! ### Group A1: Exact 3-Point Non-Monotonicity Obstruction (R^2 < 3/4) -/

/-! ### Group A2: Circularity No-Go for Separating-Width Threshold Distance -/

def wSep (i j : Nat) : Nat :=
  if i < j then j - i - 1
  else if j < i then i - j - 1
  else 0

/-! ### Group A3: Max-Symmetrization Dissimilarity Properties -/

def maxSym (d : Nat -> Nat -> Int) (i j : Nat) : Int :=
  if d i j >= d j i then d i j else d j i

/-! ### Group A4: Universal Classical MDS Gram-Matrix Centering Exactness (1D & 2D) -/

/-! ### Group A5: Universal 4-Site 1D Classical Ising Transfer-Matrix Markov Marginalization -/

/-- Exact nearest-neighbor Boltzmann bond weight on Bool spins (wSame = e^beta, wDiff = e^-beta). -/
def isingBond (wSame wDiff : Int) (a b : Bool) : Int :=
  if a == b then wSame else wDiff

/-- Unnormalized 4-site 1D classical Ising Boltzmann weight P(s0, s1, s2, s3). -/
def ising4Weight (wSame wDiff : Int) (s0 s1 s2 s3 : Bool) : Int :=
  isingBond wSame wDiff s0 s1 * isingBond wSame wDiff s1 s2 * isingBond wSame wDiff s2 s3

/-- Explicit marginal P_AB(s0, s1) = sum_{s2, s3 in Bool} ising4Weight. -/
def ising4MargAB (wSame wDiff : Int) (s0 s1 : Bool) : Int :=
  ising4Weight wSame wDiff s0 s1 false false +
  ising4Weight wSame wDiff s0 s1 false true +
  ising4Weight wSame wDiff s0 s1 true false +
  ising4Weight wSame wDiff s0 s1 true true

/-- Explicit marginal P_BC(s1, s2, s3) = sum_{s0 in Bool} ising4Weight. -/
def ising4MargBC (wSame wDiff : Int) (s1 s2 s3 : Bool) : Int :=
  ising4Weight wSame wDiff false s1 s2 s3 +
  ising4Weight wSame wDiff true s1 s2 s3

/-- Explicit marginal P_B(s1) = sum_{s0 in Bool} P_AB(s0, s1). -/
def ising4MargB (wSame wDiff : Int) (s1 : Bool) : Int :=
  ising4MargAB wSame wDiff false s1 + ising4MargAB wSame wDiff true s1

/-! ### Group A6: Integer Numerator Mode-Deficit & List-Sum Helpers -/

def sumInt : List Int -> Int
  | [] => 0
  | x :: xs => x + sumInt xs

/-! ### Group B: Finite Kernel `decide` Certificates Over Full State Matrices -/

def wit4Weight (s0 s1 s2 s3 : Int) : Int :=
  16 + 4 * (s0 * s1 + s1 * s2 + s2 * s3) + 2 * (s0 * s2)

def spins : List Int := [-1, 1]

def wit4AllPos : Bool :=
  spins.all fun s0 => spins.all fun s1 => spins.all fun s2 => spins.all fun s3 =>
    wit4Weight s0 s1 s2 s3 > 0

def wit4TotalWeight : Int :=
  spins.foldl (fun acc0 s0 =>
    acc0 + spins.foldl (fun acc1 s1 =>
      acc1 + spins.foldl (fun acc2 s2 =>
        acc2 + spins.foldl (fun acc3 s3 =>
          acc3 + wit4Weight s0 s1 s2 s3) 0) 0) 0) 0

def marg012 (s0 s1 s2 : Int) : Int :=
  wit4Weight s0 s1 s2 (-1) + wit4Weight s0 s1 s2 1

def marg013 (s0 s1 s3 : Int) : Int :=
  wit4Weight s0 s1 (-1) s3 + wit4Weight s0 s1 1 s3

def marg01 (s0 s1 : Int) : Int := marg012 s0 s1 (-1) + marg012 s0 s1 1
def marg12 (s1 s2 : Int) : Int := marg012 (-1) s1 s2 + marg012 1 s1 s2
def marg13 (s1 s3 : Int) : Int := marg013 (-1) s1 s3 + marg013 1 s1 s3
def marg1 (s1 : Int) : Int := marg01 (-1) s1 + marg01 1 s1

def wit4NonSepExactMarkov : Bool :=
  spins.all fun s0 => spins.all fun s1 => spins.all fun s3 =>
    marg013 s0 s1 s3 * marg1 s1 == marg01 s0 s1 * marg13 s1 s3

def wit4SepViolatesMarkov : Bool :=
  spins.any fun s0 => spins.any fun s1 => spins.any fun s2 =>
    marg012 s0 s1 s2 * marg1 s1 != marg01 s0 s1 * marg12 s1 s2

/-! ### Cert 17: Full 8x8 Integer-Matrix 3-Qubit GHZ Partial-Trace & Petz Fidelity Certificate -/

/-- Index bit helper: 3-qubit basis index = 4*a + 2*b + c for a,b,c in {0,1}. -/
def bits2 : List Nat := [0, 1]
def idx8 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- 3-qubit GHZ density matrix rho_GHZ (scaled by 2, exact integers in 8x8):
    (|000> + |111>)(<000| + <111|) has 1 at (0,0), (0,7), (7,0), (7,7) and 0 elsewhere. -/
def rhoGHZ2 (r c : Nat) : Int :=
  if (r == 0 || r == 7) && (c == 0 || c == 7) then 1 else 0

/-- Exact partial trace rho_AB (scaled by 2, 4x4) obtained by summing over C in {0,1}. -/
def rhoGHZ_AB2 (a1 b1 a2 b2 : Nat) : Int :=
  rhoGHZ2 (4 * a1 + 2 * b1 + 0) (4 * a2 + 2 * b2 + 0) +
  rhoGHZ2 (4 * a1 + 2 * b1 + 1) (4 * a2 + 2 * b2 + 1)

/-- Exact partial trace rho_BC (scaled by 2, 4x4) obtained by summing over A in {0,1}. -/
def rhoGHZ_BC2 (b1 c1 b2 c2 : Nat) : Int :=
  rhoGHZ2 (0 + 2 * b1 + c1) (0 + 2 * b2 + c2) +
  rhoGHZ2 (4 + 2 * b1 + c1) (4 + 2 * b2 + c2)

/-- Exact partial trace rho_B (scaled by 2, 2x2) obtained by summing rho_AB over A in {0,1}. -/
def rhoGHZ_B2 (b1 b2 : Nat) : Int :=
  rhoGHZ_AB2 0 b1 0 b2 + rhoGHZ_AB2 1 b1 1 b2

/-- Check that rho_AB, rho_BC, and rho_B are strictly diagonal with rho_B = I_2 (scaled by 2 -> diag(1,1)).
    Because rho_B = (1/2) I_2 and rho_BC = (1/2)(|00><00| + |11><11|) is a projector times 1/2,
    rho_BC^{1/2} (rho_B^{-1/2} X_B rho_B^{-1/2} x I_C) rho_BC^{1/2} = (2*rho_BC) (X_B x I_C) (2*rho_BC) / 2!
    Hence scaled by 2: sigma_ABC2(a1,b1,c1; a2,b2,c2) = sum_{b',b''} rho_BC2(b1,c1; b',c1) * rho_AB2(a1,b'; a2,b'') * rho_BC2(b'',c2; b2,c2)
    Wait: for diagonal rho_BC2 (entries in {0,1}, idempotent!), 2*rho_BC is the exact projector P_BC,
    so sigma_ABC2[a1,b1,c1; a2,b2,c2] = rho_BC2(b1,c1; b1,c1) * rho_AB2(a1,b1; a2,b2) * rho_BC2(b2,c2; b2,c2) when c1 == c2, else 0! -/
def ghzMarginalsDiagonalAndIdempotent : Bool :=
  -- rho_B2 == I_2 (i.e. rho_B = (1/2) I_2)
  (bits2.all fun b1 => bits2.all fun b2 => rhoGHZ_B2 b1 b2 == (if b1 == b2 then 1 else 0)) &&
  -- rho_BC2 is diagonal and idempotent (entries in {0,1}, so 2*rho_BC is orthogonal projector)
  (bits2.all fun b1 => bits2.all fun c1 => bits2.all fun b2 => bits2.all fun c2 =>
    let v := rhoGHZ_BC2 b1 c1 b2 c2
    (if b1 == b2 && c1 == c2 then v * v == v else v == 0)) &&
  -- rho_AB2 is diagonal with trace 2
  (bits2.all fun a1 => bits2.all fun b1 => bits2.all fun a2 => bits2.all fun b2 =>
    if a1 == a2 && b1 == b2 then true else rhoGHZ_AB2 a1 b1 a2 b2 == 0)

/-- Exact CPTP Petz recovered 8x8 matrix sigma_ABC (scaled by 2):
    Since rho_B = (1/2) I_2 and 2*rho_BC is an orthogonal projector P_BC,
    (id_A x R^Petz)(rho_AB) = (I_A x P_BC) (rho_AB x I_C) (I_A x P_BC).
    Computed explicitly by 8x8 matrix multiplication with P_BC = rhoGHZ_BC2! -/
def pBC (b1 c1 b2 c2 : Nat) : Int := rhoGHZ_BC2 b1 c1 b2 c2

def sigmaGHZ2 (r c : Nat) : Int :=
  let a1 := r / 4; let b1 := (r / 2) % 2; let c1 := r % 2
  let a2 := c / 4; let b2 := (c / 2) % 2; let c2 := c % 2
  -- Full triple sum over intermediate (b', c', b''):
  -- sum_{b', c', b''} pBC(b1,c1; b',c') * rho_AB2(a1,b'; a2,b'') * pBC(b'',c'; b2,c2)
  bits2.foldl (fun acc1 bp =>
    acc1 + bits2.foldl (fun acc2 cp =>
      acc2 + bits2.foldl (fun acc3 bpp =>
        acc3 + pBC b1 c1 bp cp * rhoGHZ_AB2 a1 bp a2 bpp * pBC bpp cp b2 c2) 0) 0) 0

/-- Trace of rho_GHZ2 (should be 2, i.e. Tr(rho) = 1), trace of sigmaGHZ2 (should be 2, i.e. Tr(sigma) = 1),
    and Frobenius inner product Tr(rho_GHZ2 * sigmaGHZ2) = 4 * F_sq (should be 2, i.e. F_sq = 1/2!). -/
def trRhoGHZ2 : Int := idx8.foldl (fun acc i => acc + rhoGHZ2 i i) 0
def trSigmaGHZ2 : Int := idx8.foldl (fun acc i => acc + sigmaGHZ2 i i) 0
def trRhoSigmaGHZ4 : Int :=
  idx8.foldl (fun acc r => acc + idx8.foldl (fun acc2 c => acc2 + rhoGHZ2 r c * sigmaGHZ2 c r) 0) 0

end RecoverabilityGeometryV2


