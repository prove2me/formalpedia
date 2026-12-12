-- Prove2me | Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
-- name    : NonTracialAsymmetricQuantumBsm_9DF9PZ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T08:13:46.3451+00:00
-- url     : https://prove2.me/theorems/c9f99e1f-88f6-5813-b834-f5c20997816d
-- title:
--   Core Lean 4 Definitions for The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Ther
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign Flip on Thermal Hypercubes, Chiral Cycle Flatness, and W(F_4) Thermal Symmetry Breaking** (`ARR-2026-6FWGPKZRVA9DF9PZ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/NonTracialAsymmetricQuantumBsm.lean` ([AIRR.SCIENCE record `ARR-2026-6FWGPKZRVA9DF9PZ`](https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean (definitions)

/-!
# Cycle 24 (`ARR-2026-6FWGPKZRVA9DF9PZ`): Non-Tracial Asymmetric Quantum BSM Curvature

Standalone zero-Mathlib (`Init`-only) Lean 4.36.0 formalization of all 29 core algebraic,
matrix-level (`Mat2`), spectral, and sign-dichotomy theorems for:
  1. Universal Asymmetric / Non-Tracial Quantum BSM Master Equation,
  2. Exact Complete Bakry-Emery Curvature, Global Tracial Optimality, and Universal -1/2
     Negative-Curvature Collapse of Dephasing-Free Complete Thermal Graphs L_{K_N(pi)},
  3. Secularization-Induced Sign Flip on Thermal Hypercubes L_{Q_n}(a, b)
     across all Hamming weights 0 <= k <= n, plus Universal Ising Q_2(beta) Criticality,
  4. Exact Chiral Curvature Collapse & Strict Monotonicity on C_3, C_4 and All-n Flatness (n>=5),
  5. Complete 14D W(B_3) Spectral Identities, Global 2D Positivity Equivalence, and Tricritical
     Thermal Symmetry-Breaking (Q_vec(L) vs Q_triv(S)) on the Self-Dual W(F_4) RG Bridge.

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`, `-DwarningAsError=true`.
-/

namespace NonTracialAsymmetricBsm

/-- Minimal exact 2x2 symmetric matrix storing `a11`, `a22`, and exact squared off-diagonal
    `a12sq = a12^2` (handling irrational square-root factors such as `sqrt(6)*1054` exactly). -/
structure Mat2 where
  a11 : Int
  a12sq : Int
  a22 : Int

def Mat2.tr (M : Mat2) : Int := M.a11 + M.a22
def Mat2.det (M : Mat2) : Int := M.a11 * M.a22 - M.a12sq

/-! ## Section 1: Generalized Depolarizing / Thermal Heat-Bath Semigroup L_sigma -/

/-- Theorem 7 (Exact 2-Level Gibbs Zero-Crossing Polynomial for All N >= 3 and N = 3, 4, 5 Brackets):
    The numerator P_HB(N, p) = -((2*N^3 - 6*N^2 + 6*N - 4)*p^2 - (N^3 - 3*N^2 + 5*N - 4)*p - (N - 2))
    (note: kappa_sym > 0 iff P_HB > 0) is strictly negative at p = 1 for ALL N >= 3:
    P_HB(N, 1) = -((N-1)^2 - 3) < 0, proving a zero-crossing p_c(N) in (1/2, 1) for every N >= 3!
    Plus exact rational brackets for N=3 (p_c in (868/1000, 8681/10000)), N=4 (6725/10000, 6726/10000),
    and N=5 (6029/10000, 603/1000). -/
def heatBathPoly (N pNum pDen : Int) : Int :=
  -((2 * N * N * N - 6 * N * N + 6 * N - 4) * pNum * pNum
    - (N * N * N - 3 * N * N + 5 * N - 4) * pNum * pDen
    - (N - 2) * pDen * pDen)

/-! ## Section 2: Sign-Flipping Non-Tensorization of n Independent Thermal Qubits L_{a,b}^{otimes n} -/

/-! ## Section 3: Non-Reversible Chiral Cycles C_n(p, 1-p) -/

/-! ## Section 4: Thermal Self-Dual W(F_4) RG Bridge G_RG(F_4; al, be) -/

/-- Exact cleared numerator wf4VecDetNum(al, be) = 4*(al*be + 1)*det(Q_vec(al, be)),
    so det(Q_vec) > 0 <=> wf4VecDetNum > 0. -/
def wf4VecDetNum (al be : Int) : Int :=
  -(36 * al ^ 3 * be ^ 2 + 48 * al ^ 3 * be
    - 52 * al ^ 2 * be ^ 3 - 108 * al ^ 2 * be ^ 2
    + 21 * al ^ 2 * be + 48 * al ^ 2
    - 121 * al * be ^ 2 - 163 * al * be - 27 * al - 63 * be - 35)

/-- Exact cleared numerator of tr(Q_vec(al, be)) = wf4VecTrNum / (4*(al*be + 1)). -/
def wf4VecTrNum (al be : Int) : Int :=
  12 * al ^ 2 * be ^ 2 + 4 * al ^ 2 * be + 28 * al * be ^ 2
    + 43 * al * be + 4 * al + 36 * be + 27

/-- Homogenized wf4VecDetNum(alN/D, beN/D) * D^5 for exact rational certification. -/
def wf4VecDetHom (alN beN D : Int) : Int :=
  -(36 * alN ^ 3 * beN ^ 2
    + 48 * alN ^ 3 * beN * D
    - 52 * alN ^ 2 * beN ^ 3
    - 108 * alN ^ 2 * beN ^ 2 * D
    + 21 * alN ^ 2 * beN * D ^ 2
    + 48 * alN ^ 2 * D ^ 3
    - 121 * alN * beN ^ 2 * D ^ 2
    - 163 * alN * beN * D ^ 3
    - 27 * alN * D ^ 4
    - 63 * beN * D ^ 4
    - 35 * D ^ 5)

/-! ## Section 5: Unconditional Global Positivity (Q_triv, Glauber 2D, SQRT Separator) & Chiral Monotonicity -/

/-- Exact cleared numerator of det(Q_triv(al, be)) = wf4TrivDetNum / (96*(al*be+1)*(3*al*be+1)). -/
def wf4TrivDetNum (al be : Int) : Int :=
  2592 * al ^ 4 * be ^ 3 + 2592 * al ^ 4 * be ^ 2
  - 2556 * al ^ 3 * be ^ 4 + 4356 * al ^ 3 * be ^ 3
  + 7560 * al ^ 3 * be ^ 2 + 3456 * al ^ 3 * be
  - 3387 * al ^ 2 * be ^ 3 + 8100 * al ^ 2 * be ^ 2
  + 3462 * al ^ 2 * be + 864 * al ^ 2
  + 683 * al * be ^ 2 + 2592 * al * be + 222 * al + 666 * be

/-- Homogenized wf4TrivDetNum(beN/D, alN/D) * D^7 for short-shell Q_triv(be, al) certification. -/
def wf4TrivDetHom (beN alN D : Int) : Int :=
  2592 * beN ^ 4 * alN ^ 3 + 2592 * beN ^ 4 * alN ^ 2 * D
  - 2556 * beN ^ 3 * alN ^ 4 + 4356 * beN ^ 3 * alN ^ 3 * D
  + 7560 * beN ^ 3 * alN ^ 2 * D ^ 2 + 3456 * beN ^ 3 * alN * D ^ 3
  - 3387 * beN ^ 2 * alN ^ 3 * D ^ 2 + 8100 * beN ^ 2 * alN ^ 2 * D ^ 3
  + 3462 * beN ^ 2 * alN * D ^ 4 + 864 * beN ^ 2 * D ^ 5
  + 683 * beN * alN ^ 2 * D ^ 4 + 2592 * beN * alN * D ^ 5
  + 222 * beN * D ^ 6 + 666 * alN * D ^ 6

end NonTracialAsymmetricBsm


