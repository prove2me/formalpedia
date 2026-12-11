-- Prove2me | Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C
-- name    : NonAbelianADERicciChasms_9H3T5C
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T00:43:26.118878+00:00
-- url     : https://prove2.me/theorems/f90ddd9a-57a0-50b7-bd30-6e076b11537e
-- title:
--   Core Lean 4 Definitions for Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Cha
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}, and Minimal Regular K_3/Qutrit Separation** (`ARR-2026-4VYMTGKXKQ9H3T5C`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/NonAbelianADERicciChasms.lean` ([AIRR.SCIENCE record `ARR-2026-4VYMTGKXKQ9H3T5C`](https://airr.science/papers/ARR-2026-4VYMTGKXKQ9H3T5C/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}", AIRR.SCIENCE record ARR-2026-4VYMTGKXKQ9H3T5C, https://airr.science/papers/ARR-2026-4VYMTGKXKQ9H3T5C/ — lean/NonAbelianADERicciChasms.lean (definitions)

/-
  NonAbelianADERicciChasms.lean — Layer 1 Standalone Lean 4.36.0 Formalization
  Node 5, The Eriksson Programme / AIRR.SCIENCE

  Zero Mathlib, zero sorry, zero warnings (-DwarningAsError=true),
  standard core axioms [propext, Classical.choice, Quot.sound] only.

  Formalizes the core exact algebraic, spectral, positivity, and sign-flip certificates for:
    1. Universal SU(2) Coplanar-Axis Dichotomy (Theorem 3.1):
       - Exact Pauli weight identity w_3 = mu_3 / 2 from eigenvalues (mu2+mu3, mu1+mu3, mu1+mu2).
       - Exact SU(2) determinant-zero rank-<=2 coplanarity criterion for any 2-axis moment matrix.
    2. Complete ADE / Kleinian Finite SU(2) Gauge Subgroup Representation Chasms (Theorem 4.1):
       - D_{n+2} (2D_n / D_n): unbounded n/2 chasm (n > 2 for n >= 3) and 2-reflection w_3 = 0 + S_3 min.
       - E_6 (2T / A_4): Pauli eigenvalues (1, 4, 5) => w_3 = 0, kappa_CM^cb = +1 > 0,
         Cay(A_4, S) BE eigenvalue (3 - sqrt(41))/4 < -4/5 < 0 (31^2 < 25*41).
       - E_7 (2O / S_4): Pauli eigenvalues (2-sqrt(2), 2+sqrt(2), 4) => w_3 = 0,
         kappa_CM^cb = 2 - sqrt(2) > 1/2 > 0 (9 > 8), Cay(S_4, S) BE eigenvalue = -1 < 0.
       - E_8 (2I / A_5): Pauli eigenvalues (3-sqrt(5), (3+sqrt(5))/2, (9-sqrt(5))/2) => w_3 = 0,
         denesting (sqrt(5) - 1)^2 = 6 - 2*sqrt(5), kappa_CM^cb = 3 - sqrt(5) > 3/4 > 0 (81 > 80),
         Cay(A_5, S) BE eigenvalue = -1 < 0.
    3. Self-Contained Complete Bipartite K_{n,n} Cyclic Shift Identity (Theorem 5.1).
    4. Minimal Unweighted Simple-Graph Strict Separation on K_3 (Theorem 5.2):
       5/2 = kappa_CM^cb(K_3) < 27/10 <= kappa_EM(K_3) < 3 (4-square SOS, 15-term positive
       ordered-orthant quartic determinant, Schur complement, and rational ln(2) > 9/13 witness).
-/

namespace NonAbelianADERicciChasms

-- ============================================================================
-- Section 1: Universal SU(2) Coplanar-Axis Dichotomy (Theorem 3.1)
-- ============================================================================

-- ============================================================================
-- Section 2: Complete ADE / Kleinian SU(2) Gauge Subgroup Chasms (Theorem 4.1)
-- ============================================================================

-- ============================================================================
-- Section 3: Exact K_{n,n} Cyclic Shift Identity (Theorem 5.1)
-- ============================================================================

-- ============================================================================
-- Section 4: Minimal Unweighted Separation on K_3 (Theorem 5.2)
-- ============================================================================

def k3_qa2 (x1 x2 x3 : Int) : Int :=
  20 * (x1 * x1) - 8 * (x1 * x2) - 32 * (x1 * x3) + 26 * (x2 * x2) - 8 * (x2 * x3) + 20 * (x3 * x3)

def k3_qb2 (x1 x2 x3 : Int) : Int :=
  13 * (x1 * x1) + 8 * (x1 * x2) - 16 * (x1 * x3) + 13 * (x2 * x2) - 16 * (x2 * x3) + 7 * (x3 * x3)

def k3_qc2 (x1 x2 x3 : Int) : Int :=
  26 * (x1 * x1) - 8 * (x1 * x2) - 8 * (x1 * x3) + 20 * (x2 * x2) - 32 * (x2 * x3) + 20 * (x3 * x3)

def k3_det4_ordered (a b c : Int) : Int :=
  351 * (a * a * a * a)
  + 828 * (a * a * a * b)
  + 252 * (a * a * a * c)
  + 1116 * (a * a * b * b)
  + 648 * (a * a * b * c)
  + 270 * (a * a * c * c)
  + 576 * (a * b * b * b)
  + 432 * (a * b * b * c)
  + 756 * (a * b * c * c)
  + 324 * (a * c * c * c)
  + 288 * (b * b * b * b)
  + 288 * (b * b * b * c)
  + 756 * (b * b * c * c)
  + 648 * (b * c * c * c)
  + 243 * (c * c * c * c)

end NonAbelianADERicciChasms


