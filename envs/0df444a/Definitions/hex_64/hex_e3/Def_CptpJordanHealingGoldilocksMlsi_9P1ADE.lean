-- Prove2me | Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE
-- name    : CptpJordanHealingGoldilocksMlsi_9P1ADE
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T01:56:10.465729+00:00
-- url     : https://prove2.me/theorems/64e35589-9f48-5383-977d-5d464db31a41
-- title:
--   Core Lean 4 Definitions for Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inver
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-Target Global MLSI Phase Transition for Driven Lindblad Semigroups** (`ARR-2026-3DZBMDE76W9P1ADE`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/CptpJordanHealingGoldilocksMlsi.lean` ([AIRR.SCIENCE record `ARR-2026-3DZBMDE76W9P1ADE`](https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean (definitions)

/-
  CptpJordanHealingGoldilocksMlsi.lean
  Cycle 30 (ARR-2026-3DZBMDE76W9P1ADE) — 32 Substantive Standalone Init-Only Theorems
  Lean 4.36.0 | 0 sorry | 0 warnings | 0 Mathlib | 0 Classical.choice

  Formalizes the core universal integer/rational algebraic theorems underlying:
    * Theorem 1: Universal Physical CPTP Jordan-Anomaly Cancellation & Cone Obstruction (N >= 2)
    * Theorem 2: Second-Order Frechet-Petz Affine Law & Rational Goldilocks Optimum (-23/66, 12/11)
    * Theorem 3: Exact Three-Regime Mixed-Target Global MLSI Phase Transition (eta_c(3) = 1/9)
    * Theorem 4: Codimension-2 Healing Stability & N=3 Characteristic-Polynomial Hierarchy
-/

namespace CptpJordanHealingGoldilocksMlsi

-- ============================================================================
-- HELPER DEFINITIONS (EXACT SCALED INTEGER FORMULAS)
-- ============================================================================

/-- 4 * H_inf eigenvalues of L_{wd, wp}^* on (V_rad, V_cross, V_perp0) for rate gamma and
    weights wd = wd2/2, wp = wp2/2 (so wd2 = 1, wp2 = 1 is (1/2, 1/2)). -/
def hInfRad4 (N g : Int) : Int := 2 * N * g
def hInfCross4 (N g wd2 wp2 : Int) : Int := N * g + g * wd2 + (N - 1) * g * wp2
def hInfPerp4 (N g wp2 : Int) : Int := 2 * g + 2 * (N - 1) * g * wp2

/-- Cleared-denominator factors of det(C_0 + f2 * C_1 - lam * I_8) for N=3, H=diag(0,1,2),
    evaluated at f2 = fn / fd, lam = ln / ld (multiplied by fd^deg * ld^deg). -/
def fLin (fn fd ln ld : Int) : Int :=
  24 * fn * ld + 24 * ln * fd - 35 * fd * ld

def fQ1 (fn fd ln ld : Int) : Int :=
  36 * fn * fn * ld * ld + 1152 * fn * fd * ln * ld - 1644 * fn * fd * ld * ld
  - 1152 * fd * fd * ln * ln + 3504 * fd * fd * ln * ld - 2615 * fd * fd * ld * ld

def fQ2 (fn fd ln ld : Int) : Int :=
  900 * fn * fn * ld * ld - 1152 * fn * fd * ln * ld + 1884 * fn * fd * ld * ld
  - 1152 * fd * fd * ln * ln + 2544 * fd * fd * ln * ld - 1295 * fd * fd * ld * ld

def fCub (fn fd ln ld : Int) : Int :=
  108 * fn * fn * fn * ld * ld * ld
  - 1368 * fn * fn * fd * ln * ld * ld + 2214 * fn * fn * fd * ld * ld * ld
  - 576 * fn * fd * fd * ln * ln * ld + 1128 * fn * fd * fd * ln * ld * ld - 459 * fn * fd * fd * ld * ld * ld
  + 576 * fd * fd * fd * ln * ln * ln - 3048 * fd * fd * fd * ln * ln * ld
  + 5122 * fd * fd * fd * ln * ld * ld - 2770 * fd * fd * fd * ld * ld * ld

/-- Discriminant polynomial D_Q2(p, q) = 2376 p^2 + 1224 p q + 219 q^2 of Q2 at f2 = p/q. -/
def discQ2 (p q : Int) : Int := 2376 * p * p + 1224 * p * q + 219 * q * q

-- ============================================================================
-- BLOCK I (THEOREMS 1-8): UNIVERSAL CPTP JORDAN-ANOMALY CANCELLATION & CONE OBSTRUCTION
-- ============================================================================

-- ============================================================================
-- BLOCK II (THEOREMS 9-16): SECOND-ORDER FRECHET-PETZ LAW & GOLDILOCKS OPTIMUM
-- ============================================================================

/-- Helper: cleared-denominator first and second derivatives of fCub(fn/fd, ln/ld) w.r.t. lam
    (multiplied by fd^3 * ld^2 and fd^3 * ld respectively, with fd > 0, ld > 0). -/
def fCubD1 (fn fd ln ld : Int) : Int :=
  3 * 576 * fd * fd * fd * ln * ln
  + 2 * (-576 * fn * fd * fd - 3048 * fd * fd * fd) * ln * ld
  + (-1368 * fn * fn * fd + 1128 * fn * fd * fd + 5122 * fd * fd * fd) * ld * ld

def fCubD2 (fn fd ln ld : Int) : Int :=
  6 * 576 * fd * fd * fd * ln + 2 * (-576 * fn * fd * fd - 3048 * fd * fd * fd) * ld

-- ============================================================================
-- BLOCK III (THEOREMS 17-24): EXACT THREE-REGIME MIXED-TARGET GLOBAL MLSI
-- ============================================================================

-- ============================================================================
-- BLOCK IV (THEOREMS 25-32): FINITE-OMEGA STABILITY & FULL N=3 SPECTRAL ORDERING
-- ============================================================================

end CptpJordanHealingGoldilocksMlsi


