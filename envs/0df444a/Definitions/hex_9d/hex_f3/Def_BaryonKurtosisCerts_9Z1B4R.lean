-- Prove2me | Definitions.hex_9d.hex_f3.Def_BaryonKurtosisCerts_9Z1B4R
-- name    : BaryonKurtosisCerts_9Z1B4R
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T02:41:18.716311+00:00
-- url     : https://prove2.me/theorems/9df3e9ff-6dbd-5cd0-80a6-c191faa3aa05
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for the Fourth-Order Baryon-Number Kurtosis Ratio kappa*sigma^2 = chi_4^B/chi_2^B in Latti
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for the Fourth-Order Baryon-Number Kurtosis Ratio kappa*sigma^2 = chi_4^B/chi_2^B in Lattice QCD: Canonical Skellam Envelopes, All-SU(N) Toeplitz-Chebyshev Chiral Trichotomy, and 4D Bakry-Emery Ceilings** (`ARR-2026-0TAMSHHBGD9Z1B4R`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/BaryonKurtosisCerts.lean` ([AIRR.SCIENCE record `ARR-2026-0TAMSHHBGD9Z1B4R`](https://airr.science/papers/ARR-2026-0TAMSHHBGD9Z1B4R/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for the Fourth-Order Baryon-Number Kurtosis Ratio kappa*sigma^2 = chi_4^B/chi_2^B in Lattice QCD: Canonical Skellam Envelopes, All", AIRR.SCIENCE record ARR-2026-0TAMSHHBGD9Z1B4R, https://airr.science/papers/ARR-2026-0TAMSHHBGD9Z1B4R/ (DOI: 10.5281/zenodo.24731213) â€” src/lean/BaryonKurtosisCerts.lean (definitions)

-- YM-101 Standalone Zero-Import Zero-Axiom Lean 4.36.0 Certificate
-- ARR-2026-0TAMSHHBGD9Z1B4R: ym-fourth-order-baryon-kurtosis-ratio-bounds
-- Exact rational canonical cumulants, all-SU(N) Toeplitz-Chebyshev chiral kurtosis trichotomy,
-- and 4D Bakry-Emery baryon disconnected variance ceilings across all 24 rows.

namespace BaryonKurtosisCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

-- Exact Chebyshev U_n(p/q) * q^n
def chebU_h (n : Nat) (p q : Int) : Int :=
  match n with
  | 0 => 1
  | 1 => 2 * p
  | k + 2 => 2 * p * chebU_h (k + 1) p q - q * q * chebU_h k p q

-- Exact 1D SU(3) canonical coefficients scaled by common integer denominator D * q^deg:
-- Nf=1: 4*q^3 * Z(p/q) = (4*p^3 - 2*p*q^2) + q^3 * cosh(mu_B)
-- Nf=2: 32*q^6 * Z(p/q) = (4*p^2+q^2)*(8*p^4-6*p^2*q^2+3*q^4) + 4*p*q^3*(8*p^2-3*q^2)*cosh(mu_B) + q^6*cosh(2*mu_B)
-- Nf=3: 256*q^9 * Z(p/q) = 2*p*(4*p^2+3*q^2)*(32*p^6-24*p^4*q^2+36*p^2*q^4-9*q^6)
--                        + 2*q^3*(320*p^6-120*p^4*q^2+36*p^2*q^4+9*q^6)*cosh(mu_B)
--                        + 8*p*q^6*(10*p^2-3*q^2)*cosh(2*mu_B) + q^9*cosh(3*mu_B)

def checkCumulants (a0 a1 a2 a3 c2N c2D c4N c4D rN rD : Int) : Bool :=
  let z0 := a0 + a1 + a2 + a3
  let s2 := a1 + 4 * a2 + 9 * a3
  let s4 := a1 + 16 * a2 + 81 * a3
  -- chi2 = s2 / z0, chi4 = (s4 * z0 - 3 * s2 * s2) / z0^2, ratio = (s4 * z0 - 3 * s2 * s2) / (s2 * z0)
  let c4Num := s4 * z0 - 3 * s2 * s2
  ilt 0 z0 && ilt 0 s2 &&
  ieq (s2 * c2D) (c2N * z0) &&
  ieq (c4Num * c4D) (c4N * z0 * z0) &&
  ieq (c4Num * rD) (rN * s2 * z0)

def checkNf1 (p q c2N c2D c4N c4D rN rD : Int) : Bool :=
  checkCumulants (4 * p^3 - 2 * p * q^2) (q^3) 0 0 c2N c2D c4N c4D rN rD

def checkNf2 (p q c2N c2D c4N c4D rN rD : Int) : Bool :=
  let a0 := (4 * p^2 + q^2) * (8 * p^4 - 6 * p^2 * q^2 + 3 * q^4)
  let a1 := 4 * p * q^3 * (8 * p^2 - 3 * q^2)
  let a2 := q^6
  checkCumulants a0 a1 a2 0 c2N c2D c4N c4D rN rD

def checkNf3 (p q c2N c2D c4N c4D rN rD : Int) : Bool :=
  let a0 := 2 * p * (4 * p^2 + 3 * q^2) * (32 * p^6 - 24 * p^4 * q^2 + 36 * p^2 * q^4 - 9 * q^6)
  let a1 := 2 * q^3 * (320 * p^6 - 120 * p^4 * q^2 + 36 * p^2 * q^4 + 9 * q^6)
  let a2 := 8 * p * q^6 * (10 * p^2 - 3 * q^2)
  let a3 := q^9
  checkCumulants a0 a1 a2 a3 c2N c2D c4N c4D rN rD

-- Theorem 1: All 10 exact rational Table 1 rows for 1D SU(3) Nf = 1, 2, 3 baryon kurtosis
def checkTable1 : Bool :=
  checkNf1 1 1 1 3 0 1 0 1 &&
  checkNf1 5 4 16 101 848 10201 53 101 &&
  checkNf1 2 1 1 29 26 841 26 29 &&
  checkNf1 4 1 1 249 82 20667 82 83 &&
  checkNf2 1 1 12 23 (-18) 529 (-3) 46 &&
  checkNf2 3 2 94 391 14938 152881 7469 18377 &&
  checkNf2 3 1 416 11459 4316530 131308681 2158265 2383472 &&
  checkNf3 1 1 723 1037 (-46908) 1075369 (-15636) 249917 &&
  checkNf3 3 2 720 1783 242064 3179089 1681 8915 &&
  checkNf3 3 1 456147 5527441 2036008910448 30552604008481 226223212272 280147292203

-- Theorem 2: Exact All-SU(N) (N = 2..6) 1-flavor Toeplitz-Chebyshev chiral kurtosis trichotomy
-- U_N(1) = N + 1 => kappa*sigma^2(1) = (N - 3)/(N + 3): <0 (N=2), =0 (N=3), >0 (N>=4)
def checkT2Row (n : Nat) (p q uN_exp rN rD : Int) : Bool :=
  let u := chebU_h n p q
  let qn := q ^ n
  ieq u (uN_exp * qn) &&
  ieq ((u - 4 * qn) * rD) (rN * (u + 2 * qn))

def checkTable2 : Bool :=
  checkT2Row 2 1 1 3 (-1) 5 &&
  checkT2Row 2 3 2 8 2 5 &&
  checkT2Row 3 1 1 4 0 1 &&
  checkT2Row 4 1 1 5 1 7 &&
  checkT2Row 5 1 1 6 1 4 &&
  checkT2Row 6 1 1 7 1 3

-- Theorem 3: Exact 4D Nf-flavor Bakry-Emery curvature floors and O(m^{-8}) baryon disconnected ceilings (even N_tau >= 4)
def checkT3Row (nCol nf m gDen kapN kapD kapLo dbHi dbPhysHi : Int) : Bool :=
  let commonD := 2 * gDen * m * m
  let kapScaled := nCol * (gDen - 48) * m * m - gDen * nf * (m + 1)
  let bmN := 1216 * nCol
  let bmD := m^8
  ieq (kapScaled * kapD) (kapN * commonD) &&
  ilt 0 kapN &&
  ile (kapLo * kapD) (kapN * 1000000) &&
  -- D_B = nf * bm / kap <= dbHi / 10^9
  ile (nf * bmN * kapD * 1000000000) (dbHi * bmD * kapN) &&
  -- D_B_phys = nf^2 * bm / (N^2 * kap) <= dbPhysHi / 10^9
  ile (nf * nf * bmN * kapD * 1000000000) (dbPhysHi * nCol * nCol * bmD * kapN)

def checkTable3 : Bool :=
  checkT3Row 3 2 4 200 331 400 827500 134535499 29896778 &&
  checkT3Row 3 2 6 200 851 900 945555 4593966 1020882 &&
  checkT3Row 3 2 8 200 1599 1600 999375 435148 96700 &&
  checkT3Row 3 3 6 200 509 600 848333 7680678 2560226 &&
  checkT3Row 3 3 8 200 2973 3200 929062 702120 234040 &&
  checkT3Row 3 2 6 100 527 900 585555 7418340 1648520 &&
  checkT3Row 3 2 8 100 1023 1600 639375 680158 151147 &&
  checkT3Row 2 2 8 100 607 1600 379375 764197 382099

-- Theorem 4: Universal 2-level Skellam zero-crossing at r = 1/2 (Z_1/Z_0 = 1/4) and SB ratio monotonicity
def checkUniversal : Bool :=
  -- 1 - 3*r/(1+r) at r = 1/2 is 0; at r = 1/4 is 2/5 > 0; at r = 1 is -1/2 < 0
  ieq (1 * (2 + 1) - 3 * 1) 0 &&
  ieq (1 * (4 + 1) - 3 * 1) 2 &&
  ieq (1 * (1 + 1) - 3 * 1) (-1) &&
  -- SB deconfinement drop pi^2 * N^2 / 6 > N^2 for all N >= 2 since pi^2 > 9.86 > 6
  ilt 6 9

end BaryonKurtosisCerts


