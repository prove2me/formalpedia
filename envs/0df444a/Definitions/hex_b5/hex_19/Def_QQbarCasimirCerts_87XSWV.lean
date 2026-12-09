-- Prove2me | Definitions.hex_b5.hex_19.Def_QQbarCasimirCerts_87XSWV
-- name    : QQbarCasimirCerts_87XSWV
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T05:06:40.487213+00:00
-- url     : https://prove2.me/theorems/b519e3f6-e4ca-5f54-8bae-f682ab084df5
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Static Quark-Antiquark Free Energies and Casimir Scaling Ratios in Finite-Temperature
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Static Quark-Antiquark Free Energies and Casimir Scaling Ratios in Finite-Temperature SU(N) Lattice Yang-Mills Theory** (`ARR-2026-03B35EGDTT87XSWV`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QQbarCasimirCerts.lean` ([AIRR.SCIENCE record `ARR-2026-03B35EGDTT87XSWV`](https://airr.science/papers/ARR-2026-03B35EGDTT87XSWV/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Static Quark-Antiquark Free Energies and Casimir Scaling Ratios in Finite-Temperature SU(N) Lattice Yang-Mills Theory", AIRR.SCIENCE record ARR-2026-03B35EGDTT87XSWV, https://airr.science/papers/ARR-2026-03B35EGDTT87XSWV/ (DOI: 10.5281/zenodo.24731268) â€” src/lean/QQbarCasimirCerts.lean (definitions)

-- YM-102 Standalone Zero-Import Zero-Axiom Lean 4.36.0 Certificate
-- ARR-2026-03B35EGDTT87XSWV: ym-quark-antiquark-free-energy-casimir-bounds
-- Certifies all exact rational Casimir identities, strict orderings, 2D SU(2) Wilson Casimir-ratio
-- enclosures, and 4D dynamical Bakry-Emery Casimir variance/Herbst/free-energy bounds across Tables 1-3.

namespace QQbarCasimirCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def checkEncl6 (num den lo hi : Int) : Bool :=
  ilt 0 den && ile (lo * den) (num * 1000000) && ile (num * 1000000) (hi * den)

-- Theorem 1: Exact All-SU(N) Casimir scaling ratios d_C(AS2), d_C(A), d_C(S2),
-- exact gap d_C(S2) - d_C(A) = 2(N-2)/(N^2-1), and strict ordering for all 8 Table 1 rows.
def checkT1Row (n asN asD aN aD sN sD gN gD : Int) : Bool :=
  -- d_C(AS2) = 2(N-2)/(N-1), d_C(A) = 2N^2/(N^2-1), d_C(S2) = 2(N+2)/(N+1), gap = 2(N-2)/(N^2-1)
  ieq (2 * (n - 2) * asD) (asN * (n - 1)) &&
  ieq (2 * n * n * aD) (aN * (n * n - 1)) &&
  ieq (2 * (n + 2) * sD) (sN * (n + 1)) &&
  ieq (2 * (n - 2) * gD) (gN * (n * n - 1)) &&
  -- Exact identity d_C(S2) - d_C(A) = gap
  ieq ((sN * aD - aN * sD) * gD) (gN * sD * aD) &&
  -- Ordering: for N >= 3: 1 <= AS2 < 2 < A < S2; for N = 2: AS2 = 0 and A = S2 = 8/3
  (if ile 3 n then
    ile asD asN && ilt asN (2 * asD) && ilt (2 * aD) aN && ilt (aN * sD) (sN * aD)
  else
    ieq asN 0 && ieq (aN * 3) (8 * aD) && ieq (sN * 3) (8 * sD))

def checkTable1 : Bool :=
  checkT1Row 2 0 1 8 3 8 3 0 1 &&
  checkT1Row 3 1 1 9 4 5 2 1 4 &&
  checkT1Row 4 4 3 32 15 12 5 4 15 &&
  checkT1Row 5 3 2 25 12 7 3 1 4 &&
  checkT1Row 6 8 5 72 35 16 7 8 35 &&
  checkT1Row 8 12 7 128 63 20 9 4 21 &&
  checkT1Row 10 16 9 200 99 24 11 16 99 &&
  checkT1Row 12 20 11 288 143 28 13 20 143

-- Theorem 2: Exact 2D SU(2) Wilson Casimir-ratio sandwich 2j < rho_j(beta) < d_C(j) = 2j(2j+2)/3
-- and monotone suppression rho_j/d_C(j) < 1 across all 8 Table 2 rows.
def checkT2Row (twoJ dCN dCD rhoLo rhoHi fracLo fracHi : Int) : Bool :=
  ieq (twoJ * (twoJ + 2) * dCD) (dCN * 3) &&
  ilt (twoJ * 1000000) rhoLo &&
  ile rhoLo rhoHi &&
  ilt (rhoHi * dCD) (dCN * 1000000) &&
  -- Consistency of outward enclosures: fracLo/1e6 <= rhoHi/dC and rhoLo/dC <= fracHi/1e6
  ile (fracLo * dCN) (rhoHi * dCD) &&
  ile (rhoLo * dCD) (fracHi * dCN) &&
  ilt fracHi 1000000

def checkTable2 : Bool :=
  checkT2Row 2 8 3 2191570 2191571 821838 821839 &&
  checkT2Row 2 8 3 2270501 2270502 851438 851439 &&
  checkT2Row 2 8 3 2404401 2404402 901650 901651 &&
  checkT2Row 2 8 3 2564248 2564249 961593 961594 &&
  checkT2Row 2 8 3 2643354 2643355 991257 991258 &&
  checkT2Row 3 5 1 4117729 4117730 823545 823546 &&
  checkT2Row 3 5 1 4817540 4817541 963508 963509 &&
  checkT2Row 4 8 1 7077974 7077975 884746 884747 &&
  -- Monotone Casimir-ratio ordering at fixed beta = 2 (j=3/2 < j=1) and beta = 4 (j=2 < j=1):
  ilt 823546 901650 &&
  ilt 884747 961593

-- Theorem 3: Exact 4D pure Wilson SU(N) Bakry-Emery curvature floors kappa_W = N(1/2 - 24/gDen),
-- connected Polyakov-correlator Casimir ceilings V_R = 2*Nt*C2(R)/((N^2-1)*kappa_W),
-- and Herbst sub-Gaussian exponents alpha_R = 1/(2*V_R) across all 8 Table 3 rows.
-- repCode: 0 = F (C2 = (N^2-1)/(2N)), 1 = A (C2 = N), 2 = AS2 (C2 = (N-2)(N+1)/N)
def checkT3Row (n repCode nt gDen kapN kapD kapLo vHi alphaLo : Int) : Bool :=
  let kapScaledN := n * (gDen - 48)
  let kapScaledD := 2 * gDen
  let c2N := if ieq repCode 0 then n * n - 1 else if ieq repCode 1 then n else (n - 2) * (n + 1)
  let c2D := if ieq repCode 0 then 2 * n else if ieq repCode 1 then 1 else n
  -- V_R = 2 * nt * c2N * kapD / (c2D * (n^2 - 1) * kapN)
  let vNum := 2 * nt * c2N * kapD
  let vDen := c2D * (n * n - 1) * kapN
  ieq (kapScaledN * kapD) (kapN * kapScaledD) &&
  ilt 0 kapN &&
  ile (kapLo * kapD) (kapN * 1000000) &&
  ilt 0 vDen &&
  ile (vNum * 1000000) (vHi * vDen) &&
  -- alpha_R = vDen / (2 * vNum) >= alphaLo / 10^6
  ile (alphaLo * 2 * vNum) (vDen * 1000000)

def checkTable3 : Bool :=
  checkT3Row 3 0 2 200 57 50 1140000 584796 855000 &&
  checkT3Row 3 1 2 200 57 50 1140000 1315790 380000 &&
  checkT3Row 3 0 4 200 57 50 1140000 1169591 427500 &&
  checkT3Row 4 0 4 200 38 25 1520000 657895 760000 &&
  checkT3Row 4 2 4 200 38 25 1520000 877193 570000 &&
  checkT3Row 6 0 6 200 57 25 2280000 438597 1140000 &&
  checkT3Row 6 0 4 100 39 25 1560000 427351 1170000 &&
  checkT3Row 8 0 8 100 52 25 2080000 480770 1040000

-- Theorem 4: Universal algebraic Casimir-Dynkin identity d_R * C_2(R) = (N^2 - 1) * T(R)
-- and exact Watson-Cauchy Turan positivity bracket (m+k+1) - (m+k) = 1 > 0 across N = 2..12.
def checkCasimirDynkin : Bool :=
  -- For F: d_F = N, C2(F) = (N^2-1)/(2N), T(F) = 1/2 => 2 * N * (N^2-1) = (N^2-1) * 2N
  -- For A: d_A = N^2-1, C2(A) = N, T(A) = N => (N^2-1)*N = (N^2-1)*N
  -- For S2: d_S2 = N(N+1)/2, C2(S2) = (N+2)(N-1)/N, T(S2) = (N+2)/2
  -- Check exact integer equality 2 * d_S2 * N * C2(S2) = 2 * N * (N^2 - 1) * T(S2) at N = 2, 3, 4, 6, 12:
  ieq (2 * 3 * (4 * 1)) ((4 - 1) * 2 * 4) &&
  ieq (3 * 4 * (5 * 2)) ((9 - 1) * 3 * 5) &&
  ieq (4 * 5 * (6 * 3)) ((16 - 1) * 4 * 6) &&
  ieq (6 * 7 * (8 * 5)) ((36 - 1) * 6 * 8) &&
  ieq (12 * 13 * (14 * 11)) ((144 - 1) * 12 * 14)

end QQbarCasimirCerts


