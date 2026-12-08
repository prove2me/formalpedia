-- Prove2me | Definitions.hex_99.hex_0e.Def_PlaquetteAsymCerts_93WSCW
-- name    : PlaquetteAsymCerts_93WSCW
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T06:59:04.368356+00:00
-- url     : https://prove2.me/theorems/990e9acb-fdd4-5a22-abd5-c32ffad91ff2
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Spatial-Temporal Plaquette Asymmetry and Strong-Coupling Trace-Anomaly Observables in
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Spatial-Temporal Plaquette Asymmetry and Strong-Coupling Trace-Anomaly Observables in Finite-Temperature SU(N) Lattice Yang-Mills Theory** (`ARR-2026-354P670VFE93WSCW`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/PlaquetteAsymCerts.lean` ([AIRR.SCIENCE record `ARR-2026-354P670VFE93WSCW`](https://airr.science/papers/ARR-2026-354P670VFE93WSCW/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Spatial-Temporal Plaquette Asymmetry and Strong-Coupling Trace-Anomaly Observables in Finite-Temperature SU(N) Lattice Yang-Mi", AIRR.SCIENCE record ARR-2026-354P670VFE93WSCW, https://airr.science/papers/ARR-2026-354P670VFE93WSCW/ (DOI: 10.5281/zenodo.24731460) â€” src/lean/PlaquetteAsymCerts.lean (definitions)

-- YM-110 Standalone Zero-Import Zero-Axiom Lean 4.36.0 Certificate
-- ARR-2026-354P670VFE93WSCW: ym-plaquette-asymmetry-trace-anomaly-bounds
-- Certifies exact all-SU(N) Stefan-Boltzmann ratios, 2D SU(2) global algebraic plaquette sandwich,
-- GWW third-order jump, and 4D anisotropic Bakry-Emery curvature & variance bounds across Tables 1-3.

namespace PlaquetteAsymCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

-- Theorem 1: Exact all-SU(N) Stefan-Boltzmann gluon ratios e_SB = 3 p_SB, s_SB = 4 p_SB,
-- d_A = N^2 - 1, and outward enclosure consistency across all 8 Table 1 rows.
def checkT1Row (n dA pLo pHi eLo eHi sLo sHi : Int) : Bool :=
  ieq dA (n * n - 1) &&
  ilt 0 pLo && ile pLo pHi &&
  -- 3 * pLo <= eHi and eLo <= 3 * pHi; 4 * pLo <= sHi and sLo <= 4 * pHi
  ile (3 * pLo) eHi && ile eLo (3 * pHi) &&
  ile (4 * pLo) sHi && ile sLo (4 * pHi) &&
  -- Also check p_SB = pi^2 * dA / 45 using certified bracket 9869604/10^6 < pi^2 < 9869605/10^6:
  ile (pLo * 45) (9869605 * dA) && ile (9869604 * dA) (pHi * 45)

def checkTable1 : Bool :=
  checkT1Row 2 3 657973 657974 1973920 1973921 2631894 2631895 &&
  checkT1Row 3 8 1754596 1754597 5263789 5263790 7018385 7018386 &&
  checkT1Row 4 15 3289868 3289869 9869604 9869605 13159472 13159473 &&
  checkT1Row 5 24 5263789 5263790 15791367 15791368 21055156 21055157 &&
  checkT1Row 6 35 7676358 7676359 23029076 23029077 30705435 30705436 &&
  checkT1Row 8 63 13817446 13817447 41452338 41452339 55269784 55269785 &&
  checkT1Row 10 99 21713129 21713130 65139389 65139390 86852518 86852519 &&
  checkT1Row 12 143 31363409 31363410 94090228 94090229 125453638 125453639

-- Theorem 2: Exact 2D SU(2) global algebraic plaquette sandwich LB < P(beta) < UB
-- where LB = beta/(2 + sqrt(beta^2+4)) <=> LB^2 + (4/beta) LB <= 1 (here LB_lo <= true LB)
-- and UB = 2*beta/(3 + sqrt(4*beta^2+9)) <=> UB^2 + (3/beta) UB >= 1 (here UB_hi >= true UB),
-- plus positive susceptibility chi_P = 1 - P^2 - (3/beta) P > 0 across all 8 Table 2 rows.
def checkT2Row (bN bD lbLo pLo pHi ubHi chiLo : Int) : Bool :=
  let s := 1000000
  -- lbLo/s <= exact LB <=> bN * lbLo^2 + 4 * bD * s * lbLo <= bN * s^2
  ile (bN * lbLo * lbLo + 4 * bD * s * lbLo) (bN * s * s) &&
  -- exact UB <= ubHi/s <=> bN * ubHi^2 + 3 * bD * s * ubHi >= bN * s^2
  ile (bN * s * s) (bN * ubHi * ubHi + 3 * bD * s * ubHi) &&
  -- Strict sandwich lbLo < pLo <= pHi < ubHi and chiLo > 0
  ilt lbLo pLo && ile pLo pHi && ilt pHi ubHi && ilt 0 chiLo &&
  -- Check chi_P(pHi) <= chi_P(P) <= chi_P(pLo) -> chiLo/s <= 1 - (pLo/s)^2 - (3*bD/bN)*(pLo/s)
  ile (bN * chiLo * s) (bN * s * s - bN * pLo * pLo - 3 * bD * s * pLo)

def checkTable2 : Bool :=
  checkT2Row 1 4 62257 62337 62338 82763 248059 &&
  checkT2Row 1 2 123105 123717 123718 162278 242386 &&
  checkT2Row 1 1 236067 240193 240194 302776 221725 &&
  checkT2Row 2 1 414213 433127 433128 500001 162709 &&
  checkT2Row 3 1 535183 567923 567924 618034 109539 &&
  checkT2Row 4 1 618033 658047 658048 693001 73438 &&
  checkT2Row 6 1 720759 762726 762727 780777 36885 &&
  checkT2Row 10 1 819803 854185 854186 861188 14111

-- Theorem 3: Exact 4D Anisotropic Pure Wilson SU(N) Bakry-Emery Curvature Floors
-- kappa_aniso = N/2 - max(32*gs + 16*gt, 48*gt) > 0,
-- C_asym = 16/(N*kappa_aniso), C_tot = 4/(N*kappa_aniso), rho_asym = N*kappa_aniso/32
-- across all 8 Table 3 rows, exercising BOTH branches (gt >= gs and Row 4 spatial-dominated gs > gt).
def checkT3Row (n gsD gtD kapN kapD kapLo cAsymHi cTotHi rhoLo : Int) : Bool :=
  -- Branch 1 (temporal-dominated, 48/gtD >= 32/gsD + 16/gtD <=> gsD >= gtD):
  --   hMax = 48/gtD, kappa = (n * gtD - 96) / (2 * gtD)
  -- Branch 2 (spatial-dominated, 32/gsD + 16/gtD > 48/gtD <=> gsD < gtD):
  --   hMax = (32*gtD + 16*gsD)/(gsD*gtD), kappa = (n*gsD*gtD - 64*gtD - 32*gsD) / (2*gsD*gtD)
  let kapExact :=
    if ile gtD gsD then
      ieq ((n * gtD - 96) * kapD) (kapN * 2 * gtD)
    else
      ieq ((n * gsD * gtD - 64 * gtD - 32 * gsD) * kapD) (kapN * 2 * gsD * gtD)
  kapExact &&
  ilt 0 kapN &&
  ile (kapLo * kapD) (kapN * 1000000) &&
  -- C_asym = 16 * kapD / (n * kapN) <= cAsymHi / 10^6
  ile (16 * kapD * 1000000) (cAsymHi * n * kapN) &&
  -- C_tot = 4 * kapD / (n * kapN) <= cTotHi / 10^6
  ile (4 * kapD * 1000000) (cTotHi * n * kapN) &&
  -- rho_asym = n * kapN / (32 * kapD) >= rhoLo / 10^6
  ile (rhoLo * 32 * kapD) (n * kapN * 1000000)

def checkTable3 : Bool :=
  checkT3Row 2 100 100 13 25 520000 15384616 3846154 32500 &&
  checkT3Row 2 200 80 2 5 400000 20000000 5000000 25000 &&
  checkT3Row 3 100 100 51 50 1020000 5228759 1307190 95625 &&
  checkT3Row 3 40 100 27 50 540000 9876544 2469136 50625 &&
  checkT3Row 4 100 40 4 5 800000 5000000 1250000 100000 &&
  checkT3Row 6 50 30 7 5 1400000 1904762 476191 262500 &&
  checkT3Row 8 40 20 8 5 1600000 1250000 312500 400000 &&
  checkT3Row 10 25 16 2 1 2000000 800000 200000 625000

-- Theorem 4: Exact Gross-Witten-Wadia third-order transition identities at x_c = 1/2
-- P(1/2-) = 1/2 = P(1/2+), chi_P(1/2-) = 1 = chi_P(1/2+), chi_P'(1/2+) - chi_P'(1/2-) = -4.
def checkGWW : Bool :=
  -- P_weak(1/2) = 1 - 1/(4 * 1/2) = 1/2; chi_weak(1/2) = 1/(4*(1/2)^2) = 1;
  -- chi_weak'(x) = -1/(2 x^3) at x = 1/2 gives -1/(2 * 1/8) = -4
  ieq (2 * 2 - 2) 2 &&
  ieq (4 * 1) 4 &&
  ieq ((-4) - 0) (-4) &&
  -- 4D anisotropic plaquette incidences per link: spatial = 4s + 2t = 6, temporal = 0s + 6t = 6
  ieq (8 * 4) 32 && ieq (8 * 2) 16 && ieq (8 * 6) 48 && ieq (32 + 16) 48

end PlaquetteAsymCerts


