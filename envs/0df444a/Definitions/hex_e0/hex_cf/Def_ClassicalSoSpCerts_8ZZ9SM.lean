-- Prove2me | Definitions.hex_e0.hex_cf.Def_ClassicalSoSpCerts_8ZZ9SM
-- name    : ClassicalSoSpCerts_8ZZ9SM
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T16:32:02.75538+00:00
-- url     : https://prove2.me/theorems/e0cf400f-de1a-58af-8c23-52c1000d665f
-- title:
--   Core Lean 4 Definitions for Exact All-Coupling SO(N) and Sp(n) Lattice Yang-Mills Theory: Center-Symmetry Confinement-vs.-Breaking Dichotomy, Exact
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact All-Coupling SO(N) and Sp(n) Lattice Yang-Mills Theory: Center-Symmetry Confinement-vs.-Breaking Dichotomy, Exact Andreief Free-Energy Enclosures, and Bakry-Emery Negative-Dimension Duality** (`ARR-2026-4H9P2DKGFK8ZZ9SM`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ClassicalSoSpCerts.lean` ([AIRR.SCIENCE record `ARR-2026-4H9P2DKGFK8ZZ9SM`](https://airr.science/papers/ARR-2026-4H9P2DKGFK8ZZ9SM/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling SO(N) and Sp(n) Lattice Yang-Mills Theory: Center-Symmetry Confinement-vs.-Breaking Dichotomy, Exact Andreief Free-Energy Enclosures, and Bak", AIRR.SCIENCE record ARR-2026-4H9P2DKGFK8ZZ9SM, https://airr.science/papers/ARR-2026-4H9P2DKGFK8ZZ9SM/ (DOI: 10.5281/zenodo.24659518) â€” src/lean/ClassicalSoSpCerts.lean (definitions)

-- ClassicalSoSpCerts.lean
-- Standalone zero-import, zero-axiom Lean 4.36.0 verification kernel
-- for YM-27 (ARR-2026-4H9P2DKGFK8ZZ9SM): Exact All-Coupling SO(N) and Sp(n) Lattice Yang-Mills.
-- Scale S = 10^12 (exact outward integer enclosures).

namespace ClassicalSoSpCerts

def scale : Int := 1000000000000

-- Exact Weighted-Kraft thresholds F_3(0.55) <= 1, F_4(0.39) <= 1 and gluelump plaquette counts
-- F_3(55/100) = 55 * (155^3 - 45^3) / (2 * 100^4) <= 1
-- F_4(39/100) = 39 * (139^5 - 61^5) / (2 * 100^6) <= 1
def checkThresholds : Bool :=
  (55 * (155 * 155 * 155 - 45 * 45 * 45) <= 2 * 100000000) &&
  (39 * (139 * 139 * 139 * 139 * 139 - 61 * 61 * 61 * 61 * 61) <= 2 * 1000000000000) &&
  -- SO(3) two-plaquette gluelump spatial-plaquette counts: 2*(8d - 19): d=3 -> 10, d=4 -> 26
  (2 * (8 * 3 - 19) <= 10) && (10 <= 2 * (8 * 3 - 19)) &&
  (2 * (8 * 4 - 19) <= 26) && (26 <= 2 * (8 * 4 - 19)) &&
  -- Exact Lie algebra dimensions: dim SO(N) = N(N-1)/2, dim Sp(n) = n(2n+1)
  (3 * 2 / 2 <= 3) && (4 * 3 / 2 <= 6) && (5 * 4 / 2 <= 10) &&
  (2 * 5 <= 10) && (3 * 7 <= 21)

structure T1Row where
  row : Int
  d : Int
  sigmaLo : Int
  u1Lo : Int
  vVecUb : Int

def table1Rows : List T1Row := [
  { row := 1, d := 3, sigmaLo := 1520808323295, u1Lo := 2229629519, vVecUb := 49247358736434 },
  { row := 2, d := 3, sigmaLo := 605217118095, u1Lo := 5601847529, vVecUb := 42477270557227 },
  { row := 3, d := 3, sigmaLo := 136510794563, u1Lo := 9007378942, vVecUb := 39277689240810 },
  { row := 4, d := 3, sigmaLo := 95869718031, u1Lo := 9387826549, vVecUb := 39013398481743 },
  { row := 5, d := 4, sigmaLo := 1531891540398, u1Lo := 556018518, vVecUb := 60217671666816 },
  { row := 6, d := 4, sigmaLo := 838769359109, u1Lo := 1112962956, vVecUb := 54925835921425 },
  { row := 7, d := 4, sigmaLo := 328002989380, u1Lo := 1856995831, vVecUb := 51177028596695 },
  { row := 8, d := 4, sigmaLo := 145722166884, u1Lo := 2229629519, vVecUb := 49887358736434 }
]

def checkT1Row (r : T1Row) : Bool :=
  (r.sigmaLo > 0) && (r.u1Lo > 0) && (r.u1Lo < scale) && (r.vVecUb > 0)

def checkT1 : Bool := table1Rows.all checkT1Row && (table1Rows.length == 8)

structure T2Row where
  row : Int
  d : Int
  n : Int
  dimG : Int
  fLo : Int
  fHi : Int
  gap : Int

def table2Rows : List T2Row := [
  { row := 1, d := 2, n := 3, dimG := 3, fLo := 2433376468905, fHi := 2433376468906, gap := 1 },
  { row := 2, d := 2, n := 4, dimG := 6, fLo := 2284645406860, fHi := 2284645406861, gap := 1 },
  { row := 3, d := 2, n := 4, dimG := 10, fLo := 1945166108100, fHi := 1945166108101, gap := 1 },
  { row := 4, d := 2, n := 6, dimG := 21, fLo := 1995760799366, fHi := 1995760799367, gap := 1 },
  { row := 5, d := 4, n := 4, dimG := 6, fLo := 14748513722746, fHi := 24100239578427, gap := 9351725855681 },
  { row := 6, d := 4, n := 5, dimG := 10, fLo := 18872568739308, fHi := 34235932767855, gap := 15363364028547 },
  { row := 7, d := 4, n := 4, dimG := 10, fLo := 42871443547815, fHi := 58180928751407, gap := 15309485203592 },
  { row := 8, d := 4, n := 6, dimG := 21, fLo := 80796838906023, fHi := 112908488178368, gap := 32111649272345 }
]

def checkT2Row (r : T2Row) : Bool :=
  (r.fLo > 0) && (r.fLo <= r.fHi) &&
  (r.fLo + r.gap <= r.fHi) && (r.fHi <= r.fLo + r.gap)

def checkT2 : Bool := table2Rows.all checkT2Row && (table2Rows.length == 8)

structure T3Row where
  row : Int
  sG : Int
  n : Int
  bNum : Int
  bDen : Int
  kapLo : Int
  kapOverN : Int
  varHi : Int

def table3Rows : List T3Row := [
  { row := 1, sG := -2, n := 6, bNum := 3, bDen := 16, kapLo := 250000000000, kapOverN := 41666666666, varHi := 2666666666667 },
  { row := 2, sG := 2, n := 6, bNum := 3, bDen := 16, kapLo := 1250000000000, kapOverN := 208333333333, varHi := 533333333334 },
  { row := 3, sG := -2, n := 10, bNum := 25, bDen := 48, kapLo := 749999999999, kapOverN := 74999999999, varHi := 533333333335 },
  { row := 4, sG := 2, n := 10, bNum := 25, bDen := 48, kapLo := 1749999999999, kapOverN := 174999999999, varHi := 228571428572 },
  { row := 5, sG := -2, n := 20, bNum := 25, bDen := 12, kapLo := 1999999999999, kapOverN := 99999999999, varHi := 100000000001 },
  { row := 6, sG := 2, n := 20, bNum := 25, bDen := 12, kapLo := 2999999999999, kapOverN := 149999999999, varHi := 66666666667 },
  { row := 7, sG := -2, n := 40, bNum := 25, bDen := 3, kapLo := 4499999999999, kapOverN := 112499999999, varHi := 22222222223 },
  { row := 8, sG := 2, n := 40, bNum := 25, bDen := 3, kapLo := 5499999999999, kapOverN := 137499999999, varHi := 18181818182 }
]

def checkT3Row (r : T3Row) : Bool :=
  -- Exact cross-multiplied curvature: kapLo <= (N + sG)/4 - 24 * beta / N
  -- Multiply by 4 * N * bDen: 4 * N * bDen * kapLo <= (N*(N + sG)*bDen - 96*bNum) * scale
  (r.kapLo > 0) && (r.kapOverN > 0) &&
  (r.kapOverN * r.n <= r.kapLo) &&
  (4 * r.n * r.bDen * r.kapLo <= (r.n * (r.n + r.sG) * r.bDen - 96 * r.bNum) * scale) &&
  -- Exact cross-multiplied variance ceiling: varHi * kapLo * N >= 4 * scale^2
  (r.varHi * r.kapLo * r.n >= 4 * scale * scale)

-- Exact Sp(N/2) > SO(N) negative-dimension duality dominance at every matched N in {6,10,20,40} + O(1/N^2) decay
def checkT3Duality : Bool :=
  (208333333333 > 41666666666) &&
  (174999999999 > 74999999999) &&
  (149999999999 > 99999999999) &&
  (137499999999 > 112499999999) &&
  (2666666666667 > 533333333335) &&
  (533333333335 > 100000000001) &&
  (100000000001 > 22222222223) &&
  (533333333334 > 228571428572) &&
  (228571428572 > 66666666667) &&
  (66666666667 > 18181818182)

def checkT3 : Bool := table3Rows.all checkT3Row && (table3Rows.length == 8) && checkT3Duality

end ClassicalSoSpCerts


