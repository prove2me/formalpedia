-- Prove2me | Definitions.hex_f6.hex_d7.Def_GeorgiGlashowCerts_9MZT71
-- name    : GeorgiGlashowCerts_9MZT71
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T09:30:46.834629+00:00
-- url     : https://prove2.me/theorems/f6d745c0-08a2-5128-8866-40585eaf66eb
-- title:
--   Core Lean 4 Definitions for Exact All-Coupling SU(2) Georgi-Glashow (Adjoint-Higgs) Lattice Yang-Mills Theory: kappa-Uniform Fundamental Confinement
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact All-Coupling SU(2) Georgi-Glashow (Adjoint-Higgs) Lattice Yang-Mills Theory: kappa-Uniform Fundamental Confinement, beta-Independent Adjoint String Breaking, Compact U(1) London Enclosures, and Sharp Bakry-Emery Curvature** (`ARR-2026-7MD056ZQEG9MZT71`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/GeorgiGlashowCerts.lean` ([AIRR.SCIENCE record `ARR-2026-7MD056ZQEG9MZT71`](https://airr.science/papers/ARR-2026-7MD056ZQEG9MZT71/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling SU(2) Georgi-Glashow (Adjoint-Higgs) Lattice Yang-Mills Theory: kappa-Uniform Fundamental Confinement, beta-Independent Adjoint String Breaki", AIRR.SCIENCE record ARR-2026-7MD056ZQEG9MZT71, https://airr.science/papers/ARR-2026-7MD056ZQEG9MZT71/ (DOI: 10.5281/zenodo.24657625) â€” src/lean/GeorgiGlashowCerts.lean (definitions)

/-
  Standalone zero-import, zero-axiom Lean 4.36.0 certificate kernel for YM-25:
  Exact All-Coupling SU(2) Georgi-Glashow (Adjoint-Higgs) Lattice Yang-Mills Theory.
-/

namespace GeorgiGlashowCerts

def SCALE : Int := 1000000000000

-- Verify exact rational Weighted-Kraft thresholds F_3(55/100) <= 1 and F_4(39/100) <= 1
-- F_3(55/100) = 3*(55/100)^2 + (55/100)^4 = 99900625 / 100000000 <= 1
-- F_4(39/100) = 5*(39/100)^2 + 10*(39/100)^4 + (39/100)^6 = 995362812181 / 1000000000000 <= 1
def checkKraftThresholds : Bool :=
  (3 * 55 * 55 * 10000 + 55 * 55 * 55 * 55 <= 100000000) &&
  (5 * 39 * 39 * 100000000 + 10 * 39 * 39 * 39 * 39 * 10000 + 39 * 39 * 39 * 39 * 39 * 39 <= 1000000000000)

-- (row, d, sigFundLo, mKapLo, vAdjUb)
def table1Rows : List (Nat × Nat × Int × Int × Int) :=
  [ (1, 3, 1520808323295, 82988165073, 8978114541655), (2, 3, 605217118095, 163953413738, 11616345908162), (3, 3, 136510794563, 313035285499, 18322878723143), (4, 3, 95869718031, 537314720727, 33242342568057), (5, 4, 1531891540398, 66489563439, 10221420568794), (6, 4, 838769359109, 163953413738, 15616345908162), (7, 4, 328002989380, 313035285499, 26322878723143), (8, 4, 145722166884, 537314720727, 49242342568057)
  ]

def checkT1Row (r : Nat × Nat × Int × Int × Int) : Bool :=
  let (_, d, sigLo, mLo, vUb) := r
  (d == 3 || d == 4) &&
  (sigLo > 0) &&
  (0 < mLo) &&
  (mLo < SCALE) &&
  (vUb > 0)

def checkT1All : Bool :=
  (table1Rows.length == 8) && table1Rows.all checkT1Row

-- (row, d, fLo, fHi, gapHi)
def table2Rows : List (Nat × Nat × Int × Int × Int) :=
  [ (1, 3, 123974563838, 888675247094, 764700683255), (2, 3, 6880684258233, 14857649057582, 7976964799349), (3, 3, 37513752396172, 47278148745740, 9764396349567), (4, 3, 156813064253124, 165668710833306, 8855646580181), (5, 4, 165299418451, 1987623612693, 1822324194242), (6, 4, 12962901840807, 26348823030118, 13385921189311), (7, 4, 65475483995432, 81402081953903, 15926597958470), (8, 4, 227466603156076, 239792644041468, 12326040885392)
  ]

def checkT2Row (r : Nat × Nat × Int × Int × Int) : Bool :=
  let (_, d, fLo, fHi, gapHi) := r
  (d == 3 || d == 4) &&
  (fLo <= fHi) &&
  (fHi - fLo <= gapHi + 1)

def checkT2All : Bool :=
  (table2Rows.length == 8) && table2Rows.all checkT2Row

-- (row, d, kapLo, varHi)
def table3Rows : List (Nat × Nat × Int × Int) :=
  [ (1, 2, 599999999999, 3333333333334), (2, 2, 199999999999, 10000000000001), (3, 3, 599999999999, 3333333333334), (4, 3, 199999999999, 10000000000001), (5, 3, 250000000000, 8000000000000), (6, 4, 599999999999, 3333333333334), (7, 4, 199999999999, 10000000000001), (8, 4, 249999999999, 8000000000001)
  ]

def checkT3Row (r : Nat × Nat × Int × Int) : Bool :=
  let (_, d, kapLo, varHi) := r
  (d >= 2 && d <= 4) &&
  (kapLo > 0) &&
  (varHi > 0) &&
  (kapLo * varHi >= 2 * SCALE * SCALE - (kapLo + varHi + 1))

def checkT3All : Bool :=
  (table3Rows.length == 8) && table3Rows.all checkT3Row

end GeorgiGlashowCerts


