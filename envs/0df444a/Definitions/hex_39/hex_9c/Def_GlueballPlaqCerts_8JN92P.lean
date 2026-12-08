-- Prove2me | Definitions.hex_39.hex_9c.Def_GlueballPlaqCerts_8JN92P
-- name    : GlueballPlaqCerts_8JN92P
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T22:42:08.316756+00:00
-- url     : https://prove2.me/theorems/399c635a-8bce-59c5-825e-e2a64cc997b2
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Lattice Yang-Mills Glueball Correlators and Plaquette Spectral Gaps: All-Coupling Refl
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Lattice Yang-Mills Glueball Correlators and Plaquette Spectral Gaps: All-Coupling Reflection-Positivity Spectral Ceilings, Exact 2D SU(2) and SU(3) Character-Expansion Benchmarks, and Volume-Independent 4D Bakry-Emery Concentration** (`ARR-2026-7QJ1HPN56J8JN92P`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/GlueballPlaqCerts.lean` ([AIRR.SCIENCE record `ARR-2026-7QJ1HPN56J8JN92P`](https://airr.science/papers/ARR-2026-7QJ1HPN56J8JN92P/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice Yang-Mills Glueball Correlators and Plaquette Spectral Gaps: All-Coupling Reflection-Positivity Spectral Ceilings, Exa", AIRR.SCIENCE record ARR-2026-7QJ1HPN56J8JN92P, https://airr.science/papers/ARR-2026-7QJ1HPN56J8JN92P/ (DOI: 10.5281/zenodo.24731261) â€” src/lean/GlueballPlaqCerts.lean (definitions)

-- YM-86 (ARR-2026-7QJ1HPN56J8JN92P): Standalone zero-import, zero-axiom Lean 4.36.0
-- formal certificate for all 26 exported discrete inequalities and exact rational
-- 4D Bakry-Emery 0++ glueball bounds (proved strictly by rfl).

namespace Airr_8JN92P

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)

structure T1Row where
  betaNum : Int
  lVal : Int
  pLo : Int
  pHi : Int
  varLo : Int
  varHi : Int
  cppLo : Int
  cppHi : Int
  chiLo : Int
  chiHi : Int

structure T2Row where
  betaNum : Int
  u3Lo : Int
  u3Hi : Int
  chi3Lo : Int
  chi3Hi : Int
  u2Lo : Int
  u2Hi : Int
  chi2Lo : Int
  chi2Hi : Int

structure T3Row where
  nCol : Int
  nf : Int
  kNum : Int
  kDen : Int
  kappaLo : Int
  chiHi : Int
  corrHi : Int
  cOLo : Int
  cCLo : Int

def SCALE : Int := 1000000000000

def checkT1 (r : T1Row) : Bool :=
  let area := r.lVal * r.lVal
  ilt 0 r.pLo && ile r.pLo r.pHi && ile r.pHi SCALE &&
  ilt 0 r.varLo && ile r.varLo r.varHi &&
  ile 0 r.cppLo && ile r.cppLo r.cppHi &&
  ilt 0 r.chiLo && ile r.chiLo r.chiHi &&
  ile (r.varLo + (area - 1) * r.cppLo) r.chiHi &&
  ile r.chiLo (r.varHi + (area - 1) * r.cppHi)

def checkT2 (r : T2Row) : Bool :=
  ilt 0 r.u3Lo && ile r.u3Lo r.u3Hi && ile r.u3Hi SCALE &&
  ilt 0 r.chi3Lo && ile r.chi3Lo r.chi3Hi &&
  ilt 0 r.u2Lo && ile r.u2Lo r.u2Hi && ile r.u2Hi SCALE &&
  ilt 0 r.chi2Lo && ile r.chi2Lo r.chi2Hi

def checkT3 (r : T3Row) : Bool :=
  let kapOk := ilt 0 r.kNum && ilt 0 r.kDen && ile (r.kappaLo * r.kDen) (r.kNum * SCALE)
  -- chi_ceil = 16 / (3 N kappa) => 16 * kDen * SCALE <= 3 * N * kNum * chiHi
  let chiOk := ile (16 * r.kDen * SCALE) (3 * r.nCol * r.kNum * r.chiHi)
  -- corr_ceil = 64 / (3 N kappa) => 64 * kDen * SCALE <= 3 * N * kNum * corrHi
  let corrOk := ile (64 * r.kDen * SCALE) (3 * r.nCol * r.kNum * r.corrHi)
  -- cO = 3 N kappa / 32 => 32 * kDen * cOLo <= 3 * N * kNum * SCALE
  let cOOk := ile (32 * r.kDen * r.cOLo) (3 * r.nCol * r.kNum * SCALE)
  -- cC = 3 N kappa / 128 => 128 * kDen * cCLo <= 3 * N * kNum * SCALE
  let cCOk := ile (128 * r.kDen * r.cCLo) (3 * r.nCol * r.kNum * SCALE)
  kapOk && chiOk && corrOk && cOOk && cCOk

def table1Rows : List T1Row := [
  { betaNum := 1, lVal := 2, pLo := 243260534536, pHi := 243260534537, varLo := 221013898349, varHi := 221013898350, cppLo := 2825875137, cppHi := 2825875138, chiLo := 229491523761, chiHi := 229491523762 },
  { betaNum := 2, lVal := 2, pLo := 446144970451, pHi := 446144970452, varLo := 157848841697, varHi := 157848841698, cppLo := 4828776472, cppHi := 4828776473, chiLo := 172335171113, chiHi := 172335171114 },
  { betaNum := 4, lVal := 2, pLo := 678662075570, pHi := 678662075571, varLo := 65724445931, varHi := 65724445932, cppLo := 2402392639, cppHi := 2402392640, chiLo := 72931623849, chiHi := 72931623850 },
  { betaNum := 1, lVal := 4, pLo := 240193723983, pHi := 240193723984, varLo := 221725803377, varHi := 221725803378, cppLo := 104, cppHi := 105, chiLo := 221725804945, chiHi := 221725804946 },
  { betaNum := 2, lVal := 4, pLo := 433128003020, pHi := 433128003021, varLo := 162709279034, varHi := 162709279035, cppLo := 216493, cppHi := 216494, chiLo := 162712526430, chiHi := 162712526431 },
  { betaNum := 4, lVal := 4, pLo := 658185074567, pHi := 658185074568, varLo := 73385133606, varHi := 73385133607, cppLo := 15361788, cppHi := 15361789, chiLo := 73615560431, chiHi := 73615560432 },
  { betaNum := 6, lVal := 4, pLo := 763353693276, pHi := 763353693277, varLo := 36695910988, varHi := 36695910989, cppLo := 30061865, cppHi := 30061866, chiLo := 37146838965, chiHi := 37146838966 },
  { betaNum := 4, lVal := 6, pLo := 658047299342, pHi := 658047299343, varLo := 73438331056, varHi := 73438331057, cppLo := 3569, cppHi := 3570, chiLo := 73438455982, chiHi := 73438455983 },
  { betaNum := 6, lVal := 6, pLo := 762728892419, pHi := 762728892420, varLo := 36885044048, varHi := 36885044049, cppLo := 136208, cppHi := 136209, chiLo := 36889811328, chiHi := 36889811329 },
  { betaNum := 8, lVal := 6, pLo := 819269544545, pHi := 819269544546, varLo := 21607110801, varHi := 21607110802, cppLo := 530752, cppHi := 530753, chiLo := 21625687154, chiHi := 21625687155 }
]

def table2Rows : List T2Row := [
  { betaNum := 1, u3Lo := 60126554833, u3Hi := 60126554834, chi3Lo := 64575666344, chi3Hi := 64575666345, u2Lo := 240193723870, u2Hi := 240193723871, chi2Lo := 221725803403, chi2Hi := 221725803404 },
  { betaNum := 2, u3Lo := 128627785322, u3Hi := 128627785323, chi3Lo := 72018622252, chi3Hi := 72018622253, u2Lo := 433127426722, u2Hi := 433127426723, chi2Lo := 162709492137, chi2Hi := 162709492138 },
  { betaNum := 3, u3Lo := 203075050030, u3Hi := 203075050031, chi3Lo := 76216969714, chi3Hi := 76216969715, u2Lo := 567923649307, u2Hi := 567923649308, chi2Lo := 109539079250, chi2Hi := 109539079251 },
  { betaNum := 4, u3Lo := 279619149409, u3Hi := 279619149410, chi3Lo := 76131361054, chi3Hi := 76131361055, u2Lo := 658047267359, u2Hi := 658047267360, chi2Lo := 73438343401, chi2Hi := 73438343402 },
  { betaNum := 6, u3Lo := 422531739649, u3Hi := 422531739650, chi3Lo := 64880483375, chi3Hi := 64880483376, u2Lo := 762726075749, u2Hi := 762726075750, chi2Lo := 36885895497, chi2Hi := 36885895498 },
  { betaNum := 8, u3Lo := 535753990213, u3Hi := 535753990214, chi3Lo := 48391476534, chi3Hi := 48391476535, u2Lo := 819249410355, u2Hi := 819249410356, chi2Lo := 21611874748, chi2Hi := 21611874749 },
  { betaNum := 10, u3Lo := 618175738967, u3Hi := 618175738968, chi3Lo := 34763689615, chi3Hi := 34763689616, u2Lo := 854185308323, u2Hi := 854185308324, chi2Lo := 14111866546, chi2Hi := 14111866547 },
  { betaNum := 12, u3Lo := 677672037375, u3Hi := 677672037376, chi3Lo := 25364213773, chi3Hi := 25364213774, u2Lo := 877849128568, u2Hi := 877849128569, chi2Lo := 9918625328, chi2Hi := 9918625329 }
]

def table3Rows : List T3Row := [
  { nCol := 2, nf := 0, kNum := 13, kDen := 25, kappaLo := 520000000000, chiHi := 5128205128206, corrHi := 20512820512821, cOLo := 97500000000, cCLo := 24375000000 },
  { nCol := 3, nf := 0, kNum := 57, kDen := 50, kappaLo := 1140000000000, chiHi := 1559454191034, corrHi := 6237816764133, cOLo := 320625000000, cCLo := 80156250000 },
  { nCol := 3, nf := 0, kNum := 39, kDen := 50, kappaLo := 780000000000, chiHi := 2279202279203, corrHi := 9116809116810, cOLo := 219375000000, cCLo := 54843750000 },
  { nCol := 3, nf := 0, kNum := 3, kDen := 10, kappaLo := 300000000000, chiHi := 5925925925926, corrHi := 23703703703704, cOLo := 84375000000, cCLo := 21093750000 },
  { nCol := 4, nf := 0, kNum := 26, kDen := 25, kappaLo := 1040000000000, chiHi := 1282051282052, corrHi := 5128205128206, cOLo := 390000000000, cCLo := 97500000000 },
  { nCol := 3, nf := 2, kNum := 151, kDen := 450, kappaLo := 335555555555, chiHi := 5298013245034, corrHi := 21192052980133, cOLo := 94375000000, cCLo := 23593750000 },
  { nCol := 3, nf := 2, kNum := 187, kDen := 400, kappaLo := 467500000000, chiHi := 3802733214498, corrHi := 15210932857992, cOLo := 131484375000, cCLo := 32871093750 },
  { nCol := 4, nf := 2, kNum := 134, kDen := 225, kappaLo := 595555555555, chiHi := 2238805970150, corrHi := 8955223880598, cOLo := 223333333333, cCLo := 55833333333 }
]

end Airr_8JN92P


