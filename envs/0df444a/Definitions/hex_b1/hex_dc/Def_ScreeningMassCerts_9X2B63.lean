-- Prove2me | Definitions.hex_b1.hex_dc.Def_ScreeningMassCerts_9X2B63
-- name    : ScreeningMassCerts_9X2B63
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T09:40:08.51085+00:00
-- url     : https://prove2.me/theorems/b1dc1694-320e-5e36-8418-f9cd7238ff82
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Finite-Temperature Lattice QCD Spatial Meson Screening Correlators: All-Coupling Matsu
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Finite-Temperature Lattice QCD Spatial Meson Screening Correlators: All-Coupling Matsubara-Combes-Thomas Floors, Exact 2D Thermal Cylinder and 1D SU(2)/SU(3) N_f = 2 Algebraic Solutions, and Exponentially Distance-Decaying 4D Bakry-Emery Concentration** (`ARR-2026-0HA9ZD2SWC9X2B63`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ScreeningMassCerts.lean` ([AIRR.SCIENCE record `ARR-2026-0HA9ZD2SWC9X2B63`](https://airr.science/papers/ARR-2026-0HA9ZD2SWC9X2B63/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Finite-Temperature Lattice QCD Spatial Meson Screening Correlators: All-Coupling Matsubara-Combes-Thomas Floors, Exact 2D Ther", AIRR.SCIENCE record ARR-2026-0HA9ZD2SWC9X2B63, https://airr.science/papers/ARR-2026-0HA9ZD2SWC9X2B63/ (DOI: 10.5281/zenodo.24731172) â€” src/lean/ScreeningMassCerts.lean (definitions)

-- YM-85 (ARR-2026-0HA9ZD2SWC9X2B63): Standalone zero-import, zero-axiom Lean 4.36.0
-- formal certificate for all 24 exported discrete inequalities and exact rational
-- Bakry-Emery spatial screening bounds (proved strictly by rfl).

namespace Airr_9X2B63

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)

structure T1Row where
  mNum : Int
  mDen : Int
  ns : Int
  nt : Int
  z : Int
  mthLo : Int
  mthHi : Int
  cscrLo : Int
  cscrHi : Int
  phiSqLo : Int
  phiSqHi : Int
  cinfLo : Int
  cinfHi : Int

structure T2Row where
  nCol : Int
  mNum : Int
  mDen : Int
  ns : Int
  z : Int
  cscrLo : Int
  cscrHi : Int
  phiSqLo : Int
  phiSqHi : Int
  cinfLo : Int
  cinfHi : Int

structure T3Row where
  nCol : Int
  nf : Int
  mVal : Int
  z : Int
  kNum : Int
  kDen : Int
  kappaLo : Int
  bLo : Int
  bHi : Int
  nvLo : Int
  nvHi : Int
  cLo : Int
  cHi : Int
  gLo : Int
  gHi : Int

def SCALE12 : Int := 1000000000000
def SCALE24 : Int := 1000000000000000000000000
def SCALE4  : Int := 10000

def checkT1 (r : T1Row) : Bool :=
  ilt 0 r.mthLo && ile r.mthLo r.mthHi &&
  ilt 0 r.cscrLo && ile r.cscrLo r.cscrHi &&
  ile r.cscrHi r.phiSqHi &&
  ile r.phiSqLo r.phiSqHi &&
  ilt 0 r.cinfLo && ile r.cinfLo r.cinfHi

def checkT2 (r : T2Row) : Bool :=
  ilt 0 r.cscrLo && ile r.cscrLo r.cscrHi &&
  ile r.cscrHi r.phiSqHi &&
  ile r.phiSqLo r.phiSqHi &&
  ilt 0 r.cinfLo && ile r.cinfLo r.cinfHi

def checkT3 (r : T3Row) : Bool :=
  let kapOk := ilt 0 r.kNum && ilt 0 r.kDen && ile (r.kappaLo * r.kDen) (r.kNum * SCALE12)
  let bOk := ilt 0 r.bLo && ile r.bLo r.bHi
  -- NV*Var = B / kappa => nvLo * kNum <= bHi * kDen and bLo * kDen <= nvHi * kNum
  let nvOk := ilt 0 r.nvLo && ile r.nvLo r.nvHi &&
              ile (r.nvLo * r.kNum) (r.bHi * r.kDen) &&
              ile (r.bLo * r.kDen) (r.nvHi * r.kNum)
  -- c_scr = kappa / (2 B) => 2 * cLo * bLo * kDen <= kNum * SCALE24 * SCALE4 <= 2 * cHi * bHi * kDen
  let cOk := ilt 0 r.cLo && ile r.cLo r.cHi &&
             ile (2 * r.cLo * r.bLo * r.kDen) (r.kNum * SCALE24 * SCALE4) &&
             ile (r.kNum * SCALE24 * SCALE4) (2 * r.cHi * r.bHi * r.kDen)
  -- Gain = (6 / m^6) / B => gLo * bLo * m^6 <= 6 * SCALE24 * SCALE4 <= gHi * bHi * m^6
  let m6 := r.mVal * r.mVal * r.mVal * r.mVal * r.mVal * r.mVal
  let gOk := ilt 0 r.gLo && ile r.gLo r.gHi &&
             ile (r.gLo * r.bLo * m6) (6 * SCALE24 * SCALE4) &&
             ile (6 * SCALE24 * SCALE4) (r.gHi * r.bHi * m6)
  kapOk && bOk && nvOk && cOk && gOk

def table1Rows : List T1Row := [
  { mNum := 0, mDen := 1, ns := 8, nt := 4, z := 1, mthLo := 707106781186, mthHi := 707106781187, cscrLo := 173611111111, cscrHi := 173611111112, phiSqLo := 1999999999999, phiSqHi := 2000000000001, cinfLo := 178632794954, cinfHi := 178632794955 },
  { mNum := 0, mDen := 1, ns := 8, nt := 4, z := 2, mthLo := 707106781186, mthHi := 707106781187, cscrLo := 55555555555, cscrHi := 55555555556, phiSqLo := 1756423150691, phiSqHi := 1756423150692, cinfLo := 47864513149, cinfHi := 47864513150 },
  { mNum := 0, mDen := 1, ns := 8, nt := 4, z := 3, mthLo := 707106781186, mthHi := 707106781187, cscrLo := 6944444444, cscrHi := 6944444445, phiSqLo := 999999999999, phiSqHi := 1000000000001, cinfLo := 12825257644, cinfHi := 12825257645 },
  { mNum := 0, mDen := 1, ns := 8, nt := 6, z := 2, mthLo := 500000000000, mthHi := 500000000000, cscrLo := 111874999999, cscrHi := 111875000001, phiSqLo := 4000000000000, phiSqHi := 4000000000000, cinfLo := 82718493253, cinfHi := 82718493254 },
  { mNum := 0, mDen := 1, ns := 8, nt := 8, z := 2, mthLo := 382683432365, mthHi := 382683432366, cscrLo := 173010380622, cscrHi := 173010380623, phiSqLo := 6828427124746, phiSqHi := 6828427124747, cinfLo := 107628480275, cinfHi := 107628480276 },
  { mNum := 0, mDen := 1, ns := 8, nt := 12, z := 2, mthLo := 258819045102, mthHi := 258819045103, cscrLo := 297673706764, cscrHi := 297673706765, phiSqLo := 14928203230275, phiSqHi := 14928203230276, cinfLo := 133745674746, cinfHi := 133745674747 },
  { mNum := 1, mDen := 2, ns := 8, nt := 4, z := 2, mthLo := 866025403784, mthHi := 866025403785, cscrLo := 27210884353, cscrHi := 27210884354, phiSqLo := 950967562208, phiSqHi := 950967562209, cinfLo := 24891864348, cinfHi := 24891864349 },
  { mNum := 1, mDen := 2, ns := 8, nt := 4, z := 3, mthLo := 866025403784, mthHi := 866025403785, cscrLo := 3265306122, cscrHi := 3265306123, phiSqLo := 415843173945, phiSqHi := 415843173946, cinfLo := 5195234588, cinfHi := 5195234589 },
  { mNum := 1, mDen := 2, ns := 8, nt := 6, z := 3, mthLo := 707106781186, mthHi := 707106781187, cscrLo := 4965566473, cscrHi := 4965566474, phiSqLo := 999999999999, phiSqHi := 1000000000001, cinfLo := 9010263617, cinfHi := 9010263618 },
  { mNum := 1, mDen := 1, ns := 8, nt := 4, z := 3, mthLo := 1224744871391, mthHi := 1224744871392, cscrLo := 624999999, cscrHi := 625000001, phiSqLo := 68323804752, phiSqHi := 68323804753, cinfLo := 819675573, cinfHi := 819675574 }

]

def table2Rows : List T2Row := [
  { nCol := 2, mNum := 1, mDen := 2, ns := 6, z := 1, cscrLo := 322852172611, cscrHi := 322852172612, phiSqLo := 4000000000000, phiSqHi := 4000000000000, cinfLo := 305572809000, cinfHi := 305572809001 },
  { nCol := 2, mNum := 1, mDen := 2, ns := 6, z := 2, cscrLo := 117543629935, cscrHi := 117543629936, phiSqLo := 4000000000000, phiSqHi := 4000000000000, cinfLo := 116718427000, cinfHi := 116718427001 },
  { nCol := 3, mNum := 1, mDen := 2, ns := 6, z := 1, cscrLo := 314385296020, cscrHi := 314385296021, phiSqLo := 4000000000000, phiSqHi := 4000000000000, cinfLo := 305572809000, cinfHi := 305572809001 },
  { nCol := 3, mNum := 1, mDen := 2, ns := 6, z := 2, cscrLo := 131276693624, cscrHi := 131276693625, phiSqLo := 4000000000000, phiSqHi := 4000000000000, cinfLo := 116718427000, cinfHi := 116718427001 },
  { nCol := 3, mNum := 1, mDen := 2, ns := 6, z := 3, cscrLo := 91554301198, cscrHi := 91554301199, phiSqLo := 3325499866553, phiSqHi := 3325499866554, cinfLo := 44582472000, cinfHi := 44582472001 },
  { nCol := 3, mNum := 1, mDen := 1, ns := 6, z := 2, cscrLo := 15135203207, cscrHi := 15135203208, phiSqLo := 577796991656, phiSqHi := 577796991657, cinfLo := 14718625761, cinfHi := 14718625762 }

]

def table3Rows : List T3Row := [
  { nCol := 3, nf := 0, mVal := 3, z := 0, kNum := 39, kDen := 50, kappaLo := 780000000000, bLo := 8230452674897119341563, bHi := 8230452674897119341564, nvLo := 10551862403714255566107, nvHi := 10551862403714255566108, cLo := 473849, cHi := 473851, gLo := 9999, gHi := 10001 },
  { nCol := 3, nf := 0, mVal := 3, z := 2, kNum := 39, kDen := 50, kappaLo := 780000000000, bLo := 128774481660083377158, bHi := 128774481660083377159, nvLo := 165095489307799201485, nvHi := 165095489307799201486, cLo := 30285503, cHi := 30285504, gLo := 639136, gHi := 639137 },
  { nCol := 3, nf := 0, mVal := 3, z := 4, kNum := 39, kDen := 50, kappaLo := 780000000000, bLo := 4173366406494831, bHi := 4173366406494832, nvLo := 5350469751916450, nvHi := 5350469751916451, cLo := 934497386553, cHi := 934497386554, gLo := 19721375679, gHi := 19721375680 },
  { nCol := 3, nf := 0, mVal := 3, z := 6, kNum := 39, kDen := 50, kappaLo := 780000000000, bLo := 22277752521, bHi := 22277752522, nvLo := 28561221181, nvHi := 28561221182, cLo := 175062542609867246, cHi := 175062542609867247, gLo := 3694471723327366, gHi := 3694471723327367 },
  { nCol := 3, nf := 2, mVal := 3, z := 2, kNum := 151, kDen := 450, kappaLo := 335555555555, bLo := 128774481660083377158, bHi := 128774481660083377159, nvLo := 383765011569784898817, nvHi := 383765011569784898818, cLo := 13028806, cHi := 13028807, gLo := 639136, gHi := 639137 },
  { nCol := 3, nf := 2, mVal := 3, z := 4, kNum := 151, kDen := 450, kappaLo := 335555555555, bLo := 4173366406494831, bHi := 4173366406494832, nvLo := 12437184655117047, nvHi := 12437184655117048, cLo := 402020243218, cHi := 402020243219, gLo := 19721375679, gHi := 19721375680 },
  { nCol := 3, nf := 2, mVal := 3, z := 6, kNum := 151, kDen := 450, kappaLo := 335555555555, bLo := 22277752521, bHi := 22277752522, nvLo := 66390653208, nvHi := 66390653209, cLo := 75311806080028359, cHi := 75311806080028360, gLo := 3694471723327366, gHi := 3694471723327367 },
  { nCol := 4, nf := 2, mVal := 3, z := 4, kNum := 134, kDen := 225, kappaLo := 595555555555, bLo := 4173366406494831, bHi := 4173366406494832, nvLo := 7007518219860724, nvHi := 7007518219860725, cLo := 713519372069, cHi := 713519372070, gLo := 19721375679, gHi := 19721375680 }
]

end Airr_9X2B63


