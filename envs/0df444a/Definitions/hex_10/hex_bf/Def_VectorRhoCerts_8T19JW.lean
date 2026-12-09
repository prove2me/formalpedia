-- Prove2me | Definitions.hex_10.hex_bf.Def_VectorRhoCerts_8T19JW
-- name    : VectorRhoCerts_8T19JW
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T08:03:46.829331+00:00
-- url     : https://prove2.me/theorems/10bf0901-1f46-55e9-b435-9130b51f4c28
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Lattice QCD Vector-Meson (rho) Correlators and Pseudoscalar-Vector Weingarten Splittin
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Lattice QCD Vector-Meson (rho) Correlators and Pseudoscalar-Vector Weingarten Splittings: All-Coupling Parity-Block Envelopes, Exact 2D and 1D SU(2)/SU(3) Algebraic Solutions, and Exponentially Distance-Decaying 4D Bakry-Emery Concentration** (`ARR-2026-51Z1XWEN0W8T19JW`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/VectorRhoCerts.lean` ([AIRR.SCIENCE record `ARR-2026-51Z1XWEN0W8T19JW`](https://airr.science/papers/ARR-2026-51Z1XWEN0W8T19JW/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice QCD Vector-Meson (rho) Correlators and Pseudoscalar-Vector Weingarten Splittings: All-Coupling Parity-Block Envelopes,", AIRR.SCIENCE record ARR-2026-51Z1XWEN0W8T19JW, https://airr.science/papers/ARR-2026-51Z1XWEN0W8T19JW/ (DOI: 10.5281/zenodo.24731154) â€” src/lean/VectorRhoCerts.lean (definitions)

-- YM-87 (ARR-2026-51Z1XWEN0W8T19JW): Standalone zero-import, zero-axiom Lean 4.36.0
-- formal certificate for all 24 exported discrete inequalities and exact rational
-- 4D Bakry-Emery pi/rho/Delta concentration bounds (proved strictly by rfl).

namespace Airr_8T19JW

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)

structure T1Row where
  ns : Int
  nt : Int
  t : Int
  cpiLo : Int
  cpiHi : Int
  crhoLo : Int
  crhoHi : Int
  delLo : Int
  delHi : Int
  phiSqLo : Int
  phiSqHi : Int

structure T2Row where
  nCol : Int
  nt : Int
  t : Int
  cpiLo : Int
  cpiHi : Int
  phiSqLo : Int
  phiSqHi : Int
  cinfLo : Int
  cinfHi : Int

structure T3Row where
  nCol : Int
  nf : Int
  mVal : Int
  t : Int
  kNum : Int
  kDen : Int
  kappaLo : Int
  bLo : Int
  bHi : Int
  nvRhoLo : Int
  nvRhoHi : Int
  nvDelLo : Int
  nvDelHi : Int
  cDelLo : Int
  cDelHi : Int
  gLo : Int
  gHi : Int

def SCALE12 : Int := 1000000000000
def SCALE24 : Int := 1000000000000000000000000
def SCALE4  : Int := 10000

def checkT1 (r : T1Row) : Bool :=
  ilt 0 r.cpiLo && ile r.cpiLo r.cpiHi &&
  ile r.crhoLo r.crhoHi &&
  ile (-r.cpiHi) r.crhoLo && ile r.crhoHi r.cpiHi &&
  ile 0 r.delLo && ile r.delLo r.delHi &&
  ile (r.cpiLo - r.crhoHi) r.delHi && ile r.delLo (r.cpiHi - r.crhoLo) &&
  ile r.cpiHi r.phiSqHi && ile r.phiSqLo r.phiSqHi

def checkT2 (r : T2Row) : Bool :=
  ilt 0 r.cpiLo && ile r.cpiLo r.cpiHi &&
  ile r.cpiHi r.phiSqHi && ile r.phiSqLo r.phiSqHi &&
  ilt 0 r.cinfLo && ile r.cinfLo r.cinfHi

def checkT3 (r : T3Row) : Bool :=
  let kapOk := ilt 0 r.kNum && ilt 0 r.kDen && ile (r.kappaLo * r.kDen) (r.kNum * SCALE12)
  let bOk := ilt 0 r.bLo && ile r.bLo r.bHi
  let rhoOk := ilt 0 r.nvRhoLo && ile r.nvRhoLo r.nvRhoHi &&
               ile (r.nvRhoLo * r.kNum) (r.bHi * r.kDen) &&
               ile (r.bLo * r.kDen) (r.nvRhoHi * r.kNum)
  let delOk := ilt 0 r.nvDelLo && ile r.nvDelLo r.nvDelHi &&
               ile (r.nvDelLo * r.kNum) (4 * r.bHi * r.kDen) &&
               ile (4 * r.bLo * r.kDen) (r.nvDelHi * r.kNum)
  let cOk := ilt 0 r.cDelLo && ile r.cDelLo r.cDelHi &&
             ile (8 * r.cDelLo * r.bLo * r.kDen) (r.kNum * SCALE24 * SCALE4) &&
             ile (r.kNum * SCALE24 * SCALE4) (8 * r.cDelHi * r.bHi * r.kDen)
  let m6 := r.mVal * r.mVal * r.mVal * r.mVal * r.mVal * r.mVal
  let gOk := ilt 0 r.gLo && ile r.gLo r.gHi &&
             ile (r.gLo * r.bLo * m6) (6 * SCALE24 * SCALE4) &&
             ile (6 * SCALE24 * SCALE4) (r.gHi * r.bHi * m6)
  kapOk && bOk && rhoOk && delOk && cOk && gOk

def table1Rows : List T1Row := [
  { ns := 4, nt := 8, t := 0, cpiLo := 511605851187, cpiHi := 511605851188, crhoLo := 56606690092, crhoHi := 56606690093, delLo := 454999161095, delHi := 454999161096, phiSqLo := 16000000000000, phiSqHi := 16000000000000 },
  { ns := 4, nt := 8, t := 2, cpiLo := 59499108957, cpiHi := 59499108958, crhoLo := 47851130433, crhoHi := 47851130434, delLo := 11647978524, delHi := 11647978525, phiSqLo := 16000000000000, phiSqHi := 16000000000000 },
  { ns := 4, nt := 8, t := 0, cpiLo := 589166766751, cpiHi := 589166766752, crhoLo := 234255041989, crhoHi := 234255041990, delLo := 354911724762, delHi := 354911724763, phiSqLo := 4000000000000, phiSqHi := 4000000000000 },
  { ns := 4, nt := 8, t := 2, cpiLo := 45343261795, cpiHi := 45343261796, crhoLo := 38100165371, crhoHi := 38100165372, delLo := 7243096423, delHi := 7243096424, phiSqLo := 4000000000000, phiSqHi := 4000000000000 },
  { ns := 6, nt := 8, t := 0, cpiLo := 577077889979, cpiHi := 577077889980, crhoLo := 78807993785, crhoHi := 78807993786, delLo := 498269896193, delHi := 498269896194, phiSqLo := 4000000000000, phiSqHi := 4000000000000 },
  { ns := 6, nt := 8, t := 2, cpiLo := 36438104653, cpiHi := 36438104654, crhoLo := 22597274203, crhoHi := 22597274204, delLo := 13840830449, delHi := 13840830450, phiSqLo := 4000000000000, phiSqHi := 4000000000000 },
  { ns := 8, nt := 8, t := 2, cpiLo := 34013785907, cpiHi := 34013785908, crhoLo := 15269364349, crhoHi := 15269364350, delLo := 18744421557, delHi := 18744421558, phiSqLo := 4000000000000, phiSqHi := 4000000000000 },
  { ns := 12, nt := 8, t := 2, cpiLo := 33333472925, cpiHi := 33333472926, crhoLo := 10393250048, crhoHi := 10393250049, delLo := 22940222876, delHi := 22940222877, phiSqLo := 4000000000000, phiSqHi := 4000000000000 },
  { ns := 6, nt := 8, t := 2, cpiLo := 7604583818, cpiHi := 7604583819, crhoLo := 5040892102, crhoHi := 5040892103, delLo := 2563691716, delHi := 2563691717, phiSqLo := 577796991656, phiSqHi := 577796991657 },
  { ns := 6, nt := 8, t := 2, cpiLo := 468655017, cpiHi := 468655018, crhoLo := 385633447, crhoHi := 385633448, delLo := 83021570, delHi := 83021571, phiSqLo := 26835677090, phiSqHi := 26835677091 }
]

def table2Rows : List T2Row := [
  { nCol := 2, nt := 6, t := 1, cpiLo := 322852172611, cpiHi := 322852172612, phiSqLo := 4000000000000, phiSqHi := 4000000000000, cinfLo := 305572809000, cinfHi := 305572809001 },
  { nCol := 2, nt := 6, t := 2, cpiLo := 117543629935, cpiHi := 117543629936, phiSqLo := 4000000000000, phiSqHi := 4000000000000, cinfLo := 116718427000, cinfHi := 116718427001 },
  { nCol := 3, nt := 6, t := 1, cpiLo := 315777801858, cpiHi := 315777801859, phiSqLo := 4000000000000, phiSqHi := 4000000000000, cinfLo := 305572809000, cinfHi := 305572809001 },
  { nCol := 3, nt := 6, t := 2, cpiLo := 129272983242, cpiHi := 129272983243, phiSqLo := 4000000000000, phiSqHi := 4000000000000, cinfLo := 116718427000, cinfHi := 116718427001 },
  { nCol := 3, nt := 6, t := 3, cpiLo := 93252409307, cpiHi := 93252409308, phiSqLo := 3325499866553, phiSqHi := 3325499866554, cinfLo := 44582472000, cinfHi := 44582472001 },
  { nCol := 3, nt := 6, t := 2, cpiLo := 15134328782, cpiHi := 15134328783, phiSqLo := 577796991656, phiSqHi := 577796991657, cinfLo := 14718625761, cinfHi := 14718625762 }
]

def table3Rows : List T3Row := [
  { nCol := 3, nf := 0, mVal := 3, t := 0, kNum := 39, kDen := 50, kappaLo := 780000000000, bLo := 8230452674897119341563, bHi := 8230452674897119341564, nvRhoLo := 10551862403714255566107, nvRhoHi := 10551862403714255566108, nvDelLo := 42207449614857022264429, nvDelHi := 42207449614857022264430, cDelLo := 118462, cDelHi := 118463, gLo := 9999, gHi := 10001 },
  { nCol := 3, nf := 0, mVal := 3, t := 2, kNum := 39, kDen := 50, kappaLo := 780000000000, bLo := 128774481660083377158, bHi := 128774481660083377159, nvRhoLo := 165095489307799201485, nvRhoHi := 165095489307799201486, nvDelLo := 660381957231196805942, nvDelHi := 660381957231196805943, cDelLo := 7571375, cDelHi := 7571376, gLo := 639136, gHi := 639137 },
  { nCol := 3, nf := 0, mVal := 3, t := 4, kNum := 39, kDen := 50, kappaLo := 780000000000, bLo := 4173366406494831, bHi := 4173366406494832, nvRhoLo := 5350469751916450, nvRhoHi := 5350469751916451, nvDelLo := 21401879007665801, nvDelHi := 21401879007665802, cDelLo := 233624346638, cDelHi := 233624346639, gLo := 19721375679, gHi := 19721375680 },
  { nCol := 3, nf := 0, mVal := 3, t := 6, kNum := 39, kDen := 50, kappaLo := 780000000000, bLo := 22277752521, bHi := 22277752522, nvRhoLo := 28561221181, nvRhoHi := 28561221182, nvDelLo := 114244884724, nvDelHi := 114244884725, cDelLo := 43765635652466811, cDelHi := 43765635652466812, gLo := 3694471723327366, gHi := 3694471723327367 },
  { nCol := 3, nf := 2, mVal := 3, t := 2, kNum := 151, kDen := 450, kappaLo := 335555555555, bLo := 128774481660083377158, bHi := 128774481660083377159, nvRhoLo := 383765011569784898817, nvRhoHi := 383765011569784898818, nvDelLo := 1535060046279139595270, nvDelHi := 1535060046279139595271, cDelLo := 3257201, cDelHi := 3257202, gLo := 639136, gHi := 639137 },
  { nCol := 3, nf := 2, mVal := 3, t := 4, kNum := 151, kDen := 450, kappaLo := 335555555555, bLo := 4173366406494831, bHi := 4173366406494832, nvRhoLo := 12437184655117047, nvRhoHi := 12437184655117048, nvDelLo := 49748738620468188, nvDelHi := 49748738620468189, cDelLo := 100505060804, cDelHi := 100505060805, gLo := 19721375679, gHi := 19721375680 },
  { nCol := 3, nf := 2, mVal := 3, t := 6, kNum := 151, kDen := 450, kappaLo := 335555555555, bLo := 22277752521, bHi := 22277752522, nvRhoLo := 66390653208, nvRhoHi := 66390653209, nvDelLo := 265562612835, nvDelHi := 265562612836, cDelLo := 18827951520007089, cDelHi := 18827951520007090, gLo := 3694471723327366, gHi := 3694471723327367 },
  { nCol := 4, nf := 2, mVal := 3, t := 4, kNum := 134, kDen := 225, kappaLo := 595555555555, bLo := 4173366406494831, bHi := 4173366406494832, nvRhoLo := 7007518219860724, nvRhoHi := 7007518219860725, nvDelLo := 28030072879442897, nvDelHi := 28030072879442898, cDelLo := 178379843017, cDelHi := 178379843018, gLo := 19721375679, gHi := 19721375680 }
]

end Airr_8T19JW


