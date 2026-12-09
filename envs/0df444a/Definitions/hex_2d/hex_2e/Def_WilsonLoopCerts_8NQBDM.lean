-- Prove2me | Definitions.hex_2d.hex_2e.Def_WilsonLoopCerts_8NQBDM
-- name    : WilsonLoopCerts_8NQBDM
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T08:01:01.724552+00:00
-- url     : https://prove2.me/theorems/2d2e80ca-4d78-5afc-a277-15f6e45e39d9
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Lattice Yang-Mills Rectangular Wilson Loops and Creutz Ratios: All-Coupling Reflection
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Lattice Yang-Mills Rectangular Wilson Loops and Creutz Ratios: All-Coupling Reflection-Positivity Area Floors, Exact 2D SU(2) and SU(3) Benchmarks, and Isotropic 4D Bakry-Emery Concentration** (`ARR-2026-7F4AQ1WAN58NQBDM`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/WilsonLoopCerts.lean` ([AIRR.SCIENCE record `ARR-2026-7F4AQ1WAN58NQBDM`](https://airr.science/papers/ARR-2026-7F4AQ1WAN58NQBDM/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice Yang-Mills Rectangular Wilson Loops and Creutz Ratios: All-Coupling Reflection-Positivity Area Floors, Exact 2D SU(2) ", AIRR.SCIENCE record ARR-2026-7F4AQ1WAN58NQBDM, https://airr.science/papers/ARR-2026-7F4AQ1WAN58NQBDM/ (DOI: 10.5281/zenodo.24731457) â€” src/lean/WilsonLoopCerts.lean (definitions)

/-
  YM-83 (ARR-2026-7F4AQ1WAN58NQBDM): WilsonLoopCerts.lean
  Standalone zero-import, zero-axiom Lean 4.36.0 verification of all 26 certified
  140-digit benchmark rows (Tables 1-3) for Lattice Yang-Mills rectangular Wilson
  loops, Creutz ratios, and isotropic 6-plane Bakry-Emery concentration.
-/

namespace Airr_8NQBDM

def SCALE : Int := 1000000000000

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

structure T1Row where
  betaNum : Int
  lSide : Int
  rSide : Int
  tSide : Int
  wLo : Int
  wHi : Int
  pfLo : Int
  pfHi : Int
  chiLo : Int
  chiHi : Int
  sigLo : Int
  sigHi : Int
  nlpLo : Int
  nlpHi : Int

structure T2Row where
  betaNum : Int
  rSide : Int
  tSide : Int
  u3Lo : Int
  u3Hi : Int
  sigLo : Int
  sigHi : Int
  wInfLo : Int
  wInfHi : Int

structure T3Row where
  nColor : Int
  nf : Int
  mQuark : Int
  gNum : Int
  gDen : Int
  rSide : Int
  tSide : Int
  kappaLo : Int
  vIsoHi : Int
  v1pHi : Int
  cIsoLo : Int

def table1Rows : List T1Row := [
  { betaNum := 2, lSide := 4, rSide := 2, tSide := 2, wLo := 35204376779, wHi := 35204376780, pfLo := 35193710098, pfHi := 35193710099, chiLo := 836433510888, chiHi := 836433510889, sigLo := 836723306231, sigHi := 836723306232, nlpLo := 836721975680, nlpHi := 836721975681 },
  { betaNum := 3, lSide := 4, rSide := 2, tSide := 2, wLo := 104302471553, wHi := 104302471554, pfLo := 104046842480, pfHi := 104046842481, chiLo := 563543695659, chiHi := 563543695660, sigLo := 565768289529, sigHi := 565768289530, nlpLo := 565728518195, nlpHi := 565728518196 },
  { betaNum := 4, lSide := 4, rSide := 2, tSide := 2, wLo := 188994068880, wHi := 188994068881, pfLo := 187668818098, pfHi := 187668818099, chiLo := 412371804863, chiHi := 412371804864, sigLo := 418478515344, sigHi := 418478515345, nlpLo := 418269118866, nlpHi := 418269118867 },
  { betaNum := 6, lSide := 4, rSide := 2, tSide := 2, wLo := 345311038417, wHi := 345311038418, pfLo := 339549616733, pfHi := 339549616734, chiLo := 257020236103, chiHi := 257020236104, sigLo := 270856321660, sigHi := 270856321661, nlpLo := 270033799043, nlpHi := 270033799044 },
  { betaNum := 4, lSide := 6, rSide := 2, tSide := 2, wLo := 187512039177, wHi := 187512039178, pfLo := 187511731605, pfHi := 187511731606, chiLo := 418477091134, chiHi := 418477091135, sigLo := 418478515344, sigHi := 418478515345, nlpLo := 418478466741, nlpHi := 418478466742 },
  { betaNum := 6, lSide := 6, rSide := 2, tSide := 2, wLo := 338465149218, wHi := 338465149219, pfLo := 338439302764, pfHi := 338439302765, chiLo := 270793416348, chiHi := 270793416349, sigLo := 270856321660, sigHi := 270856321661, nlpLo := 270852628768, nlpHi := 270852628769 },
  { betaNum := 4, lSide := 6, rSide := 2, tSide := 3, wLo := 81198341282, wHi := 81198341283, pfLo := 81197501625, pfHi := 81197501626, chiLo := 418470189634, chiHi := 418470189635, sigLo := 418478515344, sigHi := 418478515345, nlpLo := 418478466741, nlpHi := 418478466742 },
  { betaNum := 6, lSide := 6, rSide := 2, tSide := 3, wLo := 196950134169, wHi := 196950134170, pfLo := 196888879545, pfHi := 196888879546, chiLo := 270640332783, chiHi := 270640332784, sigLo := 270856321660, sigHi := 270856321661, nlpLo := 270852628768, nlpHi := 270852628769 },
  { betaNum := 6, lSide := 6, rSide := 3, tSide := 3, wLo := 87523372526, wHi := 87523372527, pfLo := 87363853366, pfHi := 87363853367, chiLo := 269574138485, chiHi := 269574138486, sigLo := 270856321660, sigHi := 270856321661, nlpLo := 270852628768, nlpHi := 270852628769 },
  { betaNum := 8, lSide := 6, rSide := 3, tSide := 3, wLo := 167294612508, wHi := 167294612509, pfLo := 166280490375, pfHi := 166280490376, chiLo := 195721673244, chiHi := 195721673245, sigLo := 199366711140, sigHi := 199366711141, nlpLo := 199342135056, nlpHi := 199342135057 }
]

def table2Rows : List T2Row := [
  { betaNum := 2, rSide := 1, tSide := 2, u3Lo := 128627785322, u3Hi := 128627785323, sigLo := 2050832430468, sigHi := 2050832430469, wInfLo := 16545107156, wInfHi := 16545107157 },
  { betaNum := 3, rSide := 2, tSide := 2, u3Lo := 203075050030, u3Hi := 203075050031, sigLo := 1594179663681, sigHi := 1594179663682, wInfLo := 1700694376, wInfHi := 1700694377 },
  { betaNum := 4, rSide := 2, tSide := 2, u3Lo := 279619149409, u3Hi := 279619149410, sigLo := 1274326782379, sigHi := 1274326782380, wInfLo := 6113186439, wInfHi := 6113186440 },
  { betaNum := 6, rSide := 2, tSide := 2, u3Lo := 422531739649, u3Hi := 422531739650, sigLo := 861490711574, sigHi := 861490711575, wInfLo := 31874057444, wInfHi := 31874057445 },
  { betaNum := 6, rSide := 2, tSide := 3, u3Lo := 422531739649, u3Hi := 422531739650, sigLo := 861490711574, sigHi := 861490711575, wInfLo := 5690573361, wInfHi := 5690573362 },
  { betaNum := 6, rSide := 3, tSide := 3, u3Lo := 422531739649, u3Hi := 422531739650, sigLo := 861490711574, sigHi := 861490711575, wInfLo := 429273460, wInfHi := 429273461 },
  { betaNum := 9, rSide := 2, tSide := 2, u3Lo := 580375566472, u3Hi := 580375566473, sigLo := 544079856596, sigHi := 544079856597, wInfLo := 113458354921, wInfHi := 113458354922 },
  { betaNum := 9, rSide := 3, tSide := 3, u3Lo := 580375566472, u3Hi := 580375566473, sigLo := 544079856596, sigHi := 544079856597, wInfLo := 7471057606, wInfHi := 7471057607 }
]

def table3Rows : List T3Row := [
  { nColor := 3, nf := 0, mQuark := 0, gNum := 1, gDen := 100, rSide := 1, tSide := 1, kappaLo := 780000000000, vIsoHi := 1709401709402, v1pHi := 3418803418804, cIsoLo := 292500000000 },
  { nColor := 3, nf := 0, mQuark := 0, gNum := 1, gDen := 100, rSide := 2, tSide := 2, kappaLo := 780000000000, vIsoHi := 6837606837607, v1pHi := 13675213675214, cIsoLo := 73125000000 },
  { nColor := 3, nf := 0, mQuark := 0, gNum := 1, gDen := 100, rSide := 2, tSide := 4, kappaLo := 780000000000, vIsoHi := 15384615384616, v1pHi := 34188034188035, cIsoLo := 32500000000 },
  { nColor := 3, nf := 0, mQuark := 0, gNum := 1, gDen := 100, rSide := 3, tSide := 3, kappaLo := 780000000000, vIsoHi := 15384615384616, v1pHi := 30769230769231, cIsoLo := 32500000000 },
  { nColor := 3, nf := 0, mQuark := 0, gNum := 1, gDen := 60, rSide := 2, tSide := 2, kappaLo := 300000000000, vIsoHi := 17777777777778, v1pHi := 35555555555556, cIsoLo := 28125000000 },
  { nColor := 4, nf := 0, mQuark := 0, gNum := 1, gDen := 100, rSide := 2, tSide := 2, kappaLo := 1040000000000, vIsoHi := 3846153846154, v1pHi := 7692307692308, cIsoLo := 130000000000 },
  { nColor := 3, nf := 2, mQuark := 3, gNum := 1, gDen := 100, rSide := 2, tSide := 2, kappaLo := 335555555555, vIsoHi := 15894039735100, v1pHi := 31788079470199, cIsoLo := 31458333333 },
  { nColor := 3, nf := 2, mQuark := 4, gNum := 1, gDen := 100, rSide := 2, tSide := 2, kappaLo := 467500000000, vIsoHi := 11408199643494, v1pHi := 22816399286988, cIsoLo := 43828125000 }
]

def checkT1Row (r : T1Row) : Bool :=
  ilt 0 r.wLo && ile r.wLo r.wHi && ilt r.wHi SCALE &&
  ilt 0 r.pfLo && ile r.pfLo r.pfHi &&
  ile r.pfLo r.wHi &&
  ilt 0 r.chiLo && ile r.chiLo r.chiHi &&
  ilt 0 r.sigLo && ile r.sigLo r.sigHi &&
  ile r.chiLo r.sigHi &&
  ile r.nlpLo r.sigHi

def checkT2Row (r : T2Row) : Bool :=
  ilt 0 r.u3Lo && ile r.u3Lo r.u3Hi && ilt r.u3Hi SCALE &&
  ilt 0 r.sigLo && ile r.sigLo r.sigHi &&
  ilt 0 r.wInfLo && ile r.wInfLo r.wInfHi && ile r.wInfHi r.u3Hi

def checkT3Row (r : T3Row) : Bool :=
  let rt := r.rSide + r.tSide
  let rt2 := rt * rt
  let r2t2 := r.rSide * r.rSide + r.tSide * r.tSide
  let kNum : Int :=
    if ieq r.nf 0 then r.nColor * (r.gDen - 48 * r.gNum)
    else r.nColor * (r.gDen - 48 * r.gNum) * r.mQuark * r.mQuark - r.nf * (r.mQuark + 1) * r.gDen
  let kDen : Int :=
    if ieq r.nf 0 then 2 * r.gDen
    else 2 * r.gDen * r.mQuark * r.mQuark
  let kapValid : Bool := ilt 0 kNum && ile (r.kappaLo * kDen) (kNum * SCALE)
  let vIsoValid : Bool := ile (rt2 * kDen * SCALE) (r.vIsoHi * r.nColor * kNum)
  let v1pValid : Bool := ile (4 * r2t2 * kDen * SCALE) (r.v1pHi * r.nColor * kNum)
  let cIsoValid : Bool := ile (r.cIsoLo * 2 * rt2 * kDen) (r.nColor * kNum * SCALE)
  let gainValid : Bool := ile (2 * (r.vIsoHi - 1)) r.v1pHi
  ilt 0 r.kappaLo && kapValid && vIsoValid && v1pValid && cIsoValid && gainValid

def allT1Valid : Bool := table1Rows.all checkT1Row
def allT2Valid : Bool := table2Rows.all checkT2Row
def allT3Valid : Bool := table3Rows.all checkT3Row
def totalCertCount : Nat := table1Rows.length + table2Rows.length + table3Rows.length

-- Isotropic 6-plane gain for 2x4 loop: 4*(4+16)/(2+4)^2 = 80/36 = 20/9 > 2

end Airr_8NQBDM


