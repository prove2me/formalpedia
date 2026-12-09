-- Prove2me | Definitions.hex_d2.hex_c7.Def_PolyakovSuscCerts_8YNV8T
-- name    : PolyakovSuscCerts_8YNV8T
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T07:04:26.666381+00:00
-- url     : https://prove2.me/theorems/d2c772d4-b504-5b78-aaa6-dac5804dbc60
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Lattice Yang-Mills Polyakov-Loop Susceptibility: All-Coupling Reflection-Positivity Sp
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Lattice Yang-Mills Polyakov-Loop Susceptibility: All-Coupling Reflection-Positivity Spectral Floors, Exact 2D SU(2) and SU(3) Closed Forms, and Volume-Independent 4D Bakry-Emery Confinement Ceilings** (`ARR-2026-7K7VSFS8DM8YNV8T`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/PolyakovSuscCerts.lean` ([AIRR.SCIENCE record `ARR-2026-7K7VSFS8DM8YNV8T`](https://airr.science/papers/ARR-2026-7K7VSFS8DM8YNV8T/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice Yang-Mills Polyakov-Loop Susceptibility: All-Coupling Reflection-Positivity Spectral Floors, Exact 2D SU(2) and SU(3) ", AIRR.SCIENCE record ARR-2026-7K7VSFS8DM8YNV8T, https://airr.science/papers/ARR-2026-7K7VSFS8DM8YNV8T/ (DOI: 10.5281/zenodo.24731270) â€” src/lean/PolyakovSuscCerts.lean (definitions)

/-
  YM-81 (ARR-2026-7K7VSFS8DM8YNV8T): PolyakovSuscCerts.lean
  Standalone zero-import, zero-axiom Lean 4.36.0 verification of all 26 certified
  140-digit benchmark rows (Tables 1-3) for Lattice Yang-Mills Polyakov-loop
  susceptibility bounds.
-/

namespace Airr_8YNV8T

def SCALE : Int := 1000000000000

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

structure T1Row where
  betaNum : Int
  betaDen : Int
  ns : Int
  nt : Int
  g0Lo : Int
  g0Hi : Int
  chiRpLo : Int
  chiRpHi : Int
  chiPLo : Int
  chiPHi : Int
  chiTurLo : Int
  chiTurHi : Int
  chiInfLo : Int
  chiInfHi : Int

structure T2Row where
  betaNum : Int
  betaDen : Int
  nt : Int
  u3Lo : Int
  u3Hi : Int
  sig3Lo : Int
  sig3Hi : Int
  chiInfLo : Int
  chiInfHi : Int

structure T3Row where
  nColor : Int
  nf : Int
  mQuark : Int
  gNum : Int
  gDen : Int
  nt : Int
  kappaLo : Int
  chiCeilHi : Int
  hasVarCeil : Bool
  varCeilHi : Int
  cLLo : Int

def table1Rows : List T1Row := [
  { betaNum := 1, betaDen := 2, ns := 4, nt := 2, g0Lo := 250000013721, g0Hi := 250000013722, chiRpLo := 257713466130, chiRpHi := 257713466131, chiPLo := 257772008057, chiPHi := 257772008058, chiTurLo := 257772008293, chiTurHi := 257772008294, chiInfLo := 257772022441, chiInfHi := 257772022442 },
  { betaNum := 1, betaDen := 1, ns := 4, nt := 2, g0Lo := 250002769674, g0Hi := 250002769675, chiRpLo := 279782775168, chiRpHi := 279782775169, chiPLo := 280609352611, chiPHi := 280609352612, chiTurLo := 280609539950, chiTurHi := 280609539951, chiInfLo := 280612648805, chiInfHi := 280612648806 },
  { betaNum := 2, betaDen := 1, ns := 4, nt := 2, g0Lo := 250309288495, g0Hi := 250309288496, chiRpLo := 356754668360, chiRpHi := 356754668361, chiPLo := 364930116296, chiPHi := 364930116297, chiTurLo := 365007232609, chiTurHi := 365007232610, chiInfLo := 365459885393, chiInfHi := 365459885394 },
  { betaNum := 3, betaDen := 1, ns := 4, nt := 2, g0Lo := 252679560890, g0Hi := 252679560891, chiRpLo := 460877067585, chiRpHi := 460877067586, chiPLo := 481464664874, chiPHi := 481464664875, chiTurLo := 482766180020, chiTurHi := 482766180021, chiInfLo := 488047982454, chiInfHi := 488047982455 },
  { betaNum := 4, betaDen := 1, ns := 4, nt := 2, g0Lo := 258535244017, g0Hi := 258535244018, chiRpLo := 573833447518, chiRpHi := 573833447519, chiPLo := 603601403322, chiPHi := 603601403323, chiTurLo := 609657848543, chiTurHi := 609657848544, chiInfLo := 631874974400, chiInfHi := 631874974401 },
  { betaNum := 2, betaDen := 1, ns := 6, nt := 2, g0Lo := 250010897067, g0Hi := 250010897068, chiRpLo := 363220057273, chiRpHi := 363220057274, chiPLo := 365441220056, chiPHi := 365441220057, chiTurLo := 365443954947, chiTurHi := 365443954948, chiInfLo := 365459885393, chiInfHi := 365459885394 },
  { betaNum := 2, betaDen := 1, ns := 8, nt := 2, g0Lo := 250000383522, g0Hi := 250000383523, chiRpLo := 365013580424, chiRpHi := 365013580425, chiPLo := 365459228467, chiPHi := 365459228468, chiTurLo := 365459324744, chiTurHi := 365459324745, chiInfLo := 365459885393, chiInfHi := 365459885394 },
  { betaNum := 2, betaDen := 1, ns := 4, nt := 4, g0Lo := 250000383522, g0Hi := 250000383523, chiRpLo := 267929332280, chiRpHi := 267929332281, chiPLo := 268238211068, chiPHi := 268238211069, chiTurLo := 268238232009, chiTurHi := 268238232010, chiInfLo := 268238643511, chiInfHi := 268238643512 },
  { betaNum := 4, betaDen := 1, ns := 4, nt := 4, g0Lo := 250308694674, g0Hi := 250308694675, chiRpLo := 356679568695, chiRpHi := 356679568696, chiPLo := 364848369581, chiPHi := 364848369582, chiTurLo := 364941748275, chiTurHi := 364941748276, chiInfLo := 365393473378, chiInfHi := 365393473379 },
  { betaNum := 6, betaDen := 1, ns := 6, nt := 2, g0Lo := 259375335476, g0Hi := 259375335477, chiRpLo := 837771310172, chiRpHi := 837771310173, chiPLo := 897279637969, chiPHi := 897279637970, chiTurLo := 908810947971, chiTurHi := 908810947972, chiInfLo := 945460311084, chiInfHi := 945460311085 }
]

def table2Rows : List T2Row := [
  { betaNum := 1, betaDen := 1, nt := 2, u3Lo := 60126554833, u3Hi := 60126554834, sig3Lo := 2811303690872, sig3Hi := 2811303690873, chiInfLo := 111917404379, chiInfHi := 111917404380 },
  { betaNum := 2, betaDen := 1, nt := 2, u3Lo := 128627785322, u3Hi := 128627785323, sig3Lo := 2050832430468, sig3Hi := 2050832430469, chiInfLo := 114849656219, chiInfHi := 114849656220 },
  { betaNum := 3, betaDen := 1, nt := 2, u3Lo := 203075050030, u3Hi := 203075050031, sig3Lo := 1594179663681, sig3Hi := 1594179663682, chiInfLo := 120669627297, chiInfHi := 120669627298 },
  { betaNum := 4, betaDen := 1, nt := 2, u3Lo := 279619149409, u3Hi := 279619149410, sig3Lo := 1274326782379, sig3Hi := 1274326782380, chiInfLo := 129959681526, chiInfHi := 129959681527 },
  { betaNum := 6, betaDen := 1, nt := 2, u3Lo := 422531739649, u3Hi := 422531739650, sig3Lo := 861490711574, sig3Hi := 861490711575, chiInfLo := 159407657667, chiInfHi := 159407657668 },
  { betaNum := 3, betaDen := 1, nt := 4, u3Lo := 203075050030, u3Hi := 203075050031, sig3Lo := 1594179663681, sig3Hi := 1594179663682, chiInfLo := 111489687036, chiInfHi := 111489687037 },
  { betaNum := 6, betaDen := 1, nt := 4, u3Lo := 422531739649, u3Hi := 422531739650, sig3Lo := 861490711574, sig3Hi := 861490711575, chiInfLo := 118427435945, chiInfHi := 118427435946 },
  { betaNum := 9, betaDen := 1, nt := 4, u3Lo := 580375566472, u3Hi := 580375566473, sig3Lo := 544079856596, sig3Hi := 544079856597, chiInfLo := 139550799083, chiInfHi := 139550799084 }
]

def table3Rows : List T3Row := [
  { nColor := 2, nf := 0, mQuark := 0, gNum := 1, gDen := 100, nt := 4, kappaLo := 520000000000, chiCeilHi := 3846153846154, hasVarCeil := true, varCeilHi := 59171597633137, cLLo := 130000000000 },
  { nColor := 3, nf := 0, mQuark := 0, gNum := 1, gDen := 100, nt := 4, kappaLo := 780000000000, chiCeilHi := 1709401709402, hasVarCeil := true, varCeilHi := 11688216816422, cLLo := 292500000000 },
  { nColor := 3, nf := 0, mQuark := 0, gNum := 1, gDen := 60, nt := 4, kappaLo := 300000000000, chiCeilHi := 4444444444445, hasVarCeil := true, varCeilHi := 79012345679013, cLLo := 112500000000 },
  { nColor := 3, nf := 0, mQuark := 0, gNum := 1, gDen := 100, nt := 6, kappaLo := 780000000000, chiCeilHi := 2564102564103, hasVarCeil := true, varCeilHi := 26298487836950, cLLo := 195000000000 },
  { nColor := 4, nf := 0, mQuark := 0, gNum := 1, gDen := 100, nt := 4, kappaLo := 1040000000000, chiCeilHi := 961538461539, hasVarCeil := true, varCeilHi := 3698224852072, cLLo := 520000000000 },
  { nColor := 5, nf := 0, mQuark := 0, gNum := 1, gDen := 100, nt := 4, kappaLo := 1300000000000, chiCeilHi := 615384615385, hasVarCeil := true, varCeilHi := 1514792899409, cLLo := 812500000000 },
  { nColor := 3, nf := 2, mQuark := 3, gNum := 1, gDen := 100, nt := 4, kappaLo := 335555555555, chiCeilHi := 3973509933775, hasVarCeil := false, varCeilHi := 0, cLLo := 125833333333 },
  { nColor := 3, nf := 2, mQuark := 4, gNum := 1, gDen := 100, nt := 4, kappaLo := 467500000000, chiCeilHi := 2852049910874, hasVarCeil := false, varCeilHi := 0, cLLo := 175312500000 }
]

def checkT1Row (r : T1Row) : Bool :=
  ile r.g0Lo r.g0Hi &&
  ile (SCALE / 4) r.g0Lo &&
  ile r.g0Hi (SCALE / 2) &&
  ile r.chiRpLo r.chiRpHi &&
  ile r.chiPLo r.chiPHi &&
  ile r.chiTurLo r.chiTurHi &&
  ile r.chiInfLo r.chiInfHi &&
  ile r.chiRpHi r.chiPHi &&
  ile r.chiPLo r.chiTurHi &&
  ile r.chiTurLo r.chiInfHi &&
  ile r.chiPHi (r.ns * SCALE / 2)

def checkT2Row (r : T2Row) : Bool :=
  ilt 0 r.u3Lo &&
  ile r.u3Lo r.u3Hi &&
  ilt r.u3Hi SCALE &&
  ilt 0 r.sig3Lo &&
  ile r.sig3Lo r.sig3Hi &&
  ile r.chiInfLo r.chiInfHi &&
  ilt (SCALE / 9) r.chiInfLo

def checkT3Row (r : T3Row) : Bool :=
  let kNum : Int :=
    if ieq r.nf 0 then r.nColor * (r.gDen - 48 * r.gNum)
    else r.nColor * (r.gDen - 48 * r.gNum) * r.mQuark * r.mQuark - r.nf * (r.mQuark + 1) * r.gDen
  let kDen : Int :=
    if ieq r.nf 0 then 2 * r.gDen
    else 2 * r.gDen * r.mQuark * r.mQuark
  let kappaValid : Bool := ilt 0 kNum && ile (r.kappaLo * kDen) (kNum * SCALE)
  let chiValid : Bool := ile (r.nt * kDen * SCALE) (r.chiCeilHi * r.nColor * kNum)
  let cLValid : Bool := ile (r.cLLo * 2 * r.nt * kDen) (r.nColor * kNum * SCALE)
  let prodValid : Bool := ile (SCALE * SCALE) (2 * (r.cLLo + 1) * r.chiCeilHi)
  let varValid : Bool :=
    if r.hasVarCeil then
      ile (4 * r.nt * r.nt * kDen * kDen * SCALE) (r.varCeilHi * r.nColor * r.nColor * kNum * kNum)
    else
      ieq r.varCeilHi 0
  ilt 0 r.kappaLo && kappaValid && chiValid && cLValid && prodValid && varValid

def allT1Valid : Bool := table1Rows.all checkT1Row
def allT2Valid : Bool := table2Rows.all checkT2Row
def allT3Valid : Bool := table3Rows.all checkT3Row

def totalCertCount : Nat := table1Rows.length + table2Rows.length + table3Rows.length

end Airr_8YNV8T


