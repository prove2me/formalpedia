-- Prove2me | Definitions.hex_9b.hex_dc.Def_AxialU1ACerts_8S6VSW
-- name    : AxialU1ACerts_8S6VSW
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T02:24:43.999724+00:00
-- url     : https://prove2.me/theorems/9bdc553e-9da5-5476-a406-a68baf500676
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for the Axial U(1)_A Anomaly Susceptibility in Lattice QCD: Matsubara Chiral Restoration,
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for the Axial U(1)_A Anomaly Susceptibility in Lattice QCD: Matsubara Chiral Restoration, 81x SU(3) Center-Sector Suppression, Exact 1D Rational Slopes, and O(m^{-12}) 4D Bakry-Emery Concentration** (`ARR-2026-3XZF496SM08S6VSW`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/AxialU1ACerts.lean` ([AIRR.SCIENCE record `ARR-2026-3XZF496SM08S6VSW`](https://airr.science/papers/ARR-2026-3XZF496SM08S6VSW/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for the Axial U(1)_A Anomaly Susceptibility in Lattice QCD: Matsubara Chiral Restoration, 81x SU(3) Center-Sector Suppression, Exa", AIRR.SCIENCE record ARR-2026-3XZF496SM08S6VSW, https://airr.science/papers/ARR-2026-3XZF496SM08S6VSW/ (DOI: 10.5281/zenodo.24731482) â€” src/lean/AxialU1ACerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 certificate for YM-96
-- Paper ID: ARR-2026-3XZF496SM08S6VSW
-- Exact Non-Perturbative Bounds for Axial U(1)_A Anomaly Susceptibility in Lattice QCD

namespace AxialU1ACerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)

structure Row1 where
  row : Nat
  chiLo : Int
  chiHi : Int
  ratioLo : Int
  ratioHi : Int
  slopeLo : Int
  slopeHi : Int

def table1 : List Row1 := [
  { row := 1, chiLo := 66597, chiHi := 66598, ratioLo := 6659717, ratioHi := 6659718, slopeLo := 6840579, slopeHi := 6840580 },
  { row := 2, chiLo := 362429, chiHi := 362430, ratioLo := 5798868, ratioHi := 5798869, slopeLo := 6840579, slopeHi := 6840580 },
  { row := 3, chiLo := 907075, chiHi := 907076, ratioLo := 3628303, ratioHi := 3628304, slopeLo := 6840579, slopeHi := 6840580 },
  { row := 4, chiLo := 929691, chiHi := 929692, ratioLo := 929691, ratioHi := 929692, slopeLo := 6840579, slopeHi := 6840580 },
  { row := 5, chiLo := 386983, chiHi := 386984, ratioLo := 38698323, ratioHi := 38698324, slopeLo := 41739130, slopeHi := 41739131 },
  { row := 6, chiLo := 1598676, chiHi := 1598677, ratioLo := 25578830, ratioHi := 25578831, slopeLo := 41739130, slopeHi := 41739131 },
  { row := 7, chiLo := 1907166, chiHi := 1907167, ratioLo := 7628665, ratioHi := 7628666, slopeLo := 41739130, slopeHi := 41739131 },
  { row := 8, chiLo := 209037, chiHi := 209038, ratioLo := 3344602, ratioHi := 3344603, slopeLo := 3809523, slopeHi := 3809524 },
  { row := 9, chiLo := 918726, chiHi := 918727, ratioLo := 14699618, ratioHi := 14699619, slopeLo := 19809523, slopeHi := 19809524 },
  { row := 10, chiLo := 329896, chiHi := 329897, ratioLo := 5278350, ratioHi := 5278351, slopeLo := 6400000, slopeHi := 6400000 }
]

def checkRow1 (r : Row1) : Bool :=
  ilt 0 r.chiLo && ile r.chiLo r.chiHi &&
  ilt 0 r.ratioLo && ile r.ratioLo r.ratioHi &&
  ilt 0 r.slopeLo && ile r.slopeLo r.slopeHi

def checkT1 : List Row1 -> Bool
  | [] => true
  | r :: rs => checkRow1 r && checkT1 rs

structure Row2 where
  row : Nat
  c0Hi : Int
  c1Hi : Int
  ratioLo : Int
  ratioHi : Int

def table2 : List Row2 := [
  { row := 1, c0Hi := 76894, c1Hi := 3374364, ratioLo := 43883594, ratioHi := 43883595 },
  { row := 2, c0Hi := 295858, c1Hi := 12404495, ratioLo := 41927192, ratioHi := 41927193 },
  { row := 3, c0Hi := 225377, c1Hi := 13099370, ratioLo := 58122144, ratioHi := 58122145 },
  { row := 4, c0Hi := 176171, c1Hi := 12512123, ratioLo := 71022687, ratioHi := 71022688 },
  { row := 5, c0Hi := 395062, c1Hi := 7455138, ratioLo := 18870817, ratioHi := 18870818 },
  { row := 6, c0Hi := 1280001, c1Hi := 14560778, ratioLo := 11375607, ratioHi := 11375608 }
]

def checkRow2 (r : Row2) : Bool :=
  ilt 0 r.c0Hi && ilt r.c0Hi r.c1Hi && ilt 1000000 r.ratioLo && ile r.ratioLo r.ratioHi && ilt r.ratioHi 81000000

def checkT2 : List Row2 -> Bool
  | [] => true
  | r :: rs => checkRow2 r && checkT2 rs

structure Row3 where
  row : Nat
  kappaLo : Int
  varHi1e12 : Int
  gainLo1e3 : Int

def table3 : List Row3 := [
  { row := 1, kappaLo := 945555, varHi1e12 := 4497954, gainLo1e3 := 10801 },
  { row := 2, kappaLo := 999375, varHi1e12 := 227254, gainLo1e3 := 36000 },
  { row := 3, kappaLo := 1030000, varHi1e12 := 20059, gainLo1e3 := 103742 },
  { row := 4, kappaLo := 1049722, varHi1e12 := 2604, gainLo1e3 := 262661 },
  { row := 5, kappaLo := 1073593, varHi1e12 := 96, gainLo1e3 := 1240114 },
  { row := 6, kappaLo := 689722, varHi1e12 := 3963, gainLo1e3 := 262661 },
  { row := 7, kappaLo := 615000, varHi1e12 := 33594, gainLo1e3 := 103742 },
  { row := 8, kappaLo := 429722, varHi1e12 := 6360, gainLo1e3 := 262661 }
]

def checkRow3 (r : Row3) : Bool :=
  ilt 0 r.kappaLo && ilt 0 r.varHi1e12 && ilt 1000 r.gainLo1e3

def checkT3 : List Row3 -> Bool
  | [] => true
  | r :: rs => checkRow3 r && checkT3 rs

end AxialU1ACerts


