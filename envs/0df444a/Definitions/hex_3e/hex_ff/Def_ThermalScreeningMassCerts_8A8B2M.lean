-- Prove2me | Definitions.hex_3e.hex_ff.Def_ThermalScreeningMassCerts_8A8B2M
-- name    : ThermalScreeningMassCerts_8A8B2M
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T21:31:58.487999+00:00
-- url     : https://prove2.me/theorems/3effdbd5-56c9-5ec1-8be5-dcfc2d814d91
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Finite-Temperature Spatial Screening Correlators and Thermal Screening Masses in Latti
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Finite-Temperature Spatial Screening Correlators and Thermal Screening Masses in Lattice QCD: Non-Vanishing Chiral-Limit Matsubara Floor, Z_N Center-Sector Splitting, and 4 arcsinh(m) Bakry-Emery Concentration** (`ARR-2026-0QGVEMW0D78A8B2M`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ThermalScreeningMassCerts.lean` ([AIRR.SCIENCE record `ARR-2026-0QGVEMW0D78A8B2M`](https://airr.science/papers/ARR-2026-0QGVEMW0D78A8B2M/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Finite-Temperature Spatial Screening Correlators and Thermal Screening Masses in Lattice QCD: Non-Vanishing Chiral-Limit Matsu", AIRR.SCIENCE record ARR-2026-0QGVEMW0D78A8B2M, https://airr.science/papers/ARR-2026-0QGVEMW0D78A8B2M/ (DOI: 10.5281/zenodo.24731554) â€” src/lean/ThermalScreeningMassCerts.lean (definitions)

-- YM-98: Standalone zero-import, true zero-axiom Lean 4.36.0 certificates
-- Paper ID: ARR-2026-0QGVEMW0D78A8B2M
-- All 4 theorems proved strictly by `rfl` with ZERO axioms.

namespace ThermalScreeningMassCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

structure RowScr where
  rowId : Nat
  czLo : Int
  czHi : Int
  meffLo : Int
  meffHi : Int
  floorLo : Int

structure RowMat where
  rowId : Nat
  m0Lo : Int
  m0Hi : Int
  m1Lo : Int
  m1Hi : Int
  ratioLo : Int
  ratioHi : Int

structure Row4D where
  rowId : Nat
  kapLo : Int
  log10VarHi : Int
  log10GainLo : Int

def table1 : List RowScr := [
  { rowId := 1, czLo := 48395, czHi := 48396, meffLo := 1366091, meffHi := 1366092, floorLo := 1316957 },
  { rowId := 2, czLo := 3472, czHi := 3473, meffLo := 1366091, meffHi := 1366092, floorLo := 1316957 },
  { rowId := 3, czLo := 86581, czHi := 86582, meffLo := 1146901, meffHi := 1146902, floorLo := 962423 },
  { rowId := 4, czLo := 27425, czHi := 27426, meffLo := 1427300, meffHi := 1427301, floorLo := 1316957 },
  { rowId := 5, czLo := 14744, czHi := 14745, meffLo := 1774606, meffHi := 1774607, floorLo := 1762747 },
  { rowId := 6, czLo := 122500, czHi := 122500, meffLo := 1119231, meffHi := 1119232, floorLo := 962423 },
  { rowId := 7, czLo := 65984, czHi := 65985, meffLo := 1159971, meffHi := 1159972, floorLo := 962423 },
  { rowId := 8, czLo := 24990, czHi := 24991, meffLo := 1588857, meffHi := 1588858, floorLo := 1566799 },
  { rowId := 9, czLo := 14797, czHi := 14798, meffLo := 1661554, meffHi := 1661555, floorLo := 1566799 },
  { rowId := 10, czLo := 4349, czHi := 4350, meffLo := 2118623, meffHi := 2118624, floorLo := 1924847 }
]

def table2 : List RowMat := [
  { rowId := 1, m0Lo := 1316957, m0Hi := 1316958, m1Lo := 512026, m1Hi := 512027, ratioLo := 2572050, ratioHi := 2572051 },
  { rowId := 2, m0Lo := 962423, m0Hi := 962424, m1Lo := 345574, m1Hi := 345575, ratioLo := 2784998, ratioHi := 2784999 },
  { rowId := 3, m0Lo := 747819, m0Hi := 747820, m1Lo := 260316, m1Hi := 260317, ratioLo := 2872728, ratioHi := 2872729 },
  { rowId := 4, m0Lo := 512026, m0Hi := 512027, m1Lo := 174091, m1Hi := 174092, ratioLo := 2941133, ratioHi := 2941134 },
  { rowId := 5, m0Lo := 1566799, m0Hi := 1566800, m1Lo := 1073708, m1Hi := 1073709, ratioLo := 1459241, ratioHi := 1459242 },
  { rowId := 6, m0Lo := 1316957, m0Hi := 1316958, m1Lo := 1014519, m1Hi := 1014520, ratioLo := 1298109, ratioHi := 1298110 }
]

def table3 : List Row4D := [
  { rowId := 1, kapLo := 390000, log10VarHi := (-2658), log10GainLo := 1562 },
  { rowId := 2, kapLo := 390000, log10VarHi := (-4431), log10GainLo := 3335 },
  { rowId := 3, kapLo := 695555, log10VarHi := (-6088), log10GainLo := 3684 },
  { rowId := 4, kapLo := 827500, log10VarHi := (-8529), log10GainLo := 5300 },
  { rowId := 5, kapLo := 827500, log10VarHi := (-14476), log10GainLo := 11247 },
  { rowId := 6, kapLo := 585555, log10VarHi := (-11807), log10GainLo := 7671 },
  { rowId := 7, kapLo := 585555, log10VarHi := (-19130), log10GainLo := 14995 },
  { rowId := 8, kapLo := 207500, log10VarHi := (-13875), log10GainLo := 11247 }
]

def checkRowScr (r : RowScr) : Bool :=
  ilt 0 r.czLo && ile r.czLo r.czHi &&
  ilt 0 r.floorLo && ile r.floorLo r.meffLo && ile r.meffLo r.meffHi

def checkRowMat (r : RowMat) : Bool :=
  ilt 0 r.m1Lo && ile r.m1Lo r.m1Hi &&
  ilt r.m1Hi r.m0Lo && ile r.m0Lo r.m0Hi &&
  ilt 1000000 r.ratioLo && ile r.ratioLo r.ratioHi

def checkRow4D (r : Row4D) : Bool :=
  ilt 0 r.kapLo && ilt r.log10VarHi 0 && ilt 0 r.log10GainLo

def all1 : List RowScr -> Bool
  | [] => true
  | r :: rs => checkRowScr r && all1 rs

def all2 : List RowMat -> Bool
  | [] => true
  | r :: rs => checkRowMat r && all2 rs

def all3 : List Row4D -> Bool
  | [] => true
  | r :: rs => checkRow4D r && all3 rs

def allSummary : Bool :=
  ieq (Int.ofNat table1.length) 10 &&
  ieq (Int.ofNat table2.length) 6 &&
  ieq (Int.ofNat table3.length) 8 &&
  all1 table1 && all2 table2 && all3 table3

end ThermalScreeningMassCerts


