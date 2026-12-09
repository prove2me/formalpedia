-- Prove2me | Definitions.hex_fb.hex_f4.Def_MesonDispersionCerts_8HWV0M
-- name    : MesonDispersionCerts_8HWV0M
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T03:22:29.784855+00:00
-- url     : https://prove2.me/theorems/fbf4167b-5dbe-50e4-94c8-81cffb8aea75
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Lattice QCD Momentum-Projected Meson Correlators and Dispersion Relations: All-Couplin
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Lattice QCD Momentum-Projected Meson Correlators and Dispersion Relations: All-Coupling Momentum-Splitting Ward Sandwiches, Exact 2D Rational Benchmarks and Asymmetric Dispersion Crossover, and 4 arcsinh(m) 4D Bakry-Emery Concentration** (`ARR-2026-0XC8YP5EVA8HWV0M`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/MesonDispersionCerts.lean` ([AIRR.SCIENCE record `ARR-2026-0XC8YP5EVA8HWV0M`](https://airr.science/papers/ARR-2026-0XC8YP5EVA8HWV0M/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice QCD Momentum-Projected Meson Correlators and Dispersion Relations: All-Coupling Momentum-Splitting Ward Sandwiches, Ex", AIRR.SCIENCE record ARR-2026-0XC8YP5EVA8HWV0M, https://airr.science/papers/ARR-2026-0XC8YP5EVA8HWV0M/ (DOI: 10.5281/zenodo.24731472) â€” src/lean/MesonDispersionCerts.lean (definitions)

-- YM-91 (ARR-2026-0XC8YP5EVA8HWV0M): Standalone zero-import true zero-axiom Lean 4.36.0
-- verification of all 24 exported discrete benchmark inequalities (Tables 1-3).
-- Analytic proofs (Theorems 2.1, 3.1, 4.1) are proved in paper/main.tex.

namespace Airr_8HWV0M

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

structure Row2DMom where
  row : Nat
  cpLo : Int
  cpHi : Int
  deltaLo : Int
  deltaHi : Int
  ctHi : Int

structure RowDisp where
  row : Nat
  effLo : Int
  effHi : Int
  thrLo : Int
  thrHi : Int
  chiRatLo : Int
  chiRatHi : Int
  lbChiLo : Int

structure Row4D where
  row : Nat
  kappaLo : Int
  varHi18 : Int
  herbstLo3 : Int
  gainLo3 : Int

def table1 : List Row2DMom := [
  { row := 1, cpLo := 540000, cpHi := 540000, deltaLo := 0, deltaHi := 0, ctHi := 4000000 },
  { row := 2, cpLo := 350000, cpHi := 350000, deltaLo := 190000, deltaHi := 190000, ctHi := 4000000 },
  { row := 3, cpLo := 105000, cpHi := 105000, deltaLo := 435000, deltaHi := 435000, ctHi := 4000000 },
  { row := 4, cpLo := 50000, cpHi := 50000, deltaLo := 490000, deltaHi := 490000, ctHi := 4000000 },
  { row := 5, cpLo := 150000, cpHi := 150000, deltaLo := 30000, deltaHi := 30000, ctHi := 4000000 },
  { row := 6, cpLo := 150000, cpHi := 150000, deltaLo := 30000, deltaHi := 30000, ctHi := 4000000 },
  { row := 7, cpLo := 10000, cpHi := 10000, deltaLo := 10000, deltaHi := 10000, ctHi := 4000000 },
  { row := 8, cpLo := 30000, cpHi := 30000, deltaLo := 30000, deltaHi := 30000, ctHi := 3325500 },
  { row := 9, cpLo := 133439, cpHi := 133440, deltaLo := 24981, deltaHi := 24982, ctHi := 4000000 },
  { row := 10, cpLo := 54855, cpHi := 54856, deltaLo := 3037, deltaHi := 3038, ctHi := 1000000 }
]

def table2 : List RowDisp := [
  { row := 1, effLo := 549306, effHi := 549307, thrLo := 962423, thrHi := 962424, chiRatLo := 1000000, chiRatHi := 1000000, lbChiLo := 1000000 },
  { row := 2, effLo := 804718, effHi := 804719, thrLo := 1362585, thrHi := 1362586, chiRatLo := 700000, chiRatHi := 700000, lbChiLo := -1000000 },
  { row := 3, effLo := 1302595, effHi := 1302596, thrLo := 1443635, thrHi := 1443636, chiRatLo := 522079, chiRatHi := 522080, lbChiLo := -3000000 },
  { row := 4, effLo := 1345621, effHi := 1345622, thrLo := 1973695, thrHi := 1973696, chiRatLo := 847457, chiRatHi := 847458, lbChiLo := 500000 },
  { row := 5, effLo := 1923553, effHi := 1923554, thrLo := 2027589, thrHi := 2027590, chiRatLo := 733293, chiRatHi := 733294, lbChiLo := 0 },
  { row := 6, effLo := 2296295, effHi := 2296296, thrLo := 2964759, thrHi := 2964760, chiRatLo := 946835, chiRatHi := 946836, lbChiLo := 875000 }
]

def table3 : List Row4D := [
  { row := 1, kappaLo := 390000, varHi18 := 80128205128205129, herbstLo3 := 6239, gainLo3 := 1000 },
  { row := 2, kappaLo := 390000, varHi18 := 1636412889559405, herbstLo3 := 305546, gainLo3 := 48965 },
  { row := 3, kappaLo := 695555, varHi18 := 3944306393720665, herbstLo3 := 126764, gainLo3 := 1000 },
  { row := 4, kappaLo := 695555, varHi18 := 628689457744, herbstLo3 := 795305208, gainLo3 := 6273854 },
  { row := 5, kappaLo := 695555, varHi18 := 7134777, herbstLo3 := 70079282865454, gainLo3 := 552828326947 },
  { row := 6, kappaLo := 467500, varHi18 := 4070732018, herbstLo3 := 122828031374, gainLo3 := 256575934 },
  { row := 7, kappaLo := 467500, varHi18 := 4995, herbstLo3 := 100102063841086651, gainLo3 := 209103575871253 },
  { row := 8, kappaLo := 75555, varHi18 := 5787641184522, herbstLo3 := 86390981, gainLo3 := 6273854 }
]

def checkMom (r : Row2DMom) : Bool :=
  ilt 0 r.cpLo && ile r.cpLo r.cpHi && ile 0 r.deltaLo && ile r.deltaLo r.deltaHi &&
  ile (r.cpHi + r.deltaLo) r.ctHi

def checkDisp (r : RowDisp) : Bool :=
  ilt 0 r.effLo && ile r.effLo r.effHi && ilt 0 r.thrLo && ile r.thrLo r.thrHi &&
  ile r.effLo r.thrHi && ile r.lbChiLo r.chiRatLo && ile r.chiRatLo r.chiRatHi &&
  ile r.chiRatHi 1000000

def check4D (r : Row4D) : Bool :=
  ilt 0 r.kappaLo && ilt 0 r.varHi18 && ilt 0 r.herbstLo3 && ile 1000 r.gainLo3

def allCheck {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => f x && allCheck f xs

end Airr_8HWV0M


