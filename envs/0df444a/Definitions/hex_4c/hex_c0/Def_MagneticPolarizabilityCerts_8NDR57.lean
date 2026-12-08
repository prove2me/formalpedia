-- Prove2me | Definitions.hex_4c.hex_c0.Def_MagneticPolarizabilityCerts_8NDR57
-- name    : MagneticPolarizabilityCerts_8NDR57
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T06:37:00.856329+00:00
-- url     : https://prove2.me/theorems/4cc01675-30b2-5023-a62e-c5a0d188047e
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Lattice QCD in External Magnetic Fields: All-Coupling Charged-Pion Diamagnetic Inequal
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Lattice QCD in External Magnetic Fields: All-Coupling Charged-Pion Diamagnetic Inequalities, Exact Rational-Flux Staggered Harper-Hofstadter Magnetic Catalysis, and Uniform-in-B 4D Bakry-Emery Concentration** (`ARR-2026-5PAKWHSRQA8NDR57`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/MagneticPolarizabilityCerts.lean` ([AIRR.SCIENCE record `ARR-2026-5PAKWHSRQA8NDR57`](https://airr.science/papers/ARR-2026-5PAKWHSRQA8NDR57/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice QCD in External Magnetic Fields: All-Coupling Charged-Pion Diamagnetic Inequalities, Exact Rational-Flux Staggered Har", AIRR.SCIENCE record ARR-2026-5PAKWHSRQA8NDR57, https://airr.science/papers/ARR-2026-5PAKWHSRQA8NDR57/ (DOI: 10.5281/zenodo.24731217) â€” src/lean/MagneticPolarizabilityCerts.lean (definitions)

-- YM-93 (ARR-2026-5PAKWHSRQA8NDR57): Standalone zero-import true zero-axiom Lean 4.36.0
-- verification of all 24 exported discrete benchmark inequalities (Tables 1-3).
-- Analytic proofs (Theorems 2.1, 3.1, 4.1) are proved in paper/main.tex.

namespace Airr_8NDR57

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

structure RowHH where
  row : Nat
  sigLo : Int
  sigHi : Int
  dsigLo : Int
  dsigHi : Int
  dfLo : Int
  dfHi : Int

structure Row4DB where
  row : Nat
  kappaLo : Int
  varDsigHi : Int
  varCpHi18 : Int
  herbstLo3 : Int
  gainLo3 : Int

def table1 : List RowHH := [
  { row := 1, sigLo := 2060606, sigHi := 2060607, dsigLo := 912655, dsigHi := 912656, dfLo := 271239, dfHi := 271240 },
  { row := 2, sigLo := 1111111, sigHi := 1111112, dsigLo := 355555, dsigHi := 355556, dfLo := 127706, dfHi := 127707 },
  { row := 3, sigLo := 666666, sigHi := 666667, dsigLo := 83333, dsigHi := 83334, dfLo := 35960, dfHi := 35961 },
  { row := 4, sigLo := 416666, sigHi := 416667, dsigLo := 8333, dsigHi := 8334, dfLo := 5102, dfHi := 5103 },
  { row := 5, sigLo := 857142, sigHi := 857143, dsigLo := 285714, dsigHi := 285715, dfLo := 91853, dfHi := 91854 },
  { row := 6, sigLo := 918918, sigHi := 918919, dsigLo := 347490, dsigHi := 347491, dfLo := 138670, dfHi := 138671 },
  { row := 7, sigLo := 600000, sigHi := 600000, dsigLo := 57142, dsigHi := 57143, dfLo := 22548, dfHi := 22549 },
  { row := 8, sigLo := 636363, sigHi := 636364, dsigLo := 93506, dsigHi := 93507, dfLo := 43854, dfHi := 43855 },
  { row := 9, sigLo := 409090, sigHi := 409091, dsigLo := 4784, dsigHi := 4785, dfLo := 2805, dfHi := 2806 },
  { row := 10, sigLo := 415254, sigHi := 415255, dsigLo := 10948, dsigHi := 10949, dfLo := 6989, dfHi := 6990 }
]

def table2 : List RowHH := [
  { row := 1, sigLo := 424242, sigHi := 424243, dsigLo := 69264, dsigHi := 69265, dfLo := 49414, dfHi := 49415 },
  { row := 2, sigLo := 492307, sigHi := 492308, dsigLo := 98005, dsigHi := 98006, dfLo := 58151, dfHi := 58152 },
  { row := 3, sigLo := 476190, sigHi := 476191, dsigLo := 38095, dsigHi := 38096, dfLo := 21794, dfHi := 21795 },
  { row := 4, sigLo := 370370, sigHi := 370371, dsigLo := 49382, dsigHi := 49383, dfLo := 31964, dfHi := 31965 },
  { row := 5, sigLo := 418181, sigHi := 418182, dsigLo := 72727, dsigHi := 72728, dfLo := 38671, dfHi := 38672 },
  { row := 6, sigLo := 444444, sigHi := 444445, dsigLo := 24691, dsigHi := 24692, dfLo := 13087, dfHi := 13088 }
]

def table3 : List Row4DB := [
  { row := 1, kappaLo := 390000, varDsigHi := 320513, varCpHi18 := 80128205128205129, herbstLo3 := 6239, gainLo3 := 1000 },
  { row := 2, kappaLo := 390000, varDsigHi := 320513, varCpHi18 := 1636412889559405, herbstLo3 := 305546, gainLo3 := 48965 },
  { row := 3, kappaLo := 695555, varDsigHi := 35499, varCpHi18 := 3944306393720665, herbstLo3 := 126764, gainLo3 := 1000 },
  { row := 4, kappaLo := 695555, varDsigHi := 35499, varCpHi18 := 628689457744, herbstLo3 := 795305208, gainLo3 := 6273854 },
  { row := 5, kappaLo := 695555, varDsigHi := 35499, varCpHi18 := 7134777, herbstLo3 := 70079282865454, gainLo3 := 552828326947 },
  { row := 6, kappaLo := 467500, varDsigHi := 16712, varCpHi18 := 4070732018, herbstLo3 := 122828031374, gainLo3 := 256575934 },
  { row := 7, kappaLo := 467500, varDsigHi := 16712, varCpHi18 := 4995, herbstLo3 := 100102063841086651, gainLo3 := 209103575871253 },
  { row := 8, kappaLo := 75555, varDsigHi := 326798, varCpHi18 := 5787641184522, herbstLo3 := 86390981, gainLo3 := 6273854 }
]

def checkHH (r : RowHH) : Bool :=
  ilt 0 r.sigLo && ile r.sigLo r.sigHi && ilt 0 r.dsigLo && ile r.dsigLo r.dsigHi &&
  ilt r.dsigHi r.sigLo && ilt 0 r.dfLo && ile r.dfLo r.dfHi

def check4DB (r : Row4DB) : Bool :=
  ilt 0 r.kappaLo && ilt 0 r.varDsigHi && ilt 0 r.varCpHi18 && ilt 0 r.herbstLo3 && ile 1000 r.gainLo3

def allCheck {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => f x && allCheck f xs

end Airr_8NDR57


