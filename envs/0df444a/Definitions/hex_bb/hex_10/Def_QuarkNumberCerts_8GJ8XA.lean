-- Prove2me | Definitions.hex_bb.hex_10.Def_QuarkNumberCerts_8GJ8XA
-- name    : QuarkNumberCerts_8GJ8XA
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T09:51:51.188056+00:00
-- url     : https://prove2.me/theorems/bb10189c-2189-5278-8529-d219a31a2da6
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Finite-Temperature Lattice QCD Quark-Number Susceptibilities and Baryon-Number Fluctua
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Finite-Temperature Lattice QCD Quark-Number Susceptibilities and Baryon-Number Fluctuations: SU(2) Pseudoreality, Exact 2D and 1D SU(2)/SU(3) Confinement Cancellation, and O(m^-8) 4D Bakry-Emery Concentration** (`ARR-2026-14G2EYY2E18GJ8XA`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QuarkNumberCerts.lean` ([AIRR.SCIENCE record `ARR-2026-14G2EYY2E18GJ8XA`](https://airr.science/papers/ARR-2026-14G2EYY2E18GJ8XA/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Finite-Temperature Lattice QCD Quark-Number Susceptibilities and Baryon-Number Fluctuations: SU(2) Pseudoreality, Exact 2D and", AIRR.SCIENCE record ARR-2026-14G2EYY2E18GJ8XA, https://airr.science/papers/ARR-2026-14G2EYY2E18GJ8XA/ (DOI: 10.5281/zenodo.24731255) â€” src/lean/QuarkNumberCerts.lean (definitions)

-- YM-90 (ARR-2026-14G2EYY2E18GJ8XA): Standalone zero-import zero-axiom Lean 4.36.0
-- verification of all 24 exported discrete benchmark inequalities (Tables 1-3).
-- Analytic proofs (Theorems 2.1, 3.1, 4.1) are proved in paper/main.tex.

namespace Airr_8GJ8XA

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)

structure Row2D where
  row : Nat
  chiLo : Int
  chiHi : Int
  envLo : Int
  envHi : Int

structure Row1D where
  row : Nat
  nColor : Nat
  connLo : Int
  connHi : Int
  discLo : Int
  discHi : Int
  fullLo : Int
  fullHi : Int
  ratioLo : Int
  ratioHi : Int

structure Row4D where
  row : Nat
  nColor : Nat
  kappaLo : Int
  discUbHi : Int
  varChiHi : Int
  herbstLo : Int
  gainLo : Int

def table1 : List Row2D := [
  { row := 1, chiLo := 1111111, chiHi := 1111112, envLo := 222222, envHi := 2000000 },
  { row := 2, chiLo := 880000, chiHi := 880000, envLo := 222222, envHi := 2000000 },
  { row := 3, chiLo := 805555, chiHi := 805556, envLo := 222222, envHi := 2000000 },
  { row := 4, chiLo := 773333, chiHi := 773334, envLo := 222222, envHi := 2000000 },
  { row := 5, chiLo := 1071428, chiHi := 1071429, envLo := 60000, envHi := 3000000 },
  { row := 6, chiLo := 787898, chiHi := 787899, envLo := 13840, envHi := 4000000 },
  { row := 7, chiLo := 526077, chiHi := 526078, envLo := 163265, envHi := 888889 },
  { row := 8, chiLo := 444444, chiHi := 444445, envLo := 163265, envHi := 888889 },
  { row := 9, chiLo := 212830, chiHi := 212831, envLo := 37037, envHi := 600000 },
  { row := 10, chiLo := 139917, chiHi := 139918, envLo := 80000, envHi := 222223 }
]

def table2 : List Row1D := [
  { row := 1, nColor := 2, connLo := 883945, connHi := 883946, discLo := 0, discHi := 0, fullLo := 883945, fullHi := 883946, ratioLo := 1000000, ratioHi := 1000000 },
  { row := 2, nColor := 2, connLo := 218626, connHi := 218627, discLo := 0, discHi := 0, fullLo := 218626, fullHi := 218627, ratioLo := 1000000, ratioHi := 1000000 },
  { row := 3, nColor := 2, connLo := 41331, connHi := 41332, discLo := 0, discHi := 0, fullLo := 41331, fullHi := 41332, ratioLo := 1000000, ratioHi := 1000000 },
  { row := 4, nColor := 3, connLo := 383508, connHi := 383509, discLo := 106701, discHi := 106702, fullLo := 276806, fullHi := 276807, ratioLo := 721774, ratioHi := 721775 },
  { row := 5, nColor := 3, connLo := 63633, connHi := 63634, discLo := 38934, discHi := 38935, fullLo := 24699, fullHi := 24700, ratioLo := 388147, ratioHi := 388148 },
  { row := 6, nColor := 3, connLo := 10614, connHi := 10615, discLo := 8171, discHi := 8172, fullLo := 2443, fullHi := 2444, ratioLo := 230175, ratioHi := 230176 }
]

def table3 : List Row4D := [
  { row := 1, nColor := 3, kappaLo := 695555, discUbHi := 247185, varChiHi := 154815, herbstLo := 3229681, gainLo := 1041187 },
  { row := 2, nColor := 3, kappaLo := 900000, discUbHi := 9206, varChiHi := 11695, herbstLo := 42753949, gainLo := 5117934 },
  { row := 3, nColor := 3, kappaLo := 999375, discUbHi := 333, varChiHi := 391, herbstLo := 1279200000, gainLo := 38235294 },
  { row := 4, nColor := 3, kappaLo := 670000, discUbHi := 97, varChiHi := 112, herbstLo := 4482337615, gainLo := 114400735 },
  { row := 5, nColor := 3, kappaLo := 689722, discUbHi := 24, varChiHi := 28, herbstLo := 18383829090, gainLo := 294117647 },
  { row := 6, nColor := 3, kappaLo := 858750, discUbHi := 1547, varChiHi := 455, herbstLo := 1099200000, gainLo := 38235294 },
  { row := 7, nColor := 2, kappaLo := 280000, discUbHi := 0, varChiHi := 37591, herbstLo := 13301228, gainLo := 5117934 },
  { row := 8, nColor := 2, kappaLo := 410000, discUbHi := 0, varChiHi := 183, herbstLo := 2742923018, gainLo := 114400735 }
]

def ieq (a b : Int) : Bool := ile a b && ile b a

def check2D (r : Row2D) : Bool :=
  ilt 0 r.chiLo && ile r.chiLo r.chiHi && ile r.envLo r.chiLo && ile r.chiHi r.envHi

def check1D (r : Row1D) : Bool :=
  let basic := ilt 0 r.fullLo && ile r.fullLo r.fullHi && ile r.connLo r.connHi &&
               ile 0 r.discLo && ile r.discLo r.discHi && ile r.fullLo r.connHi &&
               ilt 0 r.ratioLo && ile r.ratioLo r.ratioHi && ile r.ratioHi 1000000
  match r.nColor with
  | 2 => basic && ieq r.discLo 0 && ieq r.discHi 0 && ieq r.ratioLo 1000000
  | _ => basic && ilt 0 r.discLo && ilt r.ratioHi 1000000

def check4D (r : Row4D) : Bool :=
  let basic := ilt 0 r.kappaLo && ile 0 r.discUbHi && ilt 0 r.varChiHi &&
               ilt 0 r.herbstLo && ile 1000000 r.gainLo
  match r.nColor with
  | 2 => basic && ieq r.discUbHi 0
  | _ => basic && ilt 0 r.discUbHi

def allCheck {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => f x && allCheck f xs

end Airr_8GJ8XA


