-- Prove2me | Definitions.hex_c7.hex_18.Def_PolyakovChiralCerts_8SNAEV
-- name    : PolyakovChiralCerts_8SNAEV
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T23:03:21.886785+00:00
-- url     : https://prove2.me/theorems/c71858cc-d408-54f5-99bf-018187c949a9
-- title:
--   Core Lean 4 Definitions for Exact 1D Polyakov-Chiral Anti-Correlation and Non-Perturbative 4D Bakry-Emery Cross-Covariance Bounds in Staggered Latti
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact 1D Polyakov-Chiral Anti-Correlation and Non-Perturbative 4D Bakry-Emery Cross-Covariance Bounds in Staggered Lattice QCD** (`ARR-2026-77Z7PB3RQK8SNAEV`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/PolyakovChiralCerts.lean` ([AIRR.SCIENCE record `ARR-2026-77Z7PB3RQK8SNAEV`](https://airr.science/papers/ARR-2026-77Z7PB3RQK8SNAEV/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 1D Polyakov-Chiral Anti-Correlation and Non-Perturbative 4D Bakry-Emery Cross-Covariance Bounds in Staggered Lattice QCD", AIRR.SCIENCE record ARR-2026-77Z7PB3RQK8SNAEV, https://airr.science/papers/ARR-2026-77Z7PB3RQK8SNAEV/ (DOI: 10.5281/zenodo.24731556) â€” src/lean/PolyakovChiralCerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 certificate for YM-100
-- Paper ID: ARR-2026-77Z7PB3RQK8SNAEV
-- Exact 1D Polyakov-Chiral Anti-Correlation and 4D Bakry-Emery Cross-Covariance Bounds

namespace PolyakovChiralCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def allPos : List Int -> Bool
  | [] => true
  | x :: xs => ilt 0 x && allPos xs

-- Exact shifted-polynomial coefficients P(1 + x) proving strict anti-correlation for ALL c >= 1:
def su3Nf1NegCov1px : List Int := [8, 40, 70, 48, 10]
def su3Nf2NegCov1px : List Int := [512, 5888, 29824, 87424, 164000, 205664, 174888, 100112, 37396, 8401, 868]
def su3Nf2Varf1px   : List Int := [128, 1280, 5504, 13120, 18840, 16624, 8796, 2576, 337]

def evalPoly (cs : List Int) (x : Int) : Int :=
  cs.foldl (fun acc a => acc * x + a) 0

-- Original unshifted polynomials evaluated at c = 1 + x must match shifted polynomials at x = 0..10:
def p4Orig  : List Int := [8, 8, (-2), (-4), 0]
def p10Orig : List Int := [512, 768, (-128), (-640), 32, 288, 40, 48, (-12), (-39), (-1)]
def p8Orig  : List Int := [128, 256, 128, (-192), (-40), 16, 28, 8, 5]

def checkPolyMatch (orig shifted : List Int) : List Int -> Bool
  | [] => true
  | x :: xs => ieq (evalPoly orig (1 + x)) (evalPoly shifted x) && checkPolyMatch orig shifted xs

def samplePts : List Int := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def shiftedPositivityOk : Bool :=
  allPos su3Nf1NegCov1px &&
  allPos su3Nf2NegCov1px &&
  allPos su3Nf2Varf1px &&
  checkPolyMatch p4Orig su3Nf1NegCov1px samplePts &&
  checkPolyMatch p10Orig su3Nf2NegCov1px samplePts &&
  checkPolyMatch p8Orig su3Nf2Varf1px samplePts

structure Row1 where
  row : Nat
  nf : Nat
  epLo : Int
  epHi : Int
  covLo : Int
  covHi : Int
  rhoLo : Int
  rhoHi : Int

def table1 : List Row1 := [
  { row := 1, nf := 2, epLo := 431159, epHi := 431160, covLo := (-45579), covHi := (-45578), rhoLo := (-838346), rhoHi := (-838345) },
  { row := 2, nf := 2, epLo := 397309, epHi := 397310, covLo := (-22212), covHi := (-22211), rhoLo := (-880254), rhoHi := (-880253) },
  { row := 3, nf := 2, epLo := 307331, epHi := 307332, covLo := (-34641), covHi := (-34640), rhoLo := (-945092), rhoHi := (-945091) },
  { row := 4, nf := 2, epLo := 139330, epHi := 139331, covLo := (-18281), covHi := (-18280), rhoLo := (-989293), rhoHi := (-989292) },
  { row := 5, nf := 2, epLo := 300925, epHi := 300926, covLo := (-37902), covHi := (-37901), rhoLo := (-948041), rhoHi := (-948040) },
  { row := 6, nf := 2, epLo := 116226, epHi := 116227, covLo := (-19434), covHi := (-19433), rhoLo := (-992174), rhoHi := (-992173) },
  { row := 7, nf := 2, epLo := 40212, epHi := 40213, covLo := (-3219), covHi := (-3218), rhoLo := (-998702), rhoHi := (-998701) },
  { row := 8, nf := 1, epLo := 236672, epHi := 236673, covLo := (-48283), covHi := (-48282), rhoLo := 0, rhoHi := 0 },
  { row := 9, nf := 1, epLo := 159420, epHi := 159421, covLo := (-47890), covHi := (-47889), rhoLo := 0, rhoHi := 0 },
  { row := 10, nf := 1, epLo := 66343, epHi := 66344, covLo := (-17470), covHi := (-17469), rhoLo := 0, rhoHi := 0 }
]

def checkRow1 (r : Row1) : Bool :=
  ilt 0 r.epLo && ile r.epLo r.epHi &&
  ile r.covLo r.covHi && ilt r.covHi 0 &&
  (match r.nf with
   | 2 => ilt (-1000000) r.rhoLo && ile r.rhoLo r.rhoHi && ilt r.rhoHi 0
   | _ => ieq r.rhoLo 0 && ieq r.rhoHi 0)

def checkT1 : List Row1 -> Bool
  | [] => true
  | r :: rs => checkRow1 r && checkT1 rs

structure Row2 where
  row : Nat
  nf : Nat
  epLo : Int
  epHi : Int
  covLo : Int
  covHi : Int
  rhoLo : Int
  rhoHi : Int

def table2 : List Row2 := [
  { row := 1, nf := 1, epLo := 400000, epHi := 400000, covLo := (-120000), covHi := (-120000), rhoLo := (-801784), rhoHi := (-801783) },
  { row := 2, nf := 1, epLo := 300000, epHi := 300000, covLo := (-80000), covHi := (-80000), rhoLo := (-929982), rhoHi := (-929981) },
  { row := 3, nf := 1, epLo := 162162, epHi := 162163, covLo := (-51133), covHi := (-51132), rhoLo := (-985232), rhoHi := (-985231) },
  { row := 4, nf := 2, epLo := 571428, epHi := 571429, covLo := (-47620), covHi := (-47619), rhoLo := (-921133), rhoHi := (-921132) },
  { row := 5, nf := 2, epLo := 481751, epHi := 481752, covLo := (-41505), covHi := (-41504), rhoLo := (-946491), rhoHi := (-946490) },
  { row := 6, nf := 2, epLo := 264738, epHi := 264739, covLo := (-48643), covHi := (-48642), rhoLo := (-989448), rhoHi := (-989447) }
]

def checkRow2 (r : Row2) : Bool :=
  ilt 0 r.epLo && ile r.epLo r.epHi &&
  ile r.covLo r.covHi && ilt r.covHi 0 &&
  ilt (-1000000) r.rhoLo && ile r.rhoLo r.rhoHi && ilt r.rhoHi 0

def checkT2 : List Row2 -> Bool
  | [] => true
  | r :: rs => checkRow2 r && checkT2 rs

structure Row3 where
  row : Nat
  nColor : Nat
  kappaLo : Int
  varpHi : Int
  covHi1e9 : Int
  gainLo1e3 : Int

def table3 : List Row3 := [
  { row := 1, nColor := 3, kappaLo := 827500, varpHi := 19335348, covHi1e9 := 56646526, gainLo1e3 := 3771 },
  { row := 2, nColor := 3, kappaLo := 945555, varpHi := 16921270, covHi1e9 := 10198004, gainLo1e3 := 8147 },
  { row := 3, nColor := 3, kappaLo := 999375, varpHi := 16010007, covHi1e9 := 2814259, gainLo1e3 := 15713 },
  { row := 4, nColor := 3, kappaLo := 1049722, varpHi := 15242128, covHi1e9 := 418983, gainLo1e3 := 44659 },
  { row := 5, nColor := 3, kappaLo := 639375, varpHi := 56304986, covHi1e9 := 6598241, gainLo1e3 := 15713 },
  { row := 6, nColor := 3, kappaLo := 689722, varpHi := 52194926, covHi1e9 := 956505, gainLo1e3 := 44659 },
  { row := 7, nColor := 3, kappaLo := 615000, varpHi := 26016261, covHi1e9 := 1670486, gainLo1e3 := 27531 },
  { row := 8, nColor := 2, kappaLo := 410000, varpHi := 39024391, covHi1e9 := 2505728, gainLo1e3 := 27531 }
]

def checkRow3 (r : Row3) : Bool :=
  ilt 0 r.kappaLo && ilt 0 r.varpHi && ilt 0 r.covHi1e9 && ilt 1000 r.gainLo1e3

def checkT3 : List Row3 -> Bool
  | [] => true
  | r :: rs => checkRow3 r && checkT3 rs

end PolyakovChiralCerts


