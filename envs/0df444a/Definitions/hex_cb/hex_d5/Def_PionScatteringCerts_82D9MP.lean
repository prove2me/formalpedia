-- Prove2me | Definitions.hex_cb.hex_d5.Def_PionScatteringCerts_82D9MP
-- name    : PionScatteringCerts_82D9MP
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T08:41:49.855604+00:00
-- url     : https://prove2.me/theorems/cbd59383-28b7-53be-ae34-75704f918103
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Lattice QCD I = 2 Two-Pion Four-Point Correlators: All-Coupling Direct-Crossed Wick Po
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Lattice QCD I = 2 Two-Pion Four-Point Correlators: All-Coupling Direct-Crossed Wick Positivity, Exact 1D SU(N) Repulsive Scattering Solutions, and 4D Bakry-Emery Concentration** (`ARR-2026-6PJB7KCG9N82D9MP`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/PionScatteringCerts.lean` ([AIRR.SCIENCE record `ARR-2026-6PJB7KCG9N82D9MP`](https://airr.science/papers/ARR-2026-6PJB7KCG9N82D9MP/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice QCD I = 2 Two-Pion Four-Point Correlators: All-Coupling Direct-Crossed Wick Positivity, Exact 1D SU(N) Repulsive Scatt", AIRR.SCIENCE record ARR-2026-6PJB7KCG9N82D9MP, https://airr.science/papers/ARR-2026-6PJB7KCG9N82D9MP/ (DOI: 10.5281/zenodo.24731250) â€” src/lean/PionScatteringCerts.lean (definitions)

/-!
Standalone zero-import, zero-axiom Lean 4.36.0 verification of all 24 certified
benchmark rows for YM-80 (ARR-2026-6PJB7KCG9N82D9MP): I = 2 Two-Pion Scattering Bounds.
All theorems are proved strictly by `rfl` with zero axioms.
-/

namespace PionScatteringCerts

def scale : Int := 1000000000000
def scale24 : Int := 1000000000000000000000000
def scale6 : Int := 1000000

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

structure T1Row where
  mNum : Int
  mDen : Int
  nt : Int
  t : Int
  d : Int
  ci2Lo : Int
  ci2Hi : Int
  ccrLo : Int
  ccrHi : Int
  cdirLo : Int
  cdirHi : Int
  ratLo : Int
  ratHi : Int
  ctLo : Int
  ctHi : Int

structure T2Row where
  nColor : Int
  mNum : Int
  mDen : Int
  nt : Int
  t : Int
  ci2Lo : Int
  ci2Hi : Int
  ccrLo : Int
  ccrHi : Int
  ratLo : Int
  ratHi : Int

structure T3Row where
  nColor : Int
  nf : Int
  gammaNum : Int
  gammaDen : Int
  mNum : Int
  mDen : Int
  d : Int
  kappaNum : Int
  kappaDen : Int
  kappaLo : Int
  kappaHi : Int
  phiLo : Int
  phiHi : Int
  vv24Lo : Int
  vv24Hi : Int
  ch6Lo : Int
  ch6Hi : Int
  gainFloor : Int
  gainCeil : Int

def table1 : List T1Row := [
  { mNum := 1, mDen := 5, nt := 4, t := 1, d := 1, ci2Lo := 8075560720542, ci2Hi := 8075560720543, ccrLo := 4302429422969, ccrHi := 4302429422970, cdirLo := 12377990143512, cdirHi := 12377990143513, ratLo := 652412922204, ratHi := 652412922205, ctLo := 3749999999999999, ctHi := 3750000000000001 },
  { mNum := 1, mDen := 5, nt := 4, t := 2, d := 2, ci2Lo := 353967236768, ci2Hi := 353967236769, ccrLo := 612224540680, ccrHi := 612224540681, cdirLo := 966191777448, cdirHi := 966191777449, ratLo := 366352979843, ratHi := 366352979844, ctLo := 3749999999999999, ctHi := 3750000000000001 },
  { mNum := 1, mDen := 2, nt := 4, t := 1, d := 1, ci2Lo := 874548252667, ci2Hi := 874548252668, ccrLo := 453711994867, ccrHi := 453711994868, cdirLo := 1328260247534, cdirHi := 1328260247535, ratLo := 658416341443, ratHi := 658416341444, ctLo := 96000000000000, ctHi := 96000000000000 },
  { mNum := 1, mDen := 2, nt := 4, t := 2, d := 2, ci2Lo := 198094447614, ci2Hi := 198094447615, ccrLo := 205183736108, ccrHi := 205183736109, cdirLo := 403278183722, cdirHi := 403278183723, ratLo := 491210423995, ratHi := 491210423996, ctLo := 96000000000000, ctHi := 96000000000000 },
  { mNum := 1, mDen := 1, nt := 4, t := 1, d := 1, ci2Lo := 46988001894, ci2Hi := 46988001895, ccrLo := 24556732284, ccrHi := 24556732285, cdirLo := 71544734179, cdirHi := 71544734180, ratLo := 656763945439, ratHi := 656763945440, ctLo := 6000000000000, ctHi := 6000000000000 },
  { mNum := 1, mDen := 1, nt := 4, t := 2, d := 2, ci2Lo := 4163186584, ci2Hi := 4163186585, ccrLo := 3854448658, ccrHi := 3854448659, cdirLo := 8017635243, cdirHi := 8017635244, ratLo := 519253677458, ratHi := 519253677459, ctLo := 2003096181406, ctHi := 2003096181407 },
  { mNum := 1, mDen := 2, nt := 6, t := 1, d := 1, ci2Lo := 596555383724, ci2Hi := 596555383725, ccrLo := 302987732470, ccrHi := 302987732471, cdirLo := 899543116194, cdirHi := 899543116195, ratLo := 663175975652, ratHi := 663175975653, ctLo := 96000000000000, ctHi := 96000000000000 },
  { mNum := 1, mDen := 2, nt := 6, t := 2, d := 2, ci2Lo := 92960609508, ci2Hi := 92960609509, ccrLo := 64624739590, ccrHi := 64624739591, cdirLo := 157585349098, cdirHi := 157585349099, ratLo := 589906422394, ratHi := 589906422395, ctLo := 96000000000000, ctHi := 96000000000000 },
  { mNum := 1, mDen := 2, nt := 6, t := 3, d := 3, ci2Lo := 48129950488, ci2Hi := 48129950489, ccrLo := 34397018362, ccrHi := 34397018363, cdirLo := 82526968851, cdirHi := 82526968852, ratLo := 583202693110, ratHi := 583202693111, ctLo := 66353696174685, ctHi := 66353696174686 },
  { mNum := 1, mDen := 1, nt := 6, t := 3, d := 3, ci2Lo := 129875799, ci2Hi := 129875800, ccrLo := 114168598, ccrHi := 114168599, cdirLo := 244044397, cdirHi := 244044398, ratLo := 532181029769, ratHi := 532181029770, ctLo := 254010571369, ctHi := 254010571370 }
]

def table2 : List T2Row := [
  { nColor := 2, mNum := 1, mDen := 10, nt := 4, t := 1, ci2Lo := 3340611015052, ci2Hi := 3340611015053, ccrLo := 3340611015052, ccrHi := 3340611015053, ratLo := 500000000000, ratHi := 500000000000 },
  { nColor := 2, mNum := 1, mDen := 2, nt := 4, t := 1, ci2Lo := 344086021505, ci2Hi := 344086021506, ccrLo := 344086021505, ccrHi := 344086021506, ratLo := 500000000000, ratHi := 500000000000 },
  { nColor := 2, mNum := 1, mDen := 1, nt := 6, t := 3, ci2Lo := 65053815, ci2Hi := 65053816, ccrLo := 65053815, ccrHi := 65053816, ratLo := 500000000000, ratHi := 500000000000 },
  { nColor := 3, mNum := 1, mDen := 10, nt := 4, t := 1, ci2Lo := 13352694169558, ci2Hi := 13352694169559, ccrLo := 7836738594507, ccrHi := 7836738594508, ratLo := 630158169793, ratHi := 630158169794 },
  { nColor := 3, mNum := 1, mDen := 2, nt := 8, t := 1, ci2Lo := 565116637552, ci2Hi := 565116637553, ccrLo := 283372721225, ccrHi := 283372721226, ratLo := 666026782429, ratHi := 666026782430 },
  { nColor := 3, mNum := 2, mDen := 1, nt := 6, t := 3, ci2Lo := 23977, ci2Hi := 23978, ccrLo := 21562, ccrHi := 21563, ratLo := 526518985277, ratHi := 526518985278 }
]

def table3 : List T3Row := [
  { nColor := 3, nf := 0, gammaNum := 1, gammaDen := 100, mNum := 3, mDen := 1, d := 0, kappaNum := 39, kappaDen := 50, kappaLo := 780000000000, kappaHi := 780000000000, phiLo := 333333333333, phiHi := 333333333334, vv24Lo := 2084318499499112210589, vv24Hi := 2084318499499112210590, ch6Lo := 239886562, ch6Hi := 239886563, gainFloor := 0, gainCeil := 2 },
  { nColor := 3, nf := 0, gammaNum := 1, gammaDen := 100, mNum := 3, mDen := 1, d := 2, kappaNum := 39, kappaDen := 50, kappaLo := 780000000000, kappaHi := 780000000000, phiLo := 55492193753, phiHi := 55492193754, vv24Lo := 44369340684551960, vv24Hi := 44369340684551961, ch6Lo := 11269042818436, ch6Hi := 11269042818437, gainFloor := 46976, gainCeil := 46977 },
  { nColor := 3, nf := 0, gammaNum := 1, gammaDen := 100, mNum := 3, mDen := 1, d := 4, kappaNum := 39, kappaDen := 50, kappaLo := 780000000000, kappaHi := 780000000000, phiLo := 2659849013, phiHi := 2659849014, vv24Lo := 538063483, vv24Hi := 538063484, ch6Lo := 929258377308162163103, ch6Hi := 929258377308162163104, gainFloor := 3873740853275, gainCeil := 3873740853276 },
  { nColor := 3, nf := 2, gammaNum := 1, gammaDen := 100, mNum := 3, mDen := 1, d := 2, kappaNum := 151, kappaDen := 450, kappaLo := 335555555555, kappaHi := 335555555556, phiLo := 55492193753, phiHi := 55492193754, vv24Lo := 103136679339587669, vv24Hi := 103136679339587670, ch6Lo := 4847935799384, ch6Hi := 4847935799385, gainFloor := 46976, gainCeil := 46977 },
  { nColor := 3, nf := 2, gammaNum := 1, gammaDen := 100, mNum := 3, mDen := 1, d := 4, kappaNum := 151, kappaDen := 450, kappaLo := 335555555555, kappaHi := 335555555556, phiLo := 2659849013, phiHi := 2659849014, vv24Lo := 1250730350, vv24Hi := 1250730351, ch6Lo := 399766424426018480423, ch6Hi := 399766424426018480424, gainFloor := 3873740853275, gainCeil := 3873740853276 },
  { nColor := 3, nf := 2, gammaNum := 1, gammaDen := 100, mNum := 4, mDen := 1, d := 4, kappaNum := 187, kappaDen := 400, kappaLo := 467500000000, kappaHi := 467500000000, phiLo := 677447393, phiHi := 677447394, vv24Lo := 77535, vv24Hi := 77536, ch6Lo := 6448621642669520726114147, ch6Hi := 6448621642669520726114148, gainFloor := 2525728104112080, gainCeil := 2525728104112081 },
  { nColor := 4, nf := 2, gammaNum := 1, gammaDen := 100, mNum := 3, mDen := 1, d := 4, kappaNum := 134, kappaDen := 225, kappaLo := 595555555555, kappaHi := 595555555556, phiLo := 2659849013, phiHi := 2659849014, vv24Lo := 2114107644, vv24Hi := 2114107645, ch6Lo := 236506405620690844930, ch6Hi := 236506405620690844931, gainFloor := 3873740853275, gainCeil := 3873740853276 },
  { nColor := 2, nf := 2, gammaNum := 1, gammaDen := 100, mNum := 3, mDen := 1, d := 4, kappaNum := 17, kappaDen := 225, kappaLo := 75555555555, kappaHi := 75555555556, phiLo := 2659849013, phiHi := 2659849014, vv24Lo := 925785700, vv24Hi := 925785701, ch6Lo := 540081791939786556333, ch6Hi := 540081791939786556334, gainFloor := 3873740853275, gainCeil := 3873740853276 }
]

def checkT1Row (r : T1Row) : Bool :=
  ilt 0 r.ci2Lo && ile r.ci2Lo r.ci2Hi &&
  ilt 0 r.ccrLo && ile r.ccrLo r.ccrHi &&
  -- Direct = C_{I=2} + C_cross
  ile (r.ci2Lo + r.ccrLo) r.cdirHi && ile r.cdirLo (r.ci2Hi + r.ccrHi) &&
  -- Exact SU(3) repulsive scattering ratio 0 < R_{I=2} < 2/3
  ilt 0 r.ratLo && ile r.ratLo r.ratHi && ilt (3 * r.ratHi) (2 * scale) &&
  ile (r.ratLo * r.cdirLo) (r.ci2Hi * scale) &&
  ile (r.ci2Lo * scale) (r.ratHi * r.cdirHi) &&
  -- Combes-Thomas all-coupling ceiling C_{I=2} <= 6 Phi(d, m)^4
  ile r.ci2Hi r.ctHi

def allT1Valid : Bool := table1.all checkT1Row

def checkT2Row (r : T2Row) : Bool :=
  ilt 0 r.ci2Lo && ile r.ci2Lo r.ci2Hi &&
  ilt 0 r.ccrLo && ile r.ccrLo r.ccrHi &&
  (if ieq r.nColor 2 then
     -- SU(2) pseudoreality: exact saturation R_{I=2} = 1/2, C_{I=2} = C_cross
     ieq r.ci2Lo r.ccrLo && ieq r.ci2Hi r.ccrHi &&
     ieq (2 * r.ratLo) scale && ieq (2 * r.ratHi) scale
   else
     -- SU(3): strictly below 2/3
     ilt 0 r.ratLo && ile r.ratLo r.ratHi && ilt (3 * r.ratHi) (2 * scale))

def allT2Valid : Bool := table2.all checkT2Row

def checkExactChiralAlgebra : Bool :=
  -- SU(3) N_f=2 chiral odd-t: Z(1) = 23/16, C_{I=2} = 16, C_cross = 236/23, D = 604/23, R = 92/151 < 2/3
  ieq (16 * 23 + 236) 604 &&
  ieq (16 * 23 * 151) (92 * 604) &&
  ilt (3 * 92) (2 * 151) &&
  -- SU(2) N_f=2 chiral odd-t: Z(1) = 21/8, C_{I=2} = 80/21, R = 1/2
  ieq (1 * 8 + 12 + 1) 21 && ieq (2 * 5 * 8) 80

def checkT3Row (r : T3Row) : Bool :=
  ilt 0 r.kappaNum && ilt 0 r.kappaDen &&
  (if ieq r.nf 0 then
     ieq (r.kappaNum * 2 * r.gammaDen) (r.kappaDen * r.nColor * (r.gammaDen - 48 * r.gammaNum))
   else
     let lhs := r.kappaNum * 2 * r.gammaDen * r.mNum * r.mNum
     let rhs := r.kappaDen * (r.nColor * (r.gammaDen - 48 * r.gammaNum) * r.mNum * r.mNum
                 - r.nf * r.gammaDen * r.mDen * (r.mNum + r.mDen))
     ieq lhs rhs) &&
  ile r.kappaLo r.kappaHi &&
  ilt 0 r.phiLo && ile r.phiLo r.phiHi &&
  ilt 0 r.vv24Lo && ile r.vv24Lo r.vv24Hi &&
  ilt 0 r.ch6Lo && ile r.ch6Lo r.ch6Hi &&
  -- Cross-check V*Var * (2 * c_H) = 1: (vv24 / 10^24) * (2 * ch6 / 10^6) = 1
  ile (r.vv24Lo * 2 * r.ch6Lo) (scale24 * scale6) &&
  ile (scale24 * scale6) (r.vv24Hi * 2 * r.ch6Hi) &&
  -- Gain >= 1 (allowing interior enclosure floor 0 at d = 0 where exact Gain = 1) and > 10^10 at d >= 4
  (if ieq r.d 0 then ile 0 r.gainFloor && ile 1 r.gainCeil else ile 1 r.gainFloor) &&
  ile r.gainFloor r.gainCeil &&
  (if ile 4 r.d then ilt 10000000000 r.gainFloor else true)

def allT3Valid : Bool := table3.all checkT3Row

def checkCounts : Bool :=
  ieq table1.length 10 && ieq table2.length 6 && ieq table3.length 8

end PionScatteringCerts


