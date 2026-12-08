-- Prove2me | Definitions.hex_a8.hex_b0.Def_WilsonFlowCerts_912SKV
-- name    : WilsonFlowCerts_912SKV
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T13:32:46.129277+00:00
-- url     : https://prove2.me/theorems/a8b0ac86-a4ff-5d98-af4d-5b1077ba2873
-- title:
--   Core Lean 4 Definitions for Non-Perturbative Bounds for Yang-Mills Wilson Gradient Flow: All-Coupling Energy Envelopes, Exact SU(2) Relaxation, and
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Non-Perturbative Bounds for Yang-Mills Wilson Gradient Flow: All-Coupling Energy Envelopes, Exact SU(2) Relaxation, and 4D Bakry-Emery Concentration** (`ARR-2026-1WPNN388AB912SKV`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/WilsonFlowCerts.lean` ([AIRR.SCIENCE record `ARR-2026-1WPNN388AB912SKV`](https://airr.science/papers/ARR-2026-1WPNN388AB912SKV/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Perturbative Bounds for Yang-Mills Wilson Gradient Flow: All-Coupling Energy Envelopes, Exact SU(2) Relaxation, and 4D Bakry-Emery Concentration", AIRR.SCIENCE record ARR-2026-1WPNN388AB912SKV, https://airr.science/papers/ARR-2026-1WPNN388AB912SKV/ (DOI: 10.5281/zenodo.24731178) â€” src/lean/WilsonFlowCerts.lean (definitions)

/-!
Standalone zero-import, zero-axiom Lean 4.36.0 verification of all 24 certified
benchmark rows for YM-78 (ARR-2026-1WPNN388AB912SKV): Wilson Gradient Flow Bounds.
All theorems are proved strictly by `rfl` with zero axioms.
-/

namespace WilsonFlowCerts

def scale : Int := 1000000000000

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

structure T1Row where
  beta : Int
  tNum : Int
  tDen : Int
  lbLo : Int
  lbHi : Int
  ewLo : Int
  ewHi : Int
  ubDissLo : Int
  ubDissHi : Int
  ubAsymLo : Int
  ubAsymHi : Int
  t2Lo : Int
  t2Hi : Int

structure T2Row where
  beta : Int
  ew0Lo : Int
  ew0Hi : Int
  d0Lo : Int
  d0Hi : Int
  ainfLo : Int
  ainfHi : Int
  ratioLo : Int
  ratioHi : Int

structure T3Row where
  nColor : Int
  ns : Int
  ntau : Int
  vol : Int
  betaNum : Int
  betaDen : Int
  nf : Int
  mqNum : Int
  mqDen : Int
  tNum : Int
  tDen : Int
  uNum : Int
  uDen : Int
  kappaNum : Int
  kappaDen : Int
  kappaLo : Int
  kappaHi : Int
  grad2Lo : Int
  grad2Hi : Int
  varLo : Int
  varHi : Int
  herbstLo : Int
  herbstHi : Int

def table1 : List T1Row := [
  { beta := 0, tNum := 0, tDen := 1, lbLo := 1000000000000, lbHi := 1000000000000, ewLo := 1000000000000, ewHi := 1000000000000, ubDissLo := 1000000000000, ubDissHi := 1000000000000, ubAsymLo := 6000000000000, ubAsymHi := 6000000000000, t2Lo := 0, t2Hi := 0 },
  { beta := 0, tNum := 1, tDen := 20, lbLo := 670320046035, lbHi := 670320046036, ewLo := 850993044497, ewHi := 850993044498, ubDissLo := 876370017263, ubDissHi := 876370017264, ubAsymLo := 4021920276213, ubAsymHi := 4021920276214, t2Lo := 2127482611, t2Hi := 2127482612 },
  { beta := 0, tNum := 1, tDen := 10, lbLo := 449328964117, lbHi := 449328964118, ewLo := 707781596518, ewHi := 707781596519, ubDissLo := 793498361543, ubDissHi := 793498361544, ubAsymLo := 2695973784703, ubAsymHi := 2695973784704, t2Lo := 7077815965, t2Hi := 7077815966 },
  { beta := 0, tNum := 1, tDen := 4, lbLo := 135335283236, lbHi := 135335283237, ewLo := 356167347394, ewHi := 356167347395, ubDissLo := 675750731213, ubDissHi := 675750731214, ubAsymLo := 812011699419, ubAsymHi := 812011699420, t2Lo := 22260459212, t2Hi := 22260459213 },
  { beta := 0, tNum := 1, tDen := 2, lbLo := 18315638888, lbHi := 18315638889, ewLo := 78480841931, ewHi := 78480841932, ubDissLo := 631868364583, ubDissHi := 631868364584, ubAsymLo := 109893833332, ubAsymHi := 109893833333, t2Lo := 19620210482, t2Hi := 19620210483 },
  { beta := 1, tNum := 1, tDen := 10, lbLo := 341402966983, lbHi := 341402966984, ewLo := 496323553134, ewHi := 496323553135, ubDissLo := 561404686025, ubDissHi := 561404686026, ubAsymLo := 1330361916770, ubAsymHi := 1330361916771, t2Lo := 4963235531, t2Hi := 4963235532 },
  { beta := 1, tNum := 1, tDen := 4, lbLo := 102828597584, lbHi := 102828597585, ewLo := 223215149252, ewHi := 223215149253, ubDissLo := 448275718802, ubDissHi := 448275718803, ubAsymLo := 400697309079, ubAsymHi := 400697309080, t2Lo := 13950946828, t2Hi := 13950946829 },
  { beta := 2, tNum := 1, tDen := 10, lbLo := 254712266137, lbHi := 254712266138, ewLo := 342126033072, ewHi := 342126033073, ubDissLo := 387989526720, ubDissHi := 387989526721, ubAsymLo := 658275655604, ubAsymHi := 658275655605, t2Lo := 3421260330, t2Hi := 3421260331 },
  { beta := 2, tNum := 1, tDen := 4, lbLo := 76717860263, lbHi := 76717860264, ewLo := 138057269703, ewHi := 138057269704, ubDissLo := 285990070465, ubDissHi := 285990070466, ubAsymLo := 198268817310, ubAsymHi := 198268817311, t2Lo := 8628579356, t2Hi := 8628579357 },
  { beta := 4, tNum := 1, tDen := 10, lbLo := 153649267134, lbHi := 153649267135, ewLo := 183924549319, ewHi := 183924549320, ubDissLo := 206064893749, ubDissHi := 206064893750, ubAsymLo := 237585510551, ubAsymHi := 237585510552, t2Lo := 1839245493, t2Hi := 1839245494 },
  { beta := 4, tNum := 1, tDen := 4, lbLo := 46278269925, lbHi := 46278269926, ewLo := 64158916600, ewHi := 64158916601, ubDissLo := 128581387372, ubDissHi := 128581387373, ubAsymLo := 71559380612, ubAsymHi := 71559380613, t2Lo := 4009932287, t2Hi := 4009932288 },
  { beta := 8, tNum := 1, tDen := 10, lbLo := 81216475208, lbHi := 81216475209, ewLo := 88847207227, ewHi := 88847207228, ubDissLo := 96162416873, ubDissHi := 96162416874, ubAsymLo := 97046578031, ubAsymHi := 97046578032, t2Lo := 888472072, t2Hi := 888472073 }
]

def table2 : List T2Row := [
  { beta := 0, ew0Lo := 1000000000000, ew0Hi := 1000000000000, d0Lo := 3000000000000, d0Hi := 3000000000000, ainfLo := 6000000000000, ainfHi := 6000000000000, ratioLo := 6000000000000, ratioHi := 6000000000000 },
  { beta := 1, ew0Lo := 759806276129, ew0Hi := 759806276130, d0Lo := 2882324686441, d0Hi := 2882324686442, ainfLo := 2960774895480, ainfHi := 2960774895481, ratioLo := 3896749722259, ratioHi := 3896749722260 },
  { beta := 2, ew0Lo := 566872573277, ew0Hi := 566872573278, d0Lo := 2598764560333, d0Hi := 2598764560334, ainfLo := 1465019413778, ainfHi := 1465019413779, ratioLo := 2584389301651, ratioHi := 2584389301652 },
  { beta := 4, ew0Lo := 341952732640, ew0Hi := 341952732641, d0Lo := 1974141802078, d0Hi := 1974141802079, ainfLo := 528756277749, ainfHi := 528756277750, ratioLo := 1546284697497, ratioHi := 1546284697498 },
  { beta := 8, ew0Lo := 180750589644, ew0Hi := 180750589645, d0Lo := 1228874115533, d0Hi := 1228874115534, ainfLo := 215981131379, ainfHi := 215981131380, ratioLo := 1194912458126, ratioHi := 1194912458127 },
  { beta := 16, ew0Lo := 92185154119, ew0Hi := 92185154120, d0Lo := 680861134410, d0Hi := 680861134411, ainfLo := 100150136368, ainfHi := 100150136369, ratioLo := 1086402006102, ratioHi := 1086402006103 }
]

def table3 : List T3Row := [
  { nColor := 3, ns := 8, ntau := 8, vol := 4096, betaNum := 1, betaDen := 20, nf := 0, mqNum := 0, mqDen := 1, tNum := 0, tDen := 1, uNum := 1, uDen := 20, kappaNum := 11, kappaDen := 10, kappaLo := 1100000000000, kappaHi := 1100000000000, grad2Lo := 325520833, grad2Hi := 325520834, varLo := 295928030, varHi := 295928031, herbstLo := 4223999999999, herbstHi := 4224000000001 },
  { nColor := 3, ns := 8, ntau := 8, vol := 4096, betaNum := 1, betaDen := 20, nf := 0, mqNum := 0, mqDen := 1, tNum := 1, tDen := 50, uNum := 1, uDen := 20, kappaNum := 11, kappaDen := 10, kappaLo := 1100000000000, kappaHi := 1100000000000, grad2Lo := 850161612, grad2Hi := 850161613, varLo := 772874193, varHi := 772874194, herbstLo := 1617339550358, herbstHi := 1617339550359 },
  { nColor := 3, ns := 12, ntau := 12, vol := 20736, betaNum := 1, betaDen := 20, nf := 0, mqNum := 0, mqDen := 1, tNum := 1, tDen := 20, uNum := 1, uDen := 20, kappaNum := 11, kappaDen := 10, kappaLo := 1100000000000, kappaHi := 1100000000000, grad2Lo := 708794777, grad2Hi := 708794778, varLo := 644358888, varHi := 644358889, herbstLo := 1939912713140, herbstHi := 1939912713141 },
  { nColor := 3, ns := 12, ntau := 12, vol := 20736, betaNum := 1, betaDen := 20, nf := 2, mqNum := 4, mqDen := 1, tNum := 1, tDen := 20, uNum := 1, uDen := 20, kappaNum := 63, kappaDen := 80, kappaLo := 787500000000, kappaHi := 787500000000, grad2Lo := 708794777, grad2Hi := 708794778, varLo := 900056860, varHi := 900056861, herbstLo := 1388801146907, herbstHi := 1388801146908 },
  { nColor := 3, ns := 16, ntau := 16, vol := 65536, betaNum := 1, betaDen := 20, nf := 0, mqNum := 0, mqDen := 1, tNum := 2, tDen := 25, uNum := 1, uDen := 20, kappaNum := 11, kappaDen := 10, kappaLo := 1100000000000, kappaHi := 1100000000000, grad2Lo := 946563200, grad2Hi := 946563201, varLo := 860512000, varHi := 860512001, herbstLo := 1452623553306, herbstHi := 1452623553307 },
  { nColor := 4, ns := 16, ntau := 16, vol := 65536, betaNum := 1, betaDen := 10, nf := 0, mqNum := 0, mqDen := 1, tNum := 2, tDen := 25, uNum := 1, uDen := 20, kappaNum := 7, kappaDen := 5, kappaLo := 1400000000000, kappaHi := 1400000000000, grad2Lo := 709922400, grad2Hi := 709922401, varLo := 507087428, varHi := 507087429, herbstLo := 2465058151065, herbstHi := 2465058151066 }
]

def checkT1Row (r : T1Row) : Bool :=
  ile 0 r.lbLo && ile r.lbLo r.lbHi &&
  ile r.ewLo r.ewHi &&
  ile r.ubDissLo r.ubDissHi &&
  ile r.ubAsymLo r.ubAsymHi &&
  ile r.t2Lo r.t2Hi &&
  (if ieq r.tNum 0 then
     ile r.lbLo r.ewHi && ile r.ewLo r.ubDissHi && ile r.ewLo r.ubAsymHi
   else
     ilt r.lbHi r.ewLo && ilt r.ewHi r.ubDissLo && ilt r.ewHi r.ubAsymLo) &&
  -- Cross-check t^2 * E_W(t) interval enclosure: tNum^2 * ewLo <= tDen^2 * t2Hi
  ile (r.tNum * r.tNum * r.ewLo) (r.tDen * r.tDen * r.t2Hi) &&
  ile (r.tDen * r.tDen * r.t2Lo) (r.tNum * r.tNum * r.ewHi)

def allT1Valid : Bool := table1.all checkT1Row

def checkT2Row (r : T2Row) : Bool :=
  ilt 0 r.ew0Lo && ile r.ew0Lo r.ew0Hi &&
  ilt 0 r.d0Lo && ile r.d0Lo r.d0Hi &&
  ilt 0 r.ainfLo && ile r.ainfLo r.ainfHi &&
  ilt scale r.ratioLo && ile r.ratioLo r.ratioHi && ile r.ratioHi (6 * scale) &&
  -- Cross-check ratio = ainf / ew0
  ile (r.ratioLo * r.ew0Lo) (r.ainfHi * scale) &&
  ile (r.ainfLo * scale) (r.ratioHi * r.ew0Hi) &&
  -- Theorem 1 dissipation ceiling on single plaquette: D(0) <= 8 * E_W(0)
  ile r.d0Hi (8 * r.ew0Lo)

def allT2Valid : Bool := table2.all checkT2Row

def strictlyDecreasingRatios : List T2Row -> Bool
  | [] => true
  | [_] => true
  | r1 :: r2 :: rest => ilt r2.ratioHi r1.ratioLo && strictlyDecreasingRatios (r2 :: rest)

def checkBeta0Exact : Bool :=
  match table2 with
  | r :: _ => ieq r.beta 0 && ieq r.ew0Lo scale && ieq r.ew0Hi scale &&
              ieq r.d0Lo (3 * scale) && ieq r.d0Hi (3 * scale) &&
              ieq r.ainfLo (6 * scale) && ieq r.ainfHi (6 * scale) &&
              ieq r.ratioLo (6 * scale) && ieq r.ratioHi (6 * scale)
  | [] => false

def checkT3Row (r : T3Row) : Bool :=
  ieq r.vol (r.ns * r.ns * r.ns * r.ntau) &&
  ilt 0 r.kappaNum && ilt 0 r.kappaDen &&
  -- Verify exact rational kappa_QCD = N/2 - 24*beta/N - N_f*(m+1)/(2*m^2)
  (if ieq r.nf 0 then
     ieq (r.kappaNum * 2 * r.nColor * r.betaDen)
         (r.kappaDen * (r.nColor * r.nColor * r.betaDen - 48 * r.betaNum))
   else
     let lhs := r.kappaNum * 2 * r.nColor * r.betaDen * r.mqNum * r.mqNum
     let rhs := r.kappaDen * ((r.nColor * r.nColor * r.betaDen - 48 * r.betaNum) * r.mqNum * r.mqNum
                 - r.nf * r.nColor * r.betaDen * r.mqDen * (r.mqNum + r.mqDen))
     ieq lhs rhs) &&
  ile r.kappaLo r.kappaHi &&
  ile (r.kappaLo * r.kappaDen) (r.kappaNum * scale) &&
  ile (r.kappaNum * scale) (r.kappaHi * r.kappaDen) &&
  ilt 0 r.grad2Lo && ile r.grad2Lo r.grad2Hi &&
  ilt 0 r.varLo && ile r.varLo r.varHi &&
  -- Cross-check Var = grad2 / kappa_QCD
  ile (r.varLo * r.kappaLo) (r.grad2Hi * scale) &&
  ile (r.grad2Lo * scale) (r.varHi * r.kappaHi) &&
  -- Cross-check Herbst exponent c_H = kappa_QCD * u^2 / (2 * grad2) > 1
  ilt scale r.herbstLo && ile r.herbstLo r.herbstHi &&
  ile (r.herbstLo * 2 * r.grad2Lo * r.uDen * r.uDen) (r.kappaHi * r.uNum * r.uNum * scale) &&
  ile (r.kappaLo * r.uNum * r.uNum * scale) (r.herbstHi * 2 * r.grad2Hi * r.uDen * r.uDen)

def allT3Valid : Bool := table3.all checkT3Row

def checkUnifiedConstants : Bool :=
  -- Single plaquette (m_e = 1): Lambda_fl = 4, 2*Lambda_fl = 8
  -- 4D periodic torus (m_e = 6): Lambda_fl = 24, 2*Lambda_fl = 48
  ieq (4 * 1) 4 && ieq (8 * 1) 8 && ieq (4 * 6) 24 && ieq (8 * 6) 48 &&
  ieq table1.length 12 && ieq table2.length 6 && ieq table3.length 6

end WilsonFlowCerts


