-- Prove2me | Definitions.hex_5a.hex_ea.Def_EosTraceAnomalyCerts_8RRVBW
-- name    : EosTraceAnomalyCerts_8RRVBW
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T05:36:32.147781+00:00
-- url     : https://prove2.me/theorems/5aea002c-b4fd-51cd-ab04-a020b0ae78ad
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Lattice QCD Equation of State, Conformal Trace Anomaly, Speed-of-Sound Ceilings, and P
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Lattice QCD Equation of State, Conformal Trace Anomaly, Speed-of-Sound Ceilings, and Pressure-Energy Concentration in SU(N) Lattice Gauge Theory and QCD** (`ARR-2026-20EC0H16MQ8RRVBW`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/EosTraceAnomalyCerts.lean` ([AIRR.SCIENCE record `ARR-2026-20EC0H16MQ8RRVBW`](https://airr.science/papers/ARR-2026-20EC0H16MQ8RRVBW/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice QCD Equation of State, Conformal Trace Anomaly, Speed-of-Sound Ceilings, and Pressure-Energy Concentration in SU(N) La", AIRR.SCIENCE record ARR-2026-20EC0H16MQ8RRVBW, https://airr.science/papers/ARR-2026-20EC0H16MQ8RRVBW/ (DOI: 10.5281/zenodo.24731205) â€” src/lean/EosTraceAnomalyCerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 certification kernel for YM-68:
-- Lattice QCD Equation of State, Conformal Trace Anomaly, Exact 2D SU(2) Torus
-- Trace-Anomaly Peak, and 4D Bakry-Emery Concentration (22 certified 140-digit rows).

namespace YM68EosTraceAnomalyCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a
def SCALE : Int := 1000000000000

structure TorusRow where
  area    : Int
  betaNum : Int
  betaDen : Int
  u0Lo    : Int
  u0Hi    : Int
  uTorLo  : Int
  uTorHi  : Int
  pLo     : Int
  pHi     : Int
  duLo    : Int
  duHi    : Int

def table1 : List TorusRow := [
  ⟨4, 1, 2, 123717928278, 123717928279, 124176857271, 124176857272, 58565277, 58565278, 458928993, 458928994⟩,
  ⟨4, 1, 1, 240193723870, 240193723871, 243260534536, 243260534537, 831329499, 831329500, 3066810665, 3066810666⟩,
  ⟨4, 3, 2, 344144007068, 344144007069, 351965456705, 351965456706, 3493664986, 3493664987, 7821449636, 7821449637⟩,
  ⟨4, 2, 1, 433127426722, 433127426723, 446144970451, 446144970452, 8724608610, 8724608611, 13017543728, 13017543729⟩,
  ⟨4, 5, 2, 507195100047, 507195100048, 524286580399, 524286580400, 16317507959, 16317507960, 17091480352, 17091480353⟩,
  ⟨4, 3, 1, 567923649307, 567923649308, 587444075784, 587444075785, 25537628551, 25537628552, 19520426477, 19520426478⟩,
  ⟨4, 4, 1, 658047267359, 658047267360, 678662075570, 678662075571, 45920869903, 45920869904, 20614808211, 20614808212⟩,
  ⟨4, 6, 1, 762726075749, 762726075750, 780392191356, 780392191357, 84564668511, 84564668512, 17666115607, 17666115608⟩,
  ⟨4, 8, 1, 819249410355, 819249410356, 833754410111, 833754410112, 116605482214, 116605482215, 14504999755, 14504999756⟩,
  ⟨4, 12, 1, 877849128568, 877849128569, 888227360217, 888227360218, 165553344446, 165553344447, 10378231649, 10378231650⟩
]

def table2 : List TorusRow := [
  ⟨2, 3, 1, 567923649307, 567923649308, 635202890261, 635202890262, 164229043197, 164229043198, 67279240953, 67279240954⟩,
  ⟨4, 3, 1, 567923649307, 567923649308, 587444075784, 587444075785, 25537628551, 25537628552, 19520426477, 19520426478⟩,
  ⟨6, 3, 1, 567923649307, 567923649308, 574270989238, 574270989239, 5533560027, 5533560028, 6347339930, 6347339931⟩,
  ⟨8, 3, 1, 567923649307, 567923649308, 569993873885, 569993873886, 1347012212, 1347012213, 2070224577, 2070224578⟩
]

structure QcdRow where
  nCol      : Int
  gNum      : Int
  gDen      : Int
  nf        : Int
  mass      : Int
  kappaLo   : Int
  vvarDelHi : Int
  cDelLo    : Int
  vvarSigHi : Int
  cSigLo    : Int

def table3 : List QcdRow := [
  ⟨3, 1, 200, 2, 3, 695555555555, 7667731629393, 65208333333, 69009584664537, 7245370370⟩,
  ⟨3, 1, 100, 2, 3, 335555555555, 15894039735100, 31458333333, 143046357615895, 3495370370⟩,
  ⟨3, 1, 100, 2, 4, 467499999999, 11408199643494, 43828124999, 102673796791444, 4869791666⟩,
  ⟨3, 1, 80, 2, 4, 287499999999, 18550724637682, 26953124999, 166956521739131, 2994791666⟩,
  ⟨4, 1, 100, 2, 3, 595555555555, 6716417910448, 74444444444, 60447761194030, 8271604938⟩,
  ⟨4, 1, 100, 2, 4, 727500000000, 5498281786942, 90937500000, 49484536082475, 10104166666⟩,
  ⟨6, 1, 100, 2, 3, 1115555555555, 2390438247012, 209166666666, 21513944223108, 23240740740⟩,
  ⟨8, 1, 100, 2, 3, 1635555555555, 1222826086957, 408888888888, 11005434782609, 45432098765⟩
]

def checkTorusRow (r : TorusRow) : Bool :=
  ilt 0 r.u0Lo && ile r.u0Lo r.u0Hi && ilt r.u0Hi r.uTorLo &&
  ile r.uTorLo r.uTorHi && ilt r.uTorHi SCALE &&
  ilt 0 r.pLo && ile r.pLo r.pHi &&
  ilt 0 r.duLo && ile r.duLo r.duHi &&
  -- Exact identity du = u_tor - u_0 within 4 ULPs
  ile (r.duLo - 4) (r.uTorHi - r.u0Lo) &&
  ile (r.uTorLo - r.u0Hi) (r.duHi + 4)

def checkQcdRow (r : QcdRow) : Bool :=
  let den := 2 * r.gDen * r.mass * r.mass
  let num := r.nCol * (r.gDen - 48 * r.gNum) * r.mass * r.mass - r.nf * r.gDen * (r.mass + 1)
  ilt 0 num && ilt 0 r.kappaLo &&
  ile (r.kappaLo * den) (num * SCALE) &&
  ile (16 * den * SCALE) (r.vvarDelHi * r.nCol * num) &&
  ile (144 * den * SCALE) (r.vvarSigHi * r.nCol * num) &&
  ile (32 * r.cDelLo * den) (r.nCol * num * SCALE) &&
  ile (288 * r.cSigLo * den) (r.nCol * num * SCALE) &&
  ilt r.cSigLo r.cDelLo

-- Theorem 1: Row counts (10 + 4 + 8 = 22)

-- Theorem 2: All 10 A=4 2D torus EoS rows certified (P_2D > 0, du_2D > 0, u_tor > u_0)

-- Theorem 3: Certified intermediate-coupling trace-anomaly peak at beta = 4 and monotone pressure P_2D
def checkTracePeakAndMonotoneP : Bool :=
  match table1 with
  | [r05, r1, r15, r2, r25, r3, r4, r6, r8, r12] =>
    ilt r05.pHi r1.pLo && ilt r1.pHi r15.pLo && ilt r15.pHi r2.pLo &&
    ilt r2.pHi r25.pLo && ilt r25.pHi r3.pLo && ilt r3.pHi r4.pLo &&
    ilt r4.pHi r6.pLo && ilt r6.pHi r8.pLo && ilt r8.pHi r12.pLo &&
    ilt r3.duHi r4.duLo && ilt r6.duHi r4.duLo && ilt r8.duHi r6.duLo && ilt r12.duHi r8.duLo
  | _ => false

-- Theorem 4: All 4 area-scaling rows at beta = 3 certified and strictly decreasing in A
def checkAreaDecay : Bool :=
  table2.all checkTorusRow &&
  match table2 with
  | [a2, a4, a6, a8] =>
    ilt a4.pHi a2.pLo && ilt a6.pHi a4.pLo && ilt a8.pHi a6.pLo &&
    ilt a4.duHi a2.duLo && ilt a6.duHi a4.duLo && ilt a8.duHi a6.duLo
  | _ => false

-- Theorem 5: All 8 dynamical 4D QCD EoS concentration rows certified

-- Theorem 6: Large-N growth of Herbst rates c_Delta, c_Sigma across N = 3, 4, 6, 8
def checkLargeN : Bool :=
  match table3 with
  | [_, r3, _, _, r4, _, r6, r8] =>
    ilt r3.cDelLo r4.cDelLo && ilt r4.cDelLo r6.cDelLo && ilt r6.cDelLo r8.cDelLo &&
    ilt r8.vvarSigHi r6.vvarSigHi && ilt r6.vvarSigHi r4.vvarSigHi && ilt r4.vvarSigHi r3.vvarSigHi
  | _ => false

end YM68EosTraceAnomalyCerts


