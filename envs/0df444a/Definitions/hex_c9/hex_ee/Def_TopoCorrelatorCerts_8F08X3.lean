-- Prove2me | Definitions.hex_c9.hex_ee.Def_TopoCorrelatorCerts_8F08X3
-- name    : TopoCorrelatorCerts_8F08X3
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T15:39:08.380527+00:00
-- url     : https://prove2.me/theorems/c9eeb6fd-cc6c-5c86-9871-b6d663050134
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Lattice Yang-Mills Topological Charge Density Correlators: All-Coupling Reflection-Pos
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Lattice Yang-Mills Topological Charge Density Correlators: All-Coupling Reflection-Positivity Negativity, Exact 2D U(1) Theta-Vacuum Susceptibility, and 4D Bakry-Emery Concentration** (`ARR-2026-6259HAQ56F8F08X3`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/TopoCorrelatorCerts.lean` ([AIRR.SCIENCE record `ARR-2026-6259HAQ56F8F08X3`](https://airr.science/papers/ARR-2026-6259HAQ56F8F08X3/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice Yang-Mills Topological Charge Density Correlators: All-Coupling Reflection-Positivity Negativity, Exact 2D U(1) Theta-", AIRR.SCIENCE record ARR-2026-6259HAQ56F8F08X3, https://airr.science/papers/ARR-2026-6259HAQ56F8F08X3/ (DOI: 10.5281/zenodo.24731184) â€” src/lean/TopoCorrelatorCerts.lean (definitions)

/-!
Standalone zero-import, zero-axiom Lean 4.36.0 verification of all 28 certified
benchmark rows for YM-79 (ARR-2026-6259HAQ56F8F08X3): Topological Charge Density Correlators.
All theorems are proved strictly by `rfl` with zero axioms.
-/

namespace TopoCorrelatorCerts

def scale : Int := 1000000000000

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

structure T1Row where
  beta : Int
  v2 : Int
  c0Lo : Int
  c0Hi : Int
  absCneqLo : Int
  absCneqHi : Int
  chiLo : Int
  chiHi : Int
  bchiLo : Int
  bchiHi : Int

structure T2Row where
  area : Int
  beta : Int
  v2 : Int
  bchiLo : Int
  bchiHi : Int
  contLo : Int
  contHi : Int
  diffLo : Int
  diffHi : Int

structure T3Row where
  nColor : Int
  nf : Int
  gammaNum : Int
  gammaDen : Int
  mNum : Int
  mDen : Int
  kappaNum : Int
  kappaDen : Int
  kappaLo : Int
  kappaHi : Int
  cqqLo : Int
  cqqHi : Int
  chiLo : Int
  chiHi : Int
  cqLo : Int
  cqHi : Int

def contA4Lo : Int := 3544957172
def contA4Hi : Int := 3544957173
def contA8Lo : Int := 18169379750
def contA8Hi : Int := 18169379751
def contAInfLo : Int := 25330295910
def contAInfHi : Int := 25330295911

def table1 : List T1Row := [
  { beta := 1, v2 := 4, c0Lo := 10908841534, c0Hi := 10908841535, absCneqLo := 1887936310, absCneqHi := 1887936311, chiLo := 5245032603, chiHi := 5245032604, bchiLo := 5245032603, bchiHi := 5245032604 },
  { beta := 1, v2 := 8, c0Lo := 11290770711, c0Hi := 11290770712, absCneqLo := 79622834, absCneqHi := 79622835, chiLo := 10733410867, chiHi := 10733410868, bchiLo := 10733410867, bchiHi := 10733410868 },
  { beta := 1, v2 := 16, c0Lo := 11307163963, c0Hi := 11307163964, absCneqLo := 125921, absCneqHi := 125922, chiLo := 11305275145, chiHi := 11305275146, bchiLo := 11305275145, bchiHi := 11305275146 },
  { beta := 2, v2 := 4, c0Lo := 7570192283, c0Hi := 7570192284, absCneqLo := 2303062142, absCneqHi := 2303062143, chiLo := 661005856, chiHi := 661005857, bchiLo := 1322011713, bchiHi := 1322011714 },
  { beta := 2, v2 := 8, c0Lo := 8496595454, c0Hi := 8496595455, absCneqLo := 642931487, absCneqHi := 642931488, chiLo := 3996075041, chiHi := 3996075042, bchiLo := 7992150082, bchiHi := 7992150083 },
  { beta := 2, v2 := 16, c0Lo := 8816380547, c0Hi := 8816380548, absCneqLo := 39748563, absCneqHi := 39748564, chiLo := 8220152096, chiHi := 8220152097, bchiLo := 16440304193, bchiHi := 16440304194 },
  { beta := 4, v2 := 8, c0Lo := 4906088467, c0Hi := 4906088468, absCneqLo := 681769998, absCneqHi := 681769999, chiLo := 133698475, chiHi := 133698476, bchiLo := 534793900, bchiHi := 534793901 },
  { beta := 4, v2 := 16, c0Lo := 5258479617, c0Hi := 5258479618, absCneqLo := 255278308, absCneqHi := 255278309, chiLo := 1429304992, chiHi := 1429304993, bchiLo := 5717219970, bchiHi := 5717219971 },
  { beta := 4, v2 := 32, c0Lo := 5444971847, c0Hi := 5444971848, absCneqLo := 28408474, absCneqHi := 28408475, chiLo := 4564309139, chiHi := 4564309140, bchiLo := 18257236556, bchiHi := 18257236557 },
  { beta := 8, v2 := 16, c0Lo := 2789874868, c0Hi := 2789874869, absCneqLo := 184627317, absCneqHi := 184627318, chiLo := 20465113, chiHi := 20465114, bchiLo := 163720908, bchiHi := 163720909 },
  { beta := 8, v2 := 32, c0Lo := 2890965570, c0Hi := 2890965571, absCneqLo := 75717844, absCneqHi := 75717845, chiLo := 543712403, chiHi := 543712404, bchiLo := 4349699228, bchiHi := 4349699229 },
  { beta := 8, v2 := 64, c0Lo := 2951380806, c0Hi := 2951380807, absCneqLo := 10608134, absCneqHi := 10608135, chiLo := 2283068315, chiHi := 2283068316, bchiLo := 18264546526, bchiHi := 18264546527 }
]

def table2 : List T2Row := [
  { area := 4, beta := 2, v2 := 8, bchiLo := 7992150082, bchiHi := 7992150083, contLo := 3544957172, contHi := 3544957173, diffLo := 4447192910, diffHi := 4447192911 },
  { area := 4, beta := 4, v2 := 16, bchiLo := 5717219970, bchiHi := 5717219971, contLo := 3544957172, contHi := 3544957173, diffLo := 2172262798, diffHi := 2172262799 },
  { area := 4, beta := 8, v2 := 32, bchiLo := 4349699228, bchiHi := 4349699229, contLo := 3544957172, contHi := 3544957173, diffLo := 804742056, diffHi := 804742057 },
  { area := 4, beta := 16, v2 := 64, bchiLo := 3900837716, bchiHi := 3900837717, contLo := 3544957172, contHi := 3544957173, diffLo := 355880543, diffHi := 355880544 },
  { area := 8, beta := 2, v2 := 16, bchiLo := 16440304193, bchiHi := 16440304194, contLo := 18169379750, contHi := 18169379751, diffLo := 1729075556, diffHi := 1729075557 },
  { area := 8, beta := 4, v2 := 32, bchiLo := 18257236556, bchiHi := 18257236557, contLo := 18169379750, contHi := 18169379751, diffLo := 87856806, diffHi := 87856807 },
  { area := 8, beta := 8, v2 := 64, bchiLo := 18264546526, bchiHi := 18264546527, contLo := 18169379750, contHi := 18169379751, diffLo := 95166775, diffHi := 95166776 },
  { area := 8, beta := 16, v2 := 128, bchiLo := 18229463707, bchiHi := 18229463708, contLo := 18169379750, contHi := 18169379751, diffLo := 60083956, diffHi := 60083957 }
]

def table3 : List T3Row := [
  { nColor := 2, nf := 0, gammaNum := 1, gammaDen := 100, mNum := 0, mDen := 1, kappaNum := 13, kappaDen := 25, kappaLo := 520000000000, kappaHi := 520000000000, cqqLo := 14423076923076, cqqHi := 14423076923077, chiLo := 20192307692307, chiHi := 20192307692308, cqLo := 24761904761, cqHi := 24761904762 },
  { nColor := 3, nf := 0, gammaNum := 1, gammaDen := 100, mNum := 0, mDen := 1, kappaNum := 39, kappaDen := 50, kappaLo := 780000000000, kappaHi := 780000000000, cqqLo := 6410256410256, cqqHi := 6410256410257, chiLo := 8974358974358, chiHi := 8974358974359, cqLo := 55714285714, cqHi := 55714285715 },
  { nColor := 3, nf := 0, gammaNum := 1, gammaDen := 60, mNum := 0, mDen := 1, kappaNum := 3, kappaDen := 10, kappaLo := 300000000000, kappaHi := 300000000000, cqqLo := 16666666666666, cqqHi := 16666666666667, chiLo := 23333333333333, chiHi := 23333333333334, cqLo := 21428571428, cqHi := 21428571429 },
  { nColor := 3, nf := 2, gammaNum := 1, gammaDen := 100, mNum := 3, mDen := 1, kappaNum := 151, kappaDen := 450, kappaLo := 335555555555, kappaHi := 335555555556, cqqLo := 14900662251655, cqqHi := 14900662251656, chiLo := 20860927152317, chiHi := 20860927152318, cqLo := 23968253968, cqHi := 23968253969 },
  { nColor := 3, nf := 2, gammaNum := 1, gammaDen := 100, mNum := 4, mDen := 1, kappaNum := 187, kappaDen := 400, kappaLo := 467500000000, kappaHi := 467500000000, cqqLo := 10695187165775, cqqHi := 10695187165776, chiLo := 14973262032085, chiHi := 14973262032086, cqLo := 33392857142, cqHi := 33392857143 },
  { nColor := 4, nf := 0, gammaNum := 1, gammaDen := 100, mNum := 0, mDen := 1, kappaNum := 26, kappaDen := 25, kappaLo := 1040000000000, kappaHi := 1040000000000, cqqLo := 3605769230769, cqqHi := 3605769230770, chiLo := 5048076923076, chiHi := 5048076923077, cqLo := 99047619047, cqHi := 99047619048 },
  { nColor := 4, nf := 2, gammaNum := 1, gammaDen := 100, mNum := 3, mDen := 1, kappaNum := 134, kappaDen := 225, kappaLo := 595555555555, kappaHi := 595555555556, cqqLo := 6296641791044, cqqHi := 6296641791045, chiLo := 8815298507462, chiHi := 8815298507463, cqLo := 56719576719, cqHi := 56719576720 },
  { nColor := 6, nf := 2, gammaNum := 1, gammaDen := 100, mNum := 3, mDen := 1, kappaNum := 251, kappaDen := 225, kappaLo := 1115555555555, kappaHi := 1115555555556, cqqLo := 2241035856573, cqqHi := 2241035856574, chiLo := 3137450199203, chiHi := 3137450199204, cqLo := 159365079365, cqHi := 159365079366 }
]

def checkT1Row (r : T1Row) : Bool :=
  ilt 0 r.c0Lo && ile r.c0Lo r.c0Hi &&
  ile 0 r.absCneqLo && ile r.absCneqLo r.absCneqHi &&
  ilt 0 r.chiLo && ile r.chiLo r.chiHi &&
  -- Contact domination: chi_t + (V2 - 1) * |C_qq(neq)| = C_qq(0)
  ile (r.chiLo + (r.v2 - 1) * r.absCneqLo) r.c0Hi &&
  ile r.c0Lo (r.chiHi + (r.v2 - 1) * r.absCneqHi) &&
  -- Scaled product beta * chi_t
  ile (r.beta * r.chiLo) r.bchiHi && ile r.bchiLo (r.beta * r.chiHi)

def allT1Valid : Bool := table1.all checkT1Row

def checkT2Row (r : T2Row) : Bool :=
  ieq r.v2 (r.area * r.beta) &&
  ilt 0 r.bchiLo && ile r.bchiLo r.bchiHi &&
  ilt 0 r.contLo && ile r.contLo r.contHi &&
  ile 0 r.diffLo && ile r.diffLo r.diffHi

def allT2Valid : Bool := table2.all checkT2Row

def checkContinuumMonotone : Bool :=
  ilt 0 contA4Lo && ilt contA4Hi contA8Lo && ilt contA8Hi contAInfLo && ile contAInfLo contAInfHi

def checkT3Row (r : T3Row) : Bool :=
  ilt 0 r.kappaNum && ilt 0 r.kappaDen &&
  -- Exact rational kappa_QCD = N*(1/2 - 24*gamma) - Nf*(m+1)/(2*m^2)
  (if ieq r.nf 0 then
     ieq (r.kappaNum * 2 * r.gammaDen) (r.kappaDen * r.nColor * (r.gammaDen - 48 * r.gammaNum))
   else
     let lhs := r.kappaNum * 2 * r.gammaDen * r.mNum * r.mNum
     let rhs := r.kappaDen * (r.nColor * (r.gammaDen - 48 * r.gammaNum) * r.mNum * r.mNum
                 - r.nf * r.gammaDen * r.mDen * (r.mNum + r.mDen))
     ieq lhs rhs) &&
  ile r.kappaLo r.kappaHi &&
  ile (r.kappaLo * r.kappaDen) (r.kappaNum * scale) &&
  ile (r.kappaNum * scale) (r.kappaHi * r.kappaDen) &&
  -- Verify Ns^3 |C_qq(t)| <= 15 / (N * kappa)
  ile (r.cqqLo * r.nColor * r.kappaNum) (15 * r.kappaDen * scale) &&
  ile (15 * r.kappaDen * scale) (r.cqqHi * r.nColor * r.kappaNum) &&
  -- Verify Ns^3 chi_t^slab <= 21 / (N * kappa)
  ile (r.chiLo * r.nColor * r.kappaNum) (21 * r.kappaDen * scale) &&
  ile (21 * r.kappaDen * scale) (r.chiHi * r.nColor * r.kappaNum) &&
  -- Verify c_q = N * kappa / 42
  ile (r.cqLo * 42 * r.kappaDen) (r.nColor * r.kappaNum * scale) &&
  ile (r.nColor * r.kappaNum * scale) (r.cqHi * 42 * r.kappaDen)

def allT3Valid : Bool := table3.all checkT3Row

def checkSlabConstants : Bool :=
  -- Spatial slice s: 3 * 3^2 = 27; slice s+1: 27; temporal links: 1 * 9^2 = 81; sum = 135; 135/9 = 15
  -- Global Q_slab: spatial 3 * 6^2 = 108; temporal 81; sum = 189; 189/9 = 21
  ieq (27 + 27 + 81) 135 && ieq (135 / 9) 15 &&
  ieq (108 + 81) 189 && ieq (189 / 9) 21 &&
  ieq table1.length 12 && ieq table2.length 8 && ieq table3.length 8

end TopoCorrelatorCerts


