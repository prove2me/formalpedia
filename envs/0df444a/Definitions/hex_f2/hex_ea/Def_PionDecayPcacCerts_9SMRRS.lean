-- Prove2me | Definitions.hex_f2.hex_ea.Def_PionDecayPcacCerts_9SMRRS
-- name    : PionDecayPcacCerts_9SMRRS
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T04:00:10.50508+00:00
-- url     : https://prove2.me/theorems/f2ead6d4-e3cb-5f43-85d6-9118da702966
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Lattice QCD Pseudoscalar Decay Constants, Axial Ward-Takahashi Identities, 1D Polyakov
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Lattice QCD Pseudoscalar Decay Constants, Axial Ward-Takahashi Identities, 1D Polyakov-Loop Blindness, and 4D Bakry-Emery Concentration** (`ARR-2026-41Y2ZM6S7J9SMRRS`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/PionDecayPcacCerts.lean` ([AIRR.SCIENCE record `ARR-2026-41Y2ZM6S7J9SMRRS`](https://airr.science/papers/ARR-2026-41Y2ZM6S7J9SMRRS/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice QCD Pseudoscalar Decay Constants, Axial Ward-Takahashi Identities, 1D Polyakov-Loop Blindness, and 4D Bakry-Emery Conc", AIRR.SCIENCE record ARR-2026-41Y2ZM6S7J9SMRRS, https://airr.science/papers/ARR-2026-41Y2ZM6S7J9SMRRS/ (DOI: 10.5281/zenodo.24731222) â€” src/lean/PionDecayPcacCerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 certificate kernel for YM-70:
-- Exact Non-Perturbative Bounds for Lattice QCD Pseudoscalar Decay Constants,
-- Axial Ward-Takahashi Identities, 1D SU(2) Polyakov-Blindness Dichotomy, and
-- 4D Bakry-Emery Concentration (22 certified rows, scale 10^12).

namespace PionDecayPcacCerts

def S : Int := 1000000000000

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

structure T1Row where
  mNum : Int
  mDen : Int
  sigLo : Int
  sigHi : Int
  iapLo : Int
  iapHi : Int
  rgLo : Int
  rgHi : Int
  fpi2Lo : Int
  fpi2Hi : Int
  cap0Lo : Int
  cap0Hi : Int

structure T2Row where
  nt : Int
  sig1Lo : Int
  sig1Hi : Int
  sig2Lo : Int
  sig2Hi : Int
  ratLo : Int
  ratHi : Int
  rg1Lo : Int
  rg1Hi : Int
  rg2Lo : Int
  rg2Hi : Int

structure T3Row where
  nc : Int
  gNum : Int
  gDen : Int
  m : Int
  kapNum : Int
  kapDen : Int
  kapLo : Int
  vsHi : Int
  vpHi : Int
  vaHi : Int
  caLo : Int

def table1 : List T1Row := [
  { mNum := 1, mDen := 20, sigLo := 197967295756, sigHi := 197967295757, iapLo := 326107016234, iapHi := 326107016235, rgLo := 164727721812, rgHi := 164727721813, fpi2Lo := 53718865851, fpi2Hi := 53718865852, cap0Lo := 195869658412, cap0Hi := 195869658413 },
  { mNum := 1, mDen := 10, sigLo := 384063644466, sigHi := 384063644467, iapLo := 611280412082, iapHi := 611280412083, rgLo := 318322455608, rgHi := 318322455609, fpi2Lo := 194584281839, fpi2Hi := 194584281840, cap0Lo := 368325171403, cap0Hi := 368325171404 },
  { mNum := 3, mDen := 20, sigLo := 547737298031, sigHi := 547737298032, iapLo := 825311224663, iapHi := 825311224664, rgLo := 452029409516, rgHi := 452029409517, fpi2Lo := 373064945551, fpi2Hi := 373064945552, cap0Lo := 500061203564, cap0Hi := 500061203565 },
  { mNum := 1, mDen := 4, sigLo := 777421138536, sigHi := 777421138537, iapLo := 1003878029873, iapHi := 1003878029874, rgLo := 645646214202, rgHi := 645646214203, fpi2Lo := 648150049508, fpi2Hi := 648150049509, cap0Lo := 621147623209, cap0Hi := 621147623210 },
  { mNum := 7, mDen := 20, sigLo := 873805729921, sigHi := 873805729922, iapLo := 938861466761, iapHi := 938861466762, rgLo := 752115721182, rgHi := 752115721183, fpi2Lo := 706132469163, fpi2Hi := 706132469164, cap0Lo := 602788802804, cap0Hi := 602788802805 },
  { mNum := 2, mDen := 5, sigLo := 887665416326, sigHi := 887665416327, iapLo := 867185794476, iapHi := 867185794477, rgLo := 781542935909, rgHi := 781542935910, fpi2Lo := 677742931794, fpi2Hi := 677742931795, cap0Lo := 569790519642, cap0Hi := 569790519643 },
  { mNum := 1, mDen := 2, sigLo := 880791605095, sigHi := 880791605096, iapLo := 711920839490, iapHi := 711920839491, rgLo := 808273870200, rgHi := 808273870201, fpi2Lo := 575427012211, fpi2Hi := 575427012212, cap0Lo := 491722938216, cap0Hi := 491722938217 },
  { mNum := 7, mDen := 10, sigLo := 817610294635, sigHi := 817610294636, iapLo := 460863555533, iapHi := 460863555534, rgLo := 789139987571, rgHi := 789139987572, fpi2Lo := 363685860485, fpi2Hi := 363685860486, cap0Lo := 349484646608, cap0Hi := 349484646609 },
  { mNum := 1, mDen := 1, sigLo := 707016607397, sigHi := 707016607398, iapLo := 247532324984, iapHi := 247532324985, rgLo := 700216437334, rgHi := 700216437335, fpi2Lo := 173326202725, fpi2Hi := 173326202726, cap0Lo := 207131375990, cap0Hi := 207131375991 },
  { mNum := 3, mDen := 2, sigLo := 554698550043, sigHi := 554698550044, iapLo := 102407529808, iapHi := 102407529809, rgLo := 553855043249, rgHi := 553855043250, fpi2Lo := 56718926850, fpi2Hi := 56718926851, cap0Lo := 93162553974, cap0Hi := 93162553975 }
]

def table2 : List T2Row := [
  { nt := 4, sig1Lo := 663906661648, sig1Hi := 663906661649, sig2Lo := 583287500825, sig2Hi := 583287500826, ratLo := 878568531572, ratHi := 878568531573, rg1Lo := 444444444444, rg1Hi := 444444444445, rg2Lo := 444444444444, rg2Hi := 444444444445 },
  { nt := 6, sig1Lo := 836574400086, sig1Hi := 836574400087, sig2Lo := 777421138536, sig2Hi := 777421138537, ratLo := 929291092884, ratHi := 929291092885, rg1Lo := 636726236726, rg1Hi := 636726236727, rg2Lo := 645646214202, rg2Hi := 645646214203 },
  { nt := 8, sig1Lo := 916986001375, sig1Hi := 916986001376, sig2Lo := 886943331364, sig2Hi := 886943331365, ratLo := 967237591450, ratHi := 967237591451, rg1Lo := 734693877551, rg1Hi := 734693877552, rg2Lo := 734693877551, rg2Hi := 734693877552 },
  { nt := 10, sig1Lo := 949848006682, sig1Hi := 949848006683, sig2Lo := 937151558399, sig2Hi := 937151558400, ratLo := 986633178998, ratHi := 986633178999, rg1Lo := 822911052918, rg1Hi := 822911052919, rg2Lo := 824547892101, rg2Hi := 824547892102 }
]

def table3 : List T3Row := [
  { nc := 3, gNum := 1, gDen := 200, m := 3, kapNum := 313, kapDen := 450, kapLo := 695555555555, vsHi := 2958229796, vpHi := 1314768798, vaHi := 8545997187, caLo := 58506923076923 },
  { nc := 3, gNum := 1, gDen := 100, m := 3, kapNum := 151, kapDen := 450, kapLo := 335555555555, vsHi := 6131959775, vpHi := 2725315456, vaHi := 17714550460, caLo := 28225384615384 },
  { nc := 3, gNum := 1, gDen := 100, m := 4, kapNum := 187, kapDen := 400, kapLo := 467500000000, vsHi := 1392602496, vpHi := 348150624, vaHi := 3481506239, caLo := 143616000000000 },
  { nc := 3, gNum := 1, gDen := 80, m := 4, kapNum := 23, kapDen := 80, kapLo := 287500000000, vsHi := 2264492754, vpHi := 566123189, vaHi := 5661231885, caLo := 88320000000000 },
  { nc := 4, gNum := 1, gDen := 100, m := 3, kapNum := 134, kapDen := 225, kapLo := 595555555555, vsHi := 2591210614, vpHi := 1151649162, vaHi := 7485719551, caLo := 66793846153846 },
  { nc := 4, gNum := 1, gDen := 100, m := 4, kapNum := 291, kapDen := 400, kapLo := 727500000000, vsHi := 671176976, vpHi := 167794244, vaHi := 1677942440, caLo := 297984000000000 },
  { nc := 6, gNum := 1, gDen := 100, m := 3, kapNum := 251, kapDen := 225, kapLo := 1115555555555, vsHi := 922236979, vpHi := 409883102, vaHi := 2664240159, caLo := 187670769230769 },
  { nc := 8, gNum := 1, gDen := 100, m := 3, kapNum := 368, kapDen := 225, kapLo := 1635555555555, vsHi := 471769324, vpHi := 209675255, vaHi := 1362889158, caLo := 366867692307692 }
]

-- Check Table 1: ordering, universal PCAC sandwich cap0 <= I_AP <= 3 * cap0 (Nt=6),
-- spectral cap Sig <= 1/m, R_GMOR in (0, 1), and Fpi2 = R_GMOR * I_AP consistency.
def checkT1Row (r : T1Row) : Bool :=
  ilt 0 r.sigLo && ile r.sigLo r.sigHi &&
  ilt 0 r.iapLo && ile r.iapLo r.iapHi &&
  ilt 0 r.rgLo && ile r.rgLo r.rgHi && ilt r.rgHi S &&
  ilt 0 r.fpi2Lo && ile r.fpi2Lo r.fpi2Hi &&
  ilt 0 r.cap0Lo && ile r.cap0Lo r.cap0Hi &&
  -- Universal PCAC sandwich: C_AP(0) <= I_AP <= (Nt/2) C_AP(0) with Nt/2 = 3
  ile r.cap0Lo r.iapHi && ile r.iapLo (3 * r.cap0Hi) &&
  -- Spectral cap: m * Sigma <= 1
  ile (r.mNum * r.sigLo) (r.mDen * S) &&
  -- Exact R_GMOR = 2*m*I_AP / Sigma cross-check
  ile (r.rgLo * r.sigLo * r.mDen) (2 * r.mNum * r.iapHi * S) &&
  ile (2 * r.mNum * r.iapLo * S) (r.rgHi * r.sigHi * r.mDen) &&
  -- Exact Fpi2 = R_GMOR * I_AP cross-check
  ile (r.fpi2Lo * S) (r.rgHi * r.iapHi) &&
  ile (r.rgLo * r.iapLo) (r.fpi2Hi * S)

def checkAllT1 : List T1Row -> Bool
  | [] => true
  | r :: rs => checkT1Row r && checkAllT1 rs

-- Check Table 2: strict sea-quark chiral screening (Sig2 < Sig1), exact 4|Nt Polyakov
-- blindness (R1 overlaps R2 at Nt=4,8 and equals exact 4/9 and 36/49), and strict
-- enhancement R2 > R1 at Nt=6,10.
def checkT2Row (r : T2Row) : Bool :=
  ilt 0 r.sig2Lo && ile r.sig2Lo r.sig2Hi &&
  ilt r.sig2Hi r.sig1Lo && ile r.sig1Lo r.sig1Hi &&
  ilt 0 r.ratLo && ile r.ratLo r.ratHi && ilt r.ratHi S &&
  ile (r.ratLo * r.sig1Lo) (r.sig2Hi * S) &&
  ile (r.sig2Lo * S) (r.ratHi * r.sig1Hi) &&
  ilt 0 r.rg1Lo && ile r.rg1Lo r.rg1Hi && ilt r.rg1Hi S &&
  ilt 0 r.rg2Lo && ile r.rg2Lo r.rg2Hi && ilt r.rg2Hi S &&
  (if ieq (r.nt % 4) 0 then (ile r.rg1Lo r.rg2Hi && ile r.rg2Lo r.rg1Hi) else ilt r.rg1Hi r.rg2Lo)

def checkAllT2 : List T2Row -> Bool
  | [] => true
  | r :: rs => checkT2Row r && checkAllT2 rs

-- Check Table 3: exact rational verification of kappa_QCD, V*Var(Sigma), V*Var(C_PP),
-- V*Var(C_AP), and Herbst rate c_AP for Nf = 2 dynamical 4D QCD.
def checkT3Row (r : T3Row) : Bool :=
  let m2 := r.m * r.m
  let m4 := m2 * m2
  let m6 := m4 * m2
  -- Exact kappa_QCD = N*(1/2 - 24*gNum/gDen) - (m+1)/m^2
  let lhsKap := r.kapNum * (2 * r.gDen * m2)
  let rhsKap := r.kapDen * (r.nc * (r.gDen - 48 * r.gNum) * m2 - 2 * r.gDen * (r.m + 1))
  ilt 0 r.kapNum && ilt 0 r.kapDen && ieq lhsKap rhsKap &&
  -- kapLo <= kapNum/kapDen * S
  ile (r.kapLo * r.kapDen) (r.kapNum * S) &&
  -- V*Var(Sigma) <= 1 / (2*N*m^4*kappa) <= vsHi / S
  ile (r.kapDen * S) (r.vsHi * 2 * r.nc * m4 * r.kapNum) &&
  -- V*Var(C_PP) <= 2 / (N*m^6*kappa) <= vpHi / S
  ile (2 * r.kapDen * S) (r.vpHi * r.nc * m6 * r.kapNum) &&
  -- V*Var(C_AP) <= (m^2 + 4) / (N*m^6*kappa) <= vaHi / S
  ile ((m2 + 4) * r.kapDen * S) (r.vaHi * r.nc * m6 * r.kapNum) &&
  -- c_AP = N*m^6*kappa / (2*(m^2 + 4)) >= caLo / S
  ile (r.caLo * 2 * (m2 + 4) * r.kapDen) (r.nc * m6 * r.kapNum * S)

def checkAllT3 : List T3Row -> Bool
  | [] => true
  | r :: rs => checkT3Row r && checkAllT3 rs

-- Check certified intermediate-mass peaks in Table 1 (Sig at m=2/5, I_AP at m=1/4,
-- R_GMOR at m=1/2, Fpi2 at m=7/20).
def checkPeaks : Bool :=
  match table1 with
  | [r0, _, _, r3, r4, r5, r6, _, _, r9] =>
    -- Sig peak at m=2/5 (r5) strictly exceeds endpoints r0, r9 and neighbors r4, r6
    ilt r0.sigHi r5.sigLo && ilt r4.sigHi r5.sigLo && ilt r6.sigHi r5.sigLo && ilt r9.sigHi r5.sigLo &&
    -- I_AP peak at m=1/4 (r3) strictly exceeds endpoints r0, r9 and r4
    ilt r0.iapHi r3.iapLo && ilt r4.iapHi r3.iapLo && ilt r9.iapHi r3.iapLo &&
    -- R_GMOR peak at m=1/2 (r6) strictly exceeds r5 and r9
    ilt r5.rgHi r6.rgLo && ilt r9.rgHi r6.rgLo &&
    -- Fpi2 peak at m=7/20 (r4) strictly exceeds r3, r5, r0, r9
    ilt r0.fpi2Hi r4.fpi2Lo && ilt r3.fpi2Hi r4.fpi2Lo && ilt r5.fpi2Hi r4.fpi2Lo && ilt r9.fpi2Hi r4.fpi2Lo
  | _ => false

-- Check exact rational Polyakov-blindness values at Nt=4 (R=4/9) and Nt=8 (R=36/49) for m=1/4
-- plus monotone increase of screening ratio Sig2/Sig1 -> 1 across Nt=4,6,8,10.
def checkPolyakovBlindnessAndScreening : Bool :=
  match table2 with
  | [a4, a6, a8, a10] =>
    -- Nt=4: 4/9 enclosed in [rg1Lo, rg1Hi] and [rg2Lo, rg2Hi]
    ile (a4.rg1Lo * 9) (4 * S) && ile (4 * S) (a4.rg1Hi * 9) &&
    ile (a4.rg2Lo * 9) (4 * S) && ile (4 * S) (a4.rg2Hi * 9) &&
    -- Nt=8: 36/49 enclosed in [rg1Lo, rg1Hi] and [rg2Lo, rg2Hi]
    ile (a8.rg1Lo * 49) (36 * S) && ile (36 * S) (a8.rg1Hi * 49) &&
    ile (a8.rg2Lo * 49) (36 * S) && ile (36 * S) (a8.rg2Hi * 49) &&
    -- Monotone vanishing of sea-quark screening ratio Sig2/Sig1 -> 1
    ilt a4.ratHi a6.ratLo && ilt a6.ratHi a8.ratLo && ilt a8.ratHi a10.ratLo
  | _ => false

-- Check large-N scaling of c_AP at fixed gamma=1/100, m=3 across N=3,4,6,8
def checkLargeN : Bool :=
  match table3 with
  | [_, n3, _, _, n4, _, n6, n8] =>
    ilt n3.caLo n4.caLo && ilt n4.caLo n6.caLo && ilt n6.caLo n8.caLo &&
    ilt n8.vaHi n6.vaHi && ilt n6.vaHi n4.vaHi && ilt n4.vaHi n3.vaHi
  | _ => false

end PionDecayPcacCerts


