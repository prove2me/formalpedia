-- Prove2me | Definitions.hex_6c.hex_07.Def_DiracSpectralMomentsCerts_8TMSC6
-- name    : DiracSpectralMomentsCerts_8TMSC6
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T07:28:53.226216+00:00
-- url     : https://prove2.me/theorems/6c071c23-dae1-537a-b5e3-311ab832b42a
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Lattice QCD Dirac Spectral Moments, Exact 1D SU(2) Leutwyler-Smilga Finiteness Thresho
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Lattice QCD Dirac Spectral Moments, Exact 1D SU(2) Leutwyler-Smilga Finiteness Thresholds, and 4D Bakry-Emery Concentration** (`ARR-2026-4A2ZZQQ48E8TMSC6`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/DiracSpectralMomentsCerts.lean` ([AIRR.SCIENCE record `ARR-2026-4A2ZZQQ48E8TMSC6`](https://airr.science/papers/ARR-2026-4A2ZZQQ48E8TMSC6/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice QCD Dirac Spectral Moments, Exact 1D SU(2) Leutwyler-Smilga Finiteness Thresholds, and 4D Bakry-Emery Concentration", AIRR.SCIENCE record ARR-2026-4A2ZZQQ48E8TMSC6, https://airr.science/papers/ARR-2026-4A2ZZQQ48E8TMSC6/ (DOI: 10.5281/zenodo.24731257) â€” src/lean/DiracSpectralMomentsCerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 certificate kernel for YM-72:
-- Exact Non-Perturbative Bounds for Lattice QCD Dirac Spectral Moments zeta_p,
-- Quenched Chiral Divergence vs. Leutwyler-Smilga Finiteness (p <= 2*Nf + 1),
-- and 4D Bakry-Emery Chiral-Annihilation Concentration (22 rows, scale 10^12).

namespace DiracSpectralMomentsCerts

def S : Int := 1000000000000

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

structure T1Row where
  mNum : Int
  mDen : Int
  z12Lo : Int
  z12Hi : Int
  z20Lo : Int
  z20Hi : Int
  z21Lo : Int
  z21Hi : Int
  z22Lo : Int
  z22Hi : Int
  ls2Lo : Int
  ls2Hi : Int

structure T2Row where
  nf : Int
  pMax : Int
  z1Num : Int
  z1Den : Int
  z1Lo : Int
  z1Hi : Int
  z2Num : Int
  z2Den : Int
  z2Lo : Int
  z2Hi : Int
  lsNum : Int
  lsDen : Int
  lsLo : Int
  lsHi : Int

structure T3Row where
  nc : Int
  gNum : Int
  gDen : Int
  m : Int
  kapNum : Int
  kapDen : Int
  kapLo : Int
  v1Hi : Int
  c1Lo : Int
  v2Hi : Int
  c2Lo : Int

def table1 : List T1Row := [
  { mNum := 1, mDen := 100, z12Lo := 3998362391983, z12Hi := 3998362391984, z20Lo := 3331709441134064, z20Hi := 3331709441134065, z21Lo := 60666050140318, z21Hi := 60666050140319, z22Lo := 30067211453363, z22Hi := 30067211453364, ls2Lo := 1880740358348, ls2Hi := 1880740358349 },
  { mNum := 1, mDen := 50, z12Lo := 3993455395337, z12Hi := 3993455395338, z20Lo := 1542748067490845, z20Hi := 1542748067490846, z21Lo := 60266520929856, z21Hi := 60266520929857, z22Lo := 29983267876207, z22Hi := 29983267876208, ls2Lo := 1880101469671, ls2Hi := 1880101469672 },
  { mNum := 1, mDen := 20, z12Lo := 3959345915137, z12Hi := 3959345915138, z20Lo := 492256400350323, z20Hi := 492256400350324, z21Lo := 57564854248611, z21Hi := 57564854248612, z22Lo := 29401129116330, z22Hi := 29401129116331, ls2Lo := 1875500208231, ls2Hi := 1875500208232 },
  { mNum := 1, mDen := 10, z12Lo := 3840636444661, z12Hi := 3840636444662, z20Lo := 171525663858344, z20Hi := 171525663858345, z21Lo := 49143994333143, z21Hi := 49143994333144, z22Lo := 27390271549402, z22Hi := 27390271549403, ls2Lo := 1856906089630, ls2Hi := 1856906089631 },
  { mNum := 3, mDen := 20, z12Lo := 3651581986874, z12Hi := 3651581986875, z20Lo := 81417571973468, z20Hi := 81417571973469, z21Lo := 38501952104367, z21Hi := 38501952104368, z22Lo := 24251482794109, z22Hi := 24251482794110, ls2Lo := 1818763313686, ls2Hi := 1818763313687 },
  { mNum := 1, mDen := 4, z12Lo := 3109684554144, z12Hi := 3109684554145, z20Lo := 26546384560996, z20Hi := 26546384560997, z21Lo := 20326352851958, z21Hi := 20326352851959, z22Lo := 16226220302763, z22Hi := 16226220302764, ls2Lo := 1677971944005, ls2Hi := 1677971944006 },
  { mNum := 2, mDen := 5, z12Lo := 2219163540817, z12Hi := 2219163540818, z20Lo := 7877838080371, z20Hi := 7877838080372, z21Lo := 7446017876114, z21Hi := 7446017876115, z22Lo := 7049150526459, z22Hi := 7049150526460, ls2Lo := 1431390620933, ls2Hi := 1431390620934 },
  { mNum := 7, mDen := 10, z12Lo := 1168014706621, z12Hi := 1168014706622, z20Lo := 1583053325253, z20Hi := 1583053325254, z21Lo := 1578542148427, z21Hi := 1578542148428, z22Lo := 1574047826732, z22Hi := 1574047826733, ls2Lo := 1153775471557, ls2Hi := 1153775471558 },
  { mNum := 1, mDen := 1, z12Lo := 707016607397, z12Hi := 707016607398, z20Lo := 530240031043, z20Hi := 530240031044, z21Lo := 530136462185, z21Hi := 530136462186, z22Lo := 530032918362, z22Hi := 530032918363, ls2Lo := 1060336258235, ls2Hi := 1060336258236 },
  { mNum := 3, mDen := 2, z12Lo := 369799033362, z12Hi := 369799033363, z20Lo := 139069565113, z20Hi := 139069565114, z21Lo := 139068913019, z21Hi := 139068913020, z22Lo := 139068260929, z22Hi := 139068260930, ls2Lo := 1016942693991, ls2Hi := 1016942693992 }
]

def table2 : List T2Row := [
  { nf := 1, pMax := 3, z1Num := 24, z1Den := 5, z1Lo := 4800000000000, z1Hi := 4800000000000, z2Num := 304, z2Den := 5, z2Lo := 60800000000000, z2Hi := 60800000000000, lsNum := 95, lsDen := 36, lsLo := 2638888888888, lsHi := 2638888888889 },
  { nf := 2, pMax := 5, z1Num := 4, z1Den := 1, z1Lo := 4000000000000, z1Hi := 4000000000000, z2Num := 632, z2Den := 21, z2Lo := 30095238095238, z2Hi := 30095238095239, lsNum := 79, lsDen := 42, lsLo := 1880952380952, lsHi := 1880952380953 },
  { nf := 3, pMax := 7, z1Num := 48, z1Den := 13, z1Lo := 3692307692307, z1Hi := 3692307692308, z2Num := 3232, z2Den := 143, z2Lo := 22601398601398, z2Hi := 22601398601399, lsNum := 1313, lsDen := 792, lsLo := 1657828282828, lsHi := 1657828282829 },
  { nf := 4, pMax := 9, z1Num := 60, z1Den := 17, z1Lo := 3529411764705, z1Hi := 3529411764706, z2Num := 328, z2Den := 17, z2Lo := 19294117647058, z2Hi := 19294117647059, lsNum := 697, lsDen := 450, lsLo := 1548888888888, lsHi := 1548888888889 }
]

def table3 : List T3Row := [
  { nc := 3, gNum := 1, gDen := 200, m := 3, kapNum := 313, kapDen := 450, kapLo := 695555555555, v1Hi := 138667022, c1Lo := 3605760000000000, v2Hi := 4348775, c2Lo := 114974922009600000 },
  { nc := 3, gNum := 1, gDen := 100, m := 3, kapNum := 151, kapDen := 450, kapLo := 335555555555, v1Hi := 287435615, c1Lo := 1739520000000000, v2Hi := 9014347, c2Lo := 55467134899200000 },
  { nc := 3, gNum := 1, gDen := 100, m := 4, kapNum := 187, kapDen := 400, kapLo := 467500000000, v1Hi := 36719012, c1Lo := 13616924444444444, v2Hi := 364360, c2Lo := 1372272250060800000 },
  { nc := 3, gNum := 1, gDen := 80, m := 4, kapNum := 23, kapDen := 80, kapLo := 287500000000, v1Hi := 59708306, c1Lo := 8374044444444444, v2Hi := 592480, c2Lo := 843910742016000000 },
  { nc := 4, gNum := 1, gDen := 100, m := 3, kapNum := 134, kapDen := 225, kapLo := 595555555555, v1Hi := 121462998, c1Lo := 4116480000000000, v2Hi := 3809235, c2Lo := 131259974860800000 },
  { nc := 4, gNum := 1, gDen := 100, m := 4, kapNum := 291, kapDen := 400, kapLo := 727500000000, v1Hi := 17697050, c1Lo := 28253297777777777, v2Hi := 175607, c2Lo := 2847281460019200000 },
  { nc := 6, gNum := 1, gDen := 100, m := 3, kapNum := 251, kapDen := 225, kapLo := 1115555555555, v1Hi := 43229859, c1Lo := 11566080000000000, v2Hi := 1355744, c2Lo := 368801347276800000 },
  { nc := 8, gNum := 1, gDen := 100, m := 3, kapNum := 368, kapDen := 225, kapLo := 1635555555555, v1Hi := 22114188, c1Lo := 22609920000000000, v2Hi := 693530, c2Lo := 720950309683200000 }
]

-- Check Table 1: ordering, Holder inequality zeta_2 >= zeta_1^2 (ls2 >= 1),
-- spectral cap m^2 * zeta_2 <= zeta_1, and sea-quark suppression z2_2 < z2_1 < z2_0.
def checkT1Row (r : T1Row) : Bool :=
  ilt 0 r.z12Lo && ile r.z12Lo r.z12Hi &&
  ilt 0 r.z22Lo && ile r.z22Lo r.z22Hi &&
  ilt r.z22Hi r.z21Lo && ile r.z21Lo r.z21Hi &&
  ilt r.z21Hi r.z20Lo && ile r.z20Lo r.z20Hi &&
  -- Holder lower bound: zeta_2 / zeta_1^2 >= 1
  ilt S r.ls2Lo && ile r.ls2Lo r.ls2Hi &&
  -- Spectral upper bound: m^2 * zeta_2 <= zeta_1
  ile (r.mNum * r.mNum * r.z22Lo) (r.mDen * r.mDen * r.z12Hi)

def checkAllT1 : List T1Row -> Bool
  | [] => true
  | r :: rs => checkT1Row r && checkAllT1 rs

-- Check quenched blow-up vs finite convergence at m = 1/100 (r0) vs chiral limits:
--   z2_0(1/100) > 3300 while z2_1(1/100) < 304/5 = 60.8 and z2_2(1/100) < 632/21
def checkQuenchedVsUnquenched : Bool :=
  match table1 with
  | r0 :: _ =>
    ilt (3300 * S) r0.z20Lo &&
    ilt (5 * r0.z21Hi) (304 * S) &&
    ilt (21 * r0.z22Hi) (632 * S)
  | _ => false

def checkT2Row (r : T2Row) : Bool :=
  ieq r.pMax (2 * r.nf + 1) &&
  -- Exact Nt=6 chiral zeta_1 = 12*(Nf+1)/(4*Nf+1)
  ieq (r.z1Num * (4 * r.nf + 1)) (r.z1Den * 12 * (r.nf + 1)) &&
  -- Exact Nt=6 chiral zeta_2 = 2*(Nf+1)/(4*Nf+1) * (108*(2*Nf+1)/(4*Nf-1) - 32)
  ieq (r.z2Num * (4 * r.nf + 1) * (4 * r.nf - 1))
      (r.z2Den * 2 * (r.nf + 1) * (108 * (2 * r.nf + 1) - 32 * (4 * r.nf - 1))) &&
  -- Exact LS2 = z2 / z1^2
  ieq (r.lsNum * r.z2Den * r.z1Num * r.z1Num) (r.lsDen * r.z2Num * r.z1Den * r.z1Den) &&
  ile (r.z1Lo * r.z1Den) (r.z1Num * S) && ile (r.z1Num * S) (r.z1Hi * r.z1Den) &&
  ile (r.z2Lo * r.z2Den) (r.z2Num * S) && ile (r.z2Num * S) (r.z2Hi * r.z2Den) &&
  ile (r.lsLo * r.lsDen) (r.lsNum * S) && ile (r.lsNum * S) (r.lsHi * r.lsDen)

def checkAllT2 : List T2Row -> Bool
  | [] => true
  | r :: rs => checkT2Row r && checkAllT2 rs

def checkT2Monotone : Bool :=
  match table2 with
  | [n1, n2, n3, n4] =>
    ilt n2.z2Hi n1.z2Lo && ilt n3.z2Hi n2.z2Lo && ilt n4.z2Hi n3.z2Lo &&
    ilt n2.lsHi n1.lsLo && ilt n3.lsHi n2.lsLo && ilt n4.lsHi n3.lsLo &&
    -- All strictly above theta=0 free limit 11/9
    ilt (11 * S) (9 * n4.lsLo)
  | _ => false

def checkT3Row (r : T3Row) : Bool :=
  let m2 := r.m * r.m
  let m6 := m2 * m2 * m2
  let m10 := m6 * m2 * m2
  let lhsKap := r.kapNum * (2 * r.gDen * m2)
  let rhsKap := r.kapDen * (r.nc * (r.gDen - 48 * r.gNum) * m2 - 2 * r.gDen * (r.m + 1))
  ilt 0 r.kapNum && ilt 0 r.kapDen && ieq lhsKap rhsKap &&
  ile (r.kapLo * r.kapDen) (r.kapNum * S) &&
  ile (27 * r.kapDen * S) (r.v1Hi * 128 * r.nc * m6 * r.kapNum) &&
  ile (r.c1Lo * 27 * r.kapDen) (64 * r.nc * m6 * r.kapNum * S) &&
  ile (3125 * r.kapDen * S) (r.v2Hi * 5832 * r.nc * m10 * r.kapNum) &&
  ile (r.c2Lo * 3125 * r.kapDen) (2916 * r.nc * m10 * r.kapNum * S)

def checkAllT3 : List T3Row -> Bool
  | [] => true
  | r :: rs => checkT3Row r && checkAllT3 rs

def checkLargeN : Bool :=
  match table3 with
  | [_, n3, _, _, n4, _, n6, n8] =>
    ilt n3.c1Lo n4.c1Lo && ilt n4.c1Lo n6.c1Lo && ilt n6.c1Lo n8.c1Lo &&
    ilt n3.c2Lo n4.c2Lo && ilt n4.c2Lo n6.c2Lo && ilt n6.c2Lo n8.c2Lo
  | _ => false

end DiracSpectralMomentsCerts


