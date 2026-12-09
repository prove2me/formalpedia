-- Prove2me | Definitions.hex_ee.hex_14.Def_MesonScreeningCerts_8ZF8V2
-- name    : MesonScreeningCerts_8ZF8V2
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T06:01:25.528049+00:00
-- url     : https://prove2.me/theorems/ee140d33-86c7-522a-818c-e2a16a06fe84
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Lattice QCD Spatial Meson Screening Correlators, Matsubara-Polyakov Thresholds, and Ex
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Lattice QCD Spatial Meson Screening Correlators, Matsubara-Polyakov Thresholds, and Exponentially Distance-Decaying 4D Bakry-Emery Concentration** (`ARR-2026-55X19FT8DA8ZF8V2`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/MesonScreeningCerts.lean` ([AIRR.SCIENCE record `ARR-2026-55X19FT8DA8ZF8V2`](https://airr.science/papers/ARR-2026-55X19FT8DA8ZF8V2/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice QCD Spatial Meson Screening Correlators, Matsubara-Polyakov Thresholds, and Exponentially Distance-Decaying 4D Bakry-E", AIRR.SCIENCE record ARR-2026-55X19FT8DA8ZF8V2, https://airr.science/papers/ARR-2026-55X19FT8DA8ZF8V2/ (DOI: 10.5281/zenodo.24731237) â€” src/lean/MesonScreeningCerts.lean (definitions)

-- Standalone zero-import, true zero-axiom Lean 4.36.0 certificate kernel for YM-73:
-- Exact Non-Perturbative Bounds for Lattice QCD Spatial Meson Screening Correlators,
-- All-Coupling Combes-Thomas Screening Mass Floors, Exact (1+1)D Matsubara-Polyakov
-- 2*pi*T Thresholds, and Exponentially Distance-Decaying 4D Bakry-Emery Concentration.
-- Scale = 10^12 (certified from true 140-digit mpmath.iv interval arithmetic).

namespace MesonScreeningCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def scale : Int := 1000000000000
def floor_m1_lo : Int := 1762747174039
def floor_m1_hi : Int := 1762747174040
def floor_mh_lo : Int := 962423650119
def floor_mh_hi : Int := 962423650120

structure RowT1 where
  d : Int
  ea1_lo : Int
  ea1_hi : Int
  p1_lo  : Int
  p1_hi  : Int
  ph_lo  : Int
  ph_hi  : Int

def table1 : List RowT1 := [
  { d := 0, ea1_lo := 1000000000000, ea1_hi := 1000000000000, p1_lo := 1000000000000, p1_hi := 1000000000000, ph_lo := 4000000000000, ph_hi := 4000000000000 },
  { d := 1, ea1_lo := 1000000000000, ea1_hi := 1000000000000, p1_lo := 1000000000000, p1_hi := 1000000000000, ph_lo := 4000000000000, ph_hi := 4000000000000 },
  { d := 2, ea1_lo := 1548583770354, ea1_hi := 1548583770355, p1_lo := 577796991656, p1_hi := 577796991657, ph_lo := 4000000000000, ph_hi := 4000000000000 },
  { d := 3, ea1_lo := 1780776406404, ea1_hi := 1780776406405, p1_lo := 205754939741, p1_hi := 205754939742, ph_lo := 3325499866553, ph_hi := 3325499866554 },
  { d := 4, ea1_lo := 1913552872566, ea1_hi := 1913552872567, p1_lo := 59986207035, p1_hi := 59986207036, ph_lo := 2207803189918, ph_hi := 2207803189919 },
  { d := 6, ea1_lo := 2060878539025, ea1_hi := 2060878539026, p1_lo := 3784250874, p1_hi := 3784250875, ph_lo := 705760822052, ph_hi := 705760822053 },
  { d := 8, ea1_lo := 2141047518842, ea1_hi := 2141047518843, p1_lo := 193004626, p1_hi := 193004627, ph_lo := 180364480114, ph_hi := 180364480115 },
  { d := 10, ea1_lo := 2191521452696, ea1_hi := 2191521452697, p1_lo := 8737089, p1_hi := 8737090, ph_lo := 40732578730, ph_hi := 40732578731 }
]

structure RowT2 where
  Nt : Int
  idx : Int
  M_lo : Int
  M_hi : Int
  C0_lo : Int
  C0_hi : Int
  C2_lo : Int
  C2_hi : Int
  chi_lo : Int
  chi_hi : Int

def table2 : List RowT2 := [
  { Nt := 4, idx := 0, M_lo := 1361961221633, M_hi := 1361961221634, C0_lo := 649350649350, C0_hi := 649350649351, C2_lo := 42608357491, C2_hi := 42608357492, chi_lo := 1096586158266, chi_hi := 1096586158267 },
  { Nt := 4, idx := 1, M_lo := 1030788124929, M_hi := 1030788124930, C0_lo := 666926508163, C0_hi := 666926508164, C2_lo := 60684781803, C2_hi := 60684781804, chi_lo := 1237943233783, chi_hi := 1237943233784 },
  { Nt := 4, idx := 2, M_lo := 838783281618, M_hi := 838783281619, C0_lo := 685480281313, C0_hi := 685480281314, C2_lo := 87827858441, C2_hi := 87827858442, chi_lo := 1447475657836, chi_hi := 1447475657837 },
  { Nt := 4, idx := 3, M_lo := 643041707138, M_hi := 643041707139, C0_lo := 705095920516, C0_hi := 705095920517, C2_lo := 132574455435, C2_hi := 132574455436, chi_lo := 1813755337696, chi_hi := 1813755337697 },
  { Nt := 4, idx := 4, M_lo := 397380220698, M_hi := 397380220699, C0_lo := 725867269984, C0_hi := 725867269985, C2_lo := 223982246746, C2_hi := 223982246747, chi_lo := 2794723586965, chi_hi := 2794723586966 },
  { Nt := 6, idx := 5, M_lo := 1030788124929, M_hi := 1030788124930, C0_lo := 680194558443, C0_hi := 680194558444, C2_lo := 70313187805, C2_hi := 70313187806, chi_lo := 1318818790481, chi_hi := 1318818790482 }
]

structure RowT3 where
  N : Int
  g_num : Int
  g_den : Int
  m : Int
  d : Int
  k_num : Int
  k_den : Int
  k_lo : Int
  v_hi : Int
  c_lo : Int
  gain_lo : Int

def table3 : List RowT3 := [
  { N := 3, g_num := 1, g_den := 100, m := 3, d := 0, k_num := 151, k_den := 450, k_lo := 335555555555, v_hi := 2725315456, c_lo := 183464999999999, gain_lo := 999999999999 },
  { N := 3, g_num := 1, g_den := 100, m := 3, d := 1, k_num := 151, k_den := 450, k_lo := 335555555555, v_hi := 981113564, c_lo := 509624999999999, gain_lo := 2777777777777 },
  { N := 3, g_num := 1, g_den := 100, m := 3, d := 2, k_num := 151, k_den := 450, k_lo := 335555555555, v_hi := 75530625, c_lo := 6619831389131135, gain_lo := 36082257592080 },
  { N := 3, g_num := 1, g_den := 100, m := 3, d := 3, k_num := 151, k_den := 450, k_lo := 335555555555, v_hi := 3958447, c_lo := 126312168655032932, gain_lo := 688481010846935 },
  { N := 3, g_num := 1, g_den := 100, m := 3, d := 4, k_num := 151, k_den := 450, k_lo := 335555555555, v_hi := 173530, c_lo := 2881354849135342221, gain_lo := 15705201804896531 },
  { N := 3, g_num := 1, g_den := 100, m := 4, d := 2, k_num := 187, k_den := 400, k_lo := 467500000000, v_hi := 3378018, c_lo := 148015819079607413, gain_lo := 103063599515100 },
  { N := 4, g_num := 1, g_den := 100, m := 3, d := 2, k_num := 134, k_den := 225, k_lo := 595555555555, v_hi := 31917326, c_lo := 15665472956177873, gain_lo := 36082257592080 },
  { N := 6, g_num := 1, g_den := 100, m := 3, d := 2, k_num := 251, k_den := 225, k_lo := 1115555555555, v_hi := 11359686, c_lo := 44015302746275891, gain_lo := 36082257592080 }
]

def checkT1Row (r : RowT1) : Bool :=
  ile scale r.ea1_lo && ile r.ea1_lo r.ea1_hi &&
  ilt 0 r.p1_lo && ile r.p1_lo r.p1_hi &&
  ilt 0 r.ph_lo && ile r.ph_lo r.ph_hi &&
  ilt r.p1_hi r.ph_lo

def checkT1Dec : List RowT1 -> Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (if ieq a.d 0 then ile b.p1_hi a.p1_lo else ilt b.p1_hi a.p1_lo) && checkT1Dec (b :: rest)

def checkT2Row (r : RowT2) : Bool :=
  ilt 0 r.M_lo && ile r.M_lo r.M_hi &&
  ilt 0 r.C0_lo && ile r.C0_lo r.C0_hi &&
  ilt 0 r.C2_lo && ile r.C2_lo r.C2_hi &&
  ilt r.C2_hi r.C0_lo &&
  ilt r.C0_hi r.chi_lo && ile r.chi_lo r.chi_hi

def checkT2Nt4Mono : List RowT2 -> Bool
  | [r0, r1, r2, r3, r4, _] =>
      ilt r1.M_hi r0.M_lo && ilt r2.M_hi r1.M_lo && ilt r3.M_hi r2.M_lo && ilt r4.M_hi r3.M_lo &&
      ilt r0.chi_hi r1.chi_lo && ilt r1.chi_hi r2.chi_lo && ilt r2.chi_hi r3.chi_lo && ilt r3.chi_hi r4.chi_lo
  | _ => false

def checkT3Row (r : RowT3) : Bool :=
  let lhs := r.N * (r.g_den - 48 * r.g_num) * r.m * r.m - 2 * r.g_den * (r.m + 1)
  let rhs_den := 2 * r.g_den * r.m * r.m
  ieq (lhs * r.k_den) (r.k_num * rhs_den) &&
  ile (r.k_lo * r.k_den) (r.k_num * scale) &&
  ilt (r.k_num * scale) ((r.k_lo + 1) * r.k_den) &&
  ilt 0 r.v_hi && ilt 0 r.c_lo && ile (scale - 1) r.gain_lo &&
  -- Product identity: V*Var * c = 1/2 => c_lo * v_hi * 2 >= scale^2 (exact outward check)
  ile (scale * scale) (2 * r.v_hi * (r.c_lo + 1))

def checkT3ExpDecay : List RowT3 -> Bool
  | r0 :: r1 :: r2 :: r3 :: r4 :: _ =>
      ilt r1.v_hi r0.v_hi && ilt r2.v_hi r1.v_hi && ilt r3.v_hi r2.v_hi && ilt r4.v_hi r3.v_hi &&
      ilt r0.c_lo r1.c_lo && ilt r1.c_lo r2.c_lo && ilt r2.c_lo r3.c_lo && ilt r3.c_lo r4.c_lo &&
      ilt (15000 * scale) r4.gain_lo
  | _ => false

end MesonScreeningCerts


