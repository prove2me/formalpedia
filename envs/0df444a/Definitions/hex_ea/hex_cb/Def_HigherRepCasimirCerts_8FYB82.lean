-- Prove2me | Definitions.hex_ea.hex_cb.Def_HigherRepCasimirCerts_8FYB82
-- name    : HigherRepCasimirCerts_8FYB82
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T04:33:04.800475+00:00
-- url     : https://prove2.me/theorems/eacbbf83-120d-5999-a6cd-552726e825e2
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Higher-Representation Polyakov Loops and Casimir Scaling in SU(N) Lattice Gauge Theory
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Higher-Representation Polyakov Loops and Casimir Scaling in SU(N) Lattice Gauge Theory: Character Inequalities, Universal 2D Sub-Casimir Scaling via Riccati Comparison, and 4D Dynkin-Bakry-Emery Concentration** (`ARR-2026-68C6CQ0EQJ8FYB82`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/HigherRepCasimirCerts.lean` ([AIRR.SCIENCE record `ARR-2026-68C6CQ0EQJ8FYB82`](https://airr.science/papers/ARR-2026-68C6CQ0EQJ8FYB82/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Higher-Representation Polyakov Loops and Casimir Scaling in SU(N) Lattice Gauge Theory: Character Inequalities, Universal 2D S", AIRR.SCIENCE record ARR-2026-68C6CQ0EQJ8FYB82, https://airr.science/papers/ARR-2026-68C6CQ0EQJ8FYB82/ (DOI: 10.5281/zenodo.24669116) â€” src/lean/HigherRepCasimirCerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 certificate kernel for YM-54
-- Higher-Representation Polyakov Loops and Casimir Scaling in SU(N) Lattice Gauge Theory

namespace HigherRepCasimirCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def scale : Int := 1000000000000

structure Row1 where
  row : Nat
  N : Nat
  pa_min_lo : Int
  ca_cf_lo : Int
  ca_cf_hi : Int
  cs2_cf_lo : Int
  ca2_cf_lo : Int

structure Row2 where
  row : Nat
  two_j : Nat
  sig_half_lo : Int
  sig_half_hi : Int
  sig_j_lo : Int
  sig_j_hi : Int
  R_lo : Int
  R_hi : Int

structure Row3 where
  row : Nat
  N : Nat
  N_tau : Nat
  N_f : Nat
  kap_lo : Int
  v_var_hi : Int
  v_cov_hi : Int
  c_R_lo : Int

def table1 : List Row1 := [
  { row := 1, N := 2, pa_min_lo := (-333333333334), ca_cf_lo := 2666666666666, ca_cf_hi := 2666666666667, cs2_cf_lo := 2666666666666, ca2_cf_lo := 0 },
  { row := 2, N := 3, pa_min_lo := (-125000000000), ca_cf_lo := 2250000000000, ca_cf_hi := 2250000000000, cs2_cf_lo := 2500000000000, ca2_cf_lo := 1000000000000 },
  { row := 3, N := 4, pa_min_lo := (-66666666667), ca_cf_lo := 2133333333333, ca_cf_hi := 2133333333334, cs2_cf_lo := 2399999999999, ca2_cf_lo := 1333333333333 },
  { row := 4, N := 5, pa_min_lo := (-41666666667), ca_cf_lo := 2083333333333, ca_cf_hi := 2083333333334, cs2_cf_lo := 2333333333333, ca2_cf_lo := 1500000000000 },
  { row := 5, N := 6, pa_min_lo := (-28571428572), ca_cf_lo := 2057142857142, ca_cf_hi := 2057142857143, cs2_cf_lo := 2285714285714, ca2_cf_lo := 1599999999999 },
  { row := 6, N := 8, pa_min_lo := (-15873015874), ca_cf_lo := 2031746031746, ca_cf_hi := 2031746031747, cs2_cf_lo := 2222222222222, ca2_cf_lo := 1714285714285 },
  { row := 7, N := 10, pa_min_lo := (-10101010102), ca_cf_lo := 2020202020202, ca_cf_hi := 2020202020203, cs2_cf_lo := 2181818181818, ca2_cf_lo := 1777777777777 },
  { row := 8, N := 12, pa_min_lo := (-6993006994), ca_cf_lo := 2013986013986, ca_cf_hi := 2013986013987, cs2_cf_lo := 2153846153846, ca2_cf_lo := 1818181818181 }
]

def table2 : List Row2 := [
  { row := 1, two_j := 2, sig_half_lo := 2089751076550, sig_half_hi := 2089751076551, sig_j_lo := 4579836435221, sig_j_hi := 4579836435222, R_lo := 821838869939, R_hi := 821838869940 },
  { row := 2, two_j := 2, sig_half_lo := 836723306231, sig_half_hi := 836723306232, sig_j_lo := 2011819181300, sig_j_hi := 2011819181301, R_lo := 901650745675, R_hi := 901650745676 },
  { row := 3, two_j := 2, sig_half_lo := 329420345843, sig_half_hi := 329420345844, sig_j_lo := 856778411003, sig_j_hi := 856778411004, R_lo := 975325016138, R_hi := 975325016139 },
  { row := 4, two_j := 3, sig_half_lo := 836723306231, sig_half_hi := 836723306232, sig_j_lo := 3445400490206, sig_j_hi := 3445400490207, R_lo := 823545959469, R_hi := 823545959470 },
  { row := 5, two_j := 3, sig_half_lo := 329420345843, sig_half_hi := 329420345844, sig_j_lo := 1561088133438, sig_j_hi := 1561088133439, R_lo := 947778820061, R_hi := 947778820062 },
  { row := 6, two_j := 4, sig_half_lo := 329420345843, sig_half_hi := 329420345844, sig_j_lo := 2422771958347, sig_j_hi := 2422771958348, R_lo := 919331482145, R_hi := 919331482146 }
]

def table3 : List Row3 := [
  { row := 1, N := 3, N_tau := 4, N_f := 0, kap_lo := 779999999999, v_var_hi := 1709401709402, v_cov_hi := 2564102564103, c_R_lo := 292499999999 },
  { row := 2, N := 3, N_tau := 4, N_f := 0, kap_lo := 779999999999, v_var_hi := 3846153846154, v_cov_hi := 2564102564103, c_R_lo := 129999999999 },
  { row := 3, N := 3, N_tau := 4, N_f := 0, kap_lo := 779999999999, v_var_hi := 4273504273505, v_cov_hi := 2564102564103, c_R_lo := 116999999999 },
  { row := 4, N := 3, N_tau := 4, N_f := 2, kap_lo := 418888888888, v_var_hi := 7161803713528, v_cov_hi := 4774535809019, c_R_lo := 69814814814 },
  { row := 5, N := 4, N_tau := 4, N_f := 0, kap_lo := 1040000000000, v_var_hi := 2051282051283, v_cov_hi := 1404416814116, c_R_lo := 243749999999 },
  { row := 6, N := 4, N_tau := 4, N_f := 0, kap_lo := 1040000000000, v_var_hi := 1282051282052, v_cov_hi := 1404416814116, c_R_lo := 389999999999 },
  { row := 7, N := 6, N_tau := 4, N_f := 2, kap_lo := 1119999999999, v_var_hi := 1224489795919, v_cov_hi := 853734720954, c_R_lo := 408333333333 },
  { row := 8, N := 8, N_tau := 4, N_f := 2, kap_lo := 1639999999999, v_var_hi := 619434765777, v_cov_hi := 434571125061, c_R_lo := 807187499999 }
]

def checkRow1 (r : Row1) : Bool :=
  ilt r.pa_min_lo 0 && ilt (2 * scale) r.ca_cf_lo && ile r.ca_cf_lo r.ca_cf_hi &&
  ilt (2 * scale) r.cs2_cf_lo && ile 0 r.ca2_cf_lo && ilt r.ca2_cf_lo (2 * scale)

-- Strict sub-Casimir scaling 3/(2(j+1)) < R_j(beta) < 1, i.e., 3*scale < (two_j + 2)*R_lo
def checkRow2 (r : Row2) : Bool :=
  ilt 0 r.sig_half_lo && ile r.sig_half_lo r.sig_half_hi &&
  ilt r.sig_half_hi r.sig_j_lo && ile r.sig_j_lo r.sig_j_hi &&
  ilt (3 * scale) ((Int.ofNat r.two_j + 2) * r.R_lo) &&
  ile r.R_lo r.R_hi && ilt r.R_hi scale

def checkRow3 (r : Row3) : Bool :=
  ilt 0 r.kap_lo && ilt 0 r.v_var_hi && ilt 0 r.v_cov_hi && ilt 0 r.c_R_lo

def allCheck1 : Bool := table1.all checkRow1
def allCheck2 : Bool := table2.all checkRow2
def allCheck3 : Bool := table3.all checkRow3

-- Strict 2D monotonicity of R_1(beta) as beta increases (rows 1 -> 2 -> 3):
def r1Monotone : Bool :=
  ilt 821838869940 901650745675 && ilt 901650745676 975325016138

-- Strict 4D large-N decay of V_s Var(P_A) and growth of Herbst rate c_A (rows 7 -> 8):
def largeNDecay : Bool :=
  ilt 619434765777 1224489795919 && ilt 434571125061 853734720954 && ilt 408333333333 807187499999

end HigherRepCasimirCerts


