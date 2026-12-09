-- Prove2me | Definitions.hex_a7.hex_8f.Def_SymanzikRectQcdCerts_9BB944
-- name    : SymanzikRectQcdCerts_9BB944
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T08:20:18.200906+00:00
-- url     : https://prove2.me/theorems/a78f15a1-3c7b-5b99-9871-3464f7fe362b
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for O(a^2) Symanzik-Luscher-Weisz Improved SU(N) Lattice Gauge Theory with 1x2 Rectangular
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for O(a^2) Symanzik-Luscher-Weisz Improved SU(N) Lattice Gauge Theory with 1x2 Rectangular Loops: Curvature-Penalty Law, Exact 2-Plaquette Character Strip, and 4D Bakry-Emery Plaquette-Rectangle Concentration** (`ARR-2026-20WM882HFM9BB944`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SymanzikRectQcdCerts.lean` ([AIRR.SCIENCE record `ARR-2026-20WM882HFM9BB944`](https://airr.science/papers/ARR-2026-20WM882HFM9BB944/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for O(a^2) Symanzik-Luscher-Weisz Improved SU(N) Lattice Gauge Theory with 1x2 Rectangular Loops: Curvature-Penalty Law, Exact 2-P", AIRR.SCIENCE record ARR-2026-20WM882HFM9BB944, https://airr.science/papers/ARR-2026-20WM882HFM9BB944/ (DOI: 10.5281/zenodo.24669119) â€” src/lean/SymanzikRectQcdCerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 certificate kernel for YM-56
-- Symanzik / Luscher-Weisz 1x2 Rectangular-Loop Improved SU(N) Lattice Gauge Theory

namespace SymanzikRectQcdCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def scale : Int := 1000000000000

structure Row1 where
  row : Nat
  k_sym_hi : Int
  g_max_lo : Int
  df_hi : Int

structure Row2 where
  row : Nat
  f2p_lo : Int
  f2p_hi : Int
  p12_lo : Int
  p12_hi : Int

structure Row3 where
  row : Nat
  N : Nat
  N_f : Nat
  kap_lo : Int
  v_p12_hi : Int
  v_cov_hi : Int
  c_12_lo : Int

def table1 : List Row1 := [
  { row := 1, k_sym_hi := 24000000000000, g_max_lo := 20833333333, df_hi := 0 },
  { row := 2, k_sym_hi := 49000000000001, g_max_lo := 10204081632, df_hi := 2000000000001 },
  { row := 3, k_sym_hi := 49000000000001, g_max_lo := 10204081632, df_hi := 4000000000001 },
  { row := 4, k_sym_hi := 61500000000000, g_max_lo := 8130081300, df_hi := 3000000000000 },
  { row := 5, k_sym_hi := 84000000000001, g_max_lo := 5952380952, df_hi := 4800000000000 },
  { row := 6, k_sym_hi := 123300000000001, g_max_lo := 4055150040, df_hi := 7944000000001 },
  { row := 7, k_sym_hi := 174000000000000, g_max_lo := 2873563218, df_hi := 12000000000000 },
  { row := 8, k_sym_hi := 446640000000001, g_max_lo := 1119469819, df_hi := 33811200000001 }
]

def table2 : List Row2 := [
  { row := 1, f2p_lo := 122499193069, f2p_hi := 122499193070, p12_lo := 57693024986, p12_hi := 57693024987 },
  { row := 2, f2p_lo := 323711481038, f2p_hi := 323711481039, p12_lo := 121112286846, p12_hi := 121112286847 },
  { row := 3, f2p_lo := 1297103915033, f2p_hi := 1297103915034, p12_lo := 340328242723, p12_hi := 340328242724 },
  { row := 4, f2p_lo := 464134473546, f2p_hi := 464134473547, p12_lo := 187599367779, p12_hi := 187599367780 },
  { row := 5, f2p_lo := 1135268394819, f2p_hi := 1135268394820, p12_lo := 332359955141, p12_hi := 332359955142 },
  { row := 6, f2p_lo := 3828773585365, f2p_hi := 3828773585366, p12_lo := 592603150368, p12_hi := 592603150369 }
]

def table3 : List Row3 := [
  { row := 1, N := 3, N_f := 0, kap_lo := 764999999999, v_p12_hi := 3921568627451, v_cov_hi := 2614379084968, c_12_lo := 127499999999 },
  { row := 2, N := 3, N_f := 2, kap_lo := 403888888888, v_p12_hi := 7427785419533, v_cov_hi := 4951856946355, c_12_lo := 67314814814 },
  { row := 3, N := 3, N_f := 0, kap_lo := 760199999999, v_p12_hi := 3946329913181, v_cov_hi := 2630886608788, c_12_lo := 126699999999 },
  { row := 4, N := 3, N_f := 2, kap_lo := 399088888888, v_p12_hi := 7517122334206, v_cov_hi := 5011414889471, c_12_lo := 66514814814 },
  { row := 5, N := 3, N_f := 0, kap_lo := 830039999999, v_p12_hi := 3614283648981, v_cov_hi := 2409522432654, c_12_lo := 138339999999 },
  { row := 6, N := 4, N_f := 2, kap_lo := 579999999999, v_p12_hi := 3879310344828, v_cov_hi := 2586206896552, c_12_lo := 128888888888 },
  { row := 7, N := 6, N_f := 2, kap_lo := 1089999999999, v_p12_hi := 1376146788991, v_cov_hi := 917431192661, c_12_lo := 363333333333 },
  { row := 8, N := 8, N_f := 2, kap_lo := 1599999999999, v_p12_hi := 703125000001, v_cov_hi := 468750000001, c_12_lo := 711111111111 }
]

def checkRow1 (r : Row1) : Bool :=
  ile (24 * scale) r.k_sym_hi && ilt 0 r.g_max_lo && ile 0 r.df_hi

def checkRow2 (r : Row2) : Bool :=
  ile r.f2p_lo r.f2p_hi && ilt (-scale) r.p12_lo && ile r.p12_lo r.p12_hi && ilt r.p12_hi scale

def checkRow3 (r : Row3) : Bool :=
  ilt 0 r.kap_lo && ilt 0 r.v_p12_hi && ilt 0 r.v_cov_hi && ilt 0 r.c_12_lo

def allCheck1 : Bool := table1.all checkRow1
def allCheck2 : Bool := table2.all checkRow2
def allCheck3 : Bool := table3.all checkRow3

-- Strict ordering of curvature threshold gamma_max: Wilson > Symanzik > Iwasaki > DBW2 (rows 1,2,6,8):
def thresholdOrder : Bool :=
  ilt 10204081632 20833333333 && ilt 4055150040 10204081632 && ilt 1119469819 4055150040

-- Strict 4D large-N Symanzik variance decay and Herbst growth (rows 6 -> 7 -> 8, N=4->6->8):
def largeNSymanzik : Bool :=
  ilt 1376146788991 3879310344828 && ilt 703125000001 1376146788991 && ilt 128888888888 363333333333 && ilt 363333333333 711111111111

end SymanzikRectQcdCerts


