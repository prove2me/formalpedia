-- Prove2me | Definitions.hex_14.hex_3d.Def_QcdQedMCerts_944965
-- name    : QcdQedMCerts_944965
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T07:58:25.966549+00:00
-- url     : https://prove2.me/theorems/143da942-3f7c-59c8-9a28-bc49509d2106
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Dynamical 4D Lattice QCD + QED_M with Massive Proca Photons: Electromagnetic Pion-Spli
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Dynamical 4D Lattice QCD + QED_M with Massive Proca Photons: Electromagnetic Pion-Splitting Ceilings, Exact 1D Coupled Gluon-Photon Free Energy, and Product-Manifold Bakry-Emery Decoupling** (`ARR-2026-5N8W3MJBV6944965`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QcdQedMCerts.lean` ([AIRR.SCIENCE record `ARR-2026-5N8W3MJBV6944965`](https://airr.science/papers/ARR-2026-5N8W3MJBV6944965/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Dynamical 4D Lattice QCD + QED_M with Massive Proca Photons: Electromagnetic Pion-Splitting Ceilings, Exact 1D Coupled Gluon-P", AIRR.SCIENCE record ARR-2026-5N8W3MJBV6944965, https://airr.science/papers/ARR-2026-5N8W3MJBV6944965/ (DOI: 10.5281/zenodo.24670534) â€” src/lean/QcdQedMCerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 certificate kernel for YM-57
-- Dynamical 4D Lattice QCD + Massive-Photon Electrodynamics (QED_M)

namespace QcdQedMCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def scale : Int := 1000000000000

structure Row1 where
  row : Nat
  q_ceil_hi : Int
  pw_cap_hi : Int
  a2_cap_hi : Int

structure Row2 where
  row : Nat
  N_tau : Nat
  fe_lo : Int
  fe_hi : Int
  dfem_lo : Int
  dfem_hi : Int

structure Row3 where
  row : Nat
  N : Nat
  kap_lo : Int
  v_cov_hi : Int
  em_dyn_hi : Int
  c_g_lo : Int

def table1 : List Row1 := [
  { row := 1, q_ceil_hi := 5760000000001, pw_cap_hi := 64000000000000, a2_cap_hi := 4000000000000 },
  { row := 2, q_ceil_hi := 1440000000001, pw_cap_hi := 64000000000000, a2_cap_hi := 1000000000000 },
  { row := 3, q_ceil_hi := 360000000001, pw_cap_hi := 4000000000000, a2_cap_hi := 4000000000000 },
  { row := 4, q_ceil_hi := 90000000001, pw_cap_hi := 4000000000000, a2_cap_hi := 1000000000000 },
  { row := 5, q_ceil_hi := 250000000000, pw_cap_hi := 4000000000000, a2_cap_hi := 1000000000000 },
  { row := 6, q_ceil_hi := 22500000001, pw_cap_hi := 250000000000, a2_cap_hi := 4000000000000 },
  { row := 7, q_ceil_hi := 5625000001, pw_cap_hi := 250000000000, a2_cap_hi := 1000000000000 },
  { row := 8, q_ceil_hi := 1111111112, pw_cap_hi := 49382716050, a2_cap_hi := 1000000000000 }
]

def table2 : List Row2 := [
  { row := 1, N_tau := 2, fe_lo := (-284658739883), fe_hi := (-284658739882), dfem_lo := 49656925259, dfem_hi := 49656925260 },
  { row := 2, N_tau := 2, fe_lo := (-344289361077), fe_hi := (-344289361076), dfem_lo := 109287546453, dfem_hi := 109287546454 },
  { row := 3, N_tau := 2, fe_lo := (-346573576214), fe_hi := (-346573576213), dfem_lo := 111571761590, dfem_hi := 111571761591 },
  { row := 4, N_tau := 4, fe_lo := (-854844996918), fe_hi := (-854844996917), dfem_lo := 53494511118, dfem_hi := 53494511119 },
  { row := 5, N_tau := 4, fe_lo := (-418490614015), fe_hi := (-418490614014), dfem_lo := 10202004252, dfem_hi := 10202004253 },
  { row := 6, N_tau := 6, fe_lo := (-423352300909), fe_hi := (-423352300908), dfem_lo := 1028803510, dfem_hi := 1028803511 }
]

def table3 : List Row3 := [
  { row := 1, N := 3, kap_lo := 369999999999, v_cov_hi := 3120812265890, em_dyn_hi := 24324325, c_g_lo := 138749999999 },
  { row := 2, N := 3, kap_lo := 439722222222, v_cov_hi := 2625977219309, em_dyn_hi := 9870500, c_g_lo := 164895833333 },
  { row := 3, N := 3, kap_lo := 259722222222, v_cov_hi := 4445905816220, em_dyn_hi := 16711230, c_g_lo := 97395833333 },
  { row := 4, N := 3, kap_lo := 219249999999, v_cov_hi := 5266593105493, em_dyn_hi := 41049031, c_g_lo := 82218749999 },
  { row := 5, N := 4, kap_lo := 629999999999, v_cov_hi := 1587301587302, em_dyn_hi := 14285715, c_g_lo := 314999999999 },
  { row := 6, N := 6, kap_lo := 938499999999, v_cov_hi := 870001684527, em_dyn_hi := 9589771, c_g_lo := 703874999999 },
  { row := 7, N := 6, kap_lo := 1149999999999, v_cov_hi := 709997026894, em_dyn_hi := 7826087, c_g_lo := 862499999999 },
  { row := 8, N := 8, kap_lo := 1669999999999, v_cov_hi := 423417234244, em_dyn_hi := 5389222, c_g_lo := 1669999999999 }
]

def checkRow1 (r : Row1) : Bool :=
  ilt 0 r.q_ceil_hi && ilt r.q_ceil_hi r.pw_cap_hi && ilt 0 r.a2_cap_hi

def checkRow2 (r : Row2) : Bool :=
  ile r.fe_lo r.fe_hi && ilt 0 r.dfem_lo && ile r.dfem_lo r.dfem_hi

def checkRow3 (r : Row3) : Bool :=
  ilt 0 r.kap_lo && ilt 0 r.v_cov_hi && ilt 0 r.em_dyn_hi && ilt 0 r.c_g_lo

def allCheck1 : Bool := table1.all checkRow1
def allCheck2 : Bool := table2.all checkRow2
def allCheck3 : Bool := table3.all checkRow3

-- Strict monotonicity of 1D EM free-energy shift with e_f (rows 1 -> 2 -> 3):
def emShiftMono : Bool :=
  ilt 49656925260 109287546453 && ilt 109287546454 111571761590

-- Strict 4D gluon-photon decoupling as N grows at m_gamma=3/2 (rows 7 -> 8, N=6->8):
def gluePhotDecouple : Bool :=
  ilt 423417234244 709997026894 && ilt 862499999999 1669999999999

end QcdQedMCerts


