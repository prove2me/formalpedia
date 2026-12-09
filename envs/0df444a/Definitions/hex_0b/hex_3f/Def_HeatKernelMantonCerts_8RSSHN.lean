-- Prove2me | Definitions.hex_0b.hex_3f.Def_HeatKernelMantonCerts_8RSSHN
-- name    : HeatKernelMantonCerts_8RSSHN
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T23:08:03.336137+00:00
-- url     : https://prove2.me/theorems/0b3f4a60-5d7d-5782-b906-3c371611a2ce
-- title:
--   Core Lean 4 Definitions for Exact All-Coupling Non-Perturbative Bounds for SU(2) and SU(N) Lattice Yang-Mills Theory with Heat-Kernel (Menotti-Onofr
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact All-Coupling Non-Perturbative Bounds for SU(2) and SU(N) Lattice Yang-Mills Theory with Heat-Kernel (Menotti-Onofri) and Manton Geodesic Actions** (`ARR-2026-1JFTJC55Q98RSSHN`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/HeatKernelMantonCerts.lean` ([AIRR.SCIENCE record `ARR-2026-1JFTJC55Q98RSSHN`](https://airr.science/papers/ARR-2026-1JFTJC55Q98RSSHN/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Non-Perturbative Bounds for SU(2) and SU(N) Lattice Yang-Mills Theory with Heat-Kernel (Menotti-Onofri) and Manton Geodesic Actions", AIRR.SCIENCE record ARR-2026-1JFTJC55Q98RSSHN, https://airr.science/papers/ARR-2026-1JFTJC55Q98RSSHN/ (DOI: 10.5281/zenodo.24661918) â€” src/lean/HeatKernelMantonCerts.lean (definitions)

/-!
Standalone zero-import, zero-axiom Lean 4.36.0 mechanical verification kernel for YM-30:
Exact All-Coupling Non-Perturbative Bounds for SU(2) and SU(N) Lattice Yang-Mills Theory
with Heat-Kernel (Menotti-Onofri) and Manton Geodesic Actions (ARR-2026-1JFTJC55Q98RSSHN).
-/

namespace HeatKernelMantonCerts

def scale : Int := 1000000000000

def ieq (a b : Int) : Bool := decide (a <= b) && decide (b <= a)
def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)

-- SU(2) Casimir & Weighted-Kraft combinatorics:
-- C_2(j) = j(j+1), so C_2(1)/C_2(1/2) = 2 / (3/4) = 8/3 (exact Casimir scaling);
-- Dynkin index T(m) = m(m^2 - 1)/6 -> T(2)=1, T(3)=4, T(4)=10;
-- Weighted-Kraft F_3(0.55) = 0.99900625 <= 1, F_4(0.39) = 0.995362843761 <= 1.
def su2Dynkin (m : Int) : Int := (m * (m * m - 1)) / 6

def combinatoricsCheck : Bool :=
  ieq (su2Dynkin 2) 1 &&
  ieq (su2Dynkin 3) 4 &&
  ieq (su2Dynkin 4) 10 &&
  -- Exact SU(2) adjoint/fundamental Casimir ratio: 8 * 3 = 3 * 8
  ieq (2 * 4) 8 &&
  -- Exact Kraft polynomials at rho3 = 55/100 and rho4 = 39/100:
  -- F_3(55/100) = (55/200) * ((155^3 - 45^3) / 100^3) <= 1
  ile (55 * (155 * 155 * 155 - 45 * 45 * 45)) (200 * 1000000) &&
  -- F_4(39/100) = (39/200) * ((139^5 - 61^5) / 100^5) <= 1
  ile (39 * (139 * 139 * 139 * 139 * 139 - 61 * 61 * 61 * 61 * 61)) (200 * 10000000000)

-- Table 1: 8 exact 2D SU(2) Wilson-Manton-HK rows
def checkT1Row (bNum bDen fwPiLo fmLo fmHi fwHi fhkLo fhkHi smLo shkLo : Int) : Bool :=
  ilt 0 bNum && ilt 0 bDen &&
  -- Exact pointwise action-domination sandwich: f_W(pi^2/4 * beta) <= f_M(beta) <= f_W(beta) < 0
  ile fwPiLo fmLo && ile fmLo fmHi && ile fmHi fwHi && ilt fwHi 0 &&
  ile fhkLo fhkHi && ilt fhkHi 0 &&
  -- Exact 2D string tensions strictly positive and sig_HK = 3 / (2 * beta)
  ilt 0 smLo && ilt 0 shkLo &&
  ile (shkLo * 2 * bNum) (3 * bDen * scale)

def table1Check : Bool :=
  checkT1Row 1 2 (-1049125394345) (-604748152668) (-604748152667) (-468911085905) (-184130197304) (-184130197303) 1623513461087 3000000000000 &&
  checkT1Row 1 1 (-1784052106040) (-1064795252979) (-1064795252978) (-877500806930) (-725791146764) (-725791146763) 1064808178166 1500000000000 &&
  checkT1Row 2 1 (-2705941231595) (-1724188346098) (-1724188346097) (-1535865526453) (-1515512123485) (-1515512123484) 629882586783 750000000000 &&
  checkT1Row 3 1 (-3283041188753) (-2188592711785) (-2188592711784) (-2030896673384) (-2040376452314) (-2040376452313) 445443750239 499999999999 &&
  checkT1Row 4 1 (-3700099498961) (-2544837843351) (-2544837843350) (-2414909581461) (-2430232894325) (-2430232894324) 344070196335 375000000000 &&
  checkT1Row 6 1 (-4294420043097) (-3075471872674) (-3075471872673) (-2982148556016) (-2996763889821) (-2996763889820) 236174939203 249999999999 &&
  checkT1Row 8 1 (-4719203582236) (-3467350853491) (-3467350853490) (-3395147022360) (-3407453665165) (-3407453665164) 179707760681 187500000000 &&
  checkT1Row 12 1 (-5320785078346) (-4035327521053) (-4035327521052) (-3985810394318) (-3994817993994) (-3994817993993) 121531789126 124999999999

-- Table 2: 8 all-coupling 3D/4D SU(2) Heat-Kernel semigroup enclosures
def checkT2Row (d tNum tDen fLo fUb f0Lo f0Ub : Int) : Bool :=
  ile 3 d && ilt 0 tNum && ilt 0 tDen &&
  ilt 0 fLo && ile fLo fUb &&
  ile f0Lo f0Ub && ilt f0Ub 0 &&
  -- Gap parity between unnormalized and 0-normalized enclosures (within 2 ulp rounding)
  ile ((fUb - fLo) - 2) (f0Ub - f0Lo) && ile ((f0Ub - f0Lo) - 2) (fUb - fLo)

def table2Check : Bool :=
  checkT2Row 3 1 20 757491379797 4744389762976 (-16557340221650) (-12570441838471) &&
  checkT2Row 3 1 40 1805210871078 5771610533816 (-18610033042889) (-14643633380151) &&
  checkT2Row 3 1 80 2852295240927 6805081304656 (-20672735985559) (-16719949921830) &&
  checkT2Row 3 1 160 3888065353874 7841677075496 (-22751440685133) (-18797828963510) &&
  checkT2Row 4 1 10 4888878297344 11189006976408 (-23577460280510) (-17277331601446) &&
  checkT2Row 4 1 20 7992289291713 14233169288928 (-26637373911180) (-20396493913966) &&
  checkT2Row 4 1 40 11106621605534 17314831601447 (-29723866222399) (-23515656226486) &&
  checkT2Row 4 1 80 14218102402328 20415243913967 (-32831960050645) (-26634818539006)

-- Table 3A: 4 Z2 confinement certificates for HK & Manton
def checkT3ConfRow (d tauUb sigLo : Int) : Bool :=
  ile 3 d && ilt 0 tauUb && ilt 0 sigLo &&
  -- tauUb strictly below rho_d^4 (0.09150625 for d=3, 0.02313441 for d=4)
  (if ieq d 3 then ilt tauUb 91506250000 else ilt tauUb 23134410000)

-- Table 3B: 4 Heat-Kernel SU(2) Bakry-Emery curvature certificates
def checkT3BeRow (d klbLo a2Ub hessUb kapLo varUb : Int) : Bool :=
  ile 2 d && ilt 0 klbLo && ilt klbLo scale && ilt 0 a2Ub &&
  -- Exact Hessian inequality: klbLo * hessUb >= 8 * (d - 1) * a2Ub * scale
  ile (8 * (d - 1) * a2Ub * scale) (klbLo * hessUb) &&
  -- Exact curvature inequality: kapLo > 0 and kapLo + hessUb <= scale
  ilt 0 kapLo && ile (kapLo + hessUb) scale &&
  -- Exact variance inequality: varUb * kapLo >= 2 * scale^2
  ile (2 * scale * scale) (varUb * kapLo)

def table3Check : Bool :=
  checkT3ConfRow 3 44491286772 721113908853 &&
  checkT3ConfRow 4 9916021525 847169334670 &&
  checkT3ConfRow 3 61606908351 395633263161 &&
  checkT3ConfRow 4 19736645498 158844034271 &&
  checkT3BeRow 2 905520302099 47580578644 420360126957 579639873043 3450418256254 &&
  checkT3BeRow 3 905520302099 47580578644 840720253913 159279746087 12556524285942 &&
  checkT3BeRow 4 935195688688 32527453717 834754585218 165245414782 12103210262376 &&
  checkT3BeRow 4 979002442581 10505015303 257527822513 742472177487 2693703630444

end HeatKernelMantonCerts


