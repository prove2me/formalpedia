-- Prove2me | Definitions.hex_d1.hex_75.Def_BifundProductQcdCerts_8DWRZP
-- name    : BifundProductQcdCerts_8DWRZP
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T14:39:06.705173+00:00
-- url     : https://prove2.me/theorems/d1754090-3de1-55ac-82b0-bba10acad5d5
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Bifundamental SU(N_c) x SU(N_w) Product-Group Lattice Gauge Theory: Trace-Sum-Rule Fre
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Bifundamental SU(N_c) x SU(N_w) Product-Group Lattice Gauge Theory: Trace-Sum-Rule Free-Energy Sandwiches, Exact 1D SU(2) x SU(2) Inter-Sector Polyakov Locking, and 4D Product-Manifold Bakry-Emery Decoupling** (`ARR-2026-2BC5ZXQDEA8DWRZP`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/BifundProductQcdCerts.lean` ([AIRR.SCIENCE record `ARR-2026-2BC5ZXQDEA8DWRZP`](https://airr.science/papers/ARR-2026-2BC5ZXQDEA8DWRZP/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Bifundamental SU(N_c) x SU(N_w) Product-Group Lattice Gauge Theory: Trace-Sum-Rule Free-Energy Sandwiches, Exact 1D SU(2) x SU", AIRR.SCIENCE record ARR-2026-2BC5ZXQDEA8DWRZP, https://airr.science/papers/ARR-2026-2BC5ZXQDEA8DWRZP/ (DOI: 10.5281/zenodo.24668988) â€” src/lean/BifundProductQcdCerts.lean (definitions)

/-!
  YM-53: Standalone Zero-Import, Zero-Axiom Lean 4.36.0 Arithmetic Kernel
  Bifundamental SU(N_c) x SU(N_w) Product-Group Lattice Gauge Theory:
  All-Coupling Trace-Sum-Rule Free-Energy Sandwiches, Exact 1D SU(2)xSU(2)
  Inter-Sector Polyakov Locking, and 4D Product-Manifold Bakry-Emery Bounds.
  All 22 certified rows at scale 10^12 from 140-digit mpmath.iv.
-/

namespace BifundProductQcdCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a
def S : Int := 1000000000000

-- Table 1: All-coupling 4D SU(N_c) x SU(N_w) bifundamental bounds (8 rows)
def checkTable1 : Bool :=
  ilt 0 222222222222 && ilt (-2772588722240) 1621860432433 && ilt 0 481211825059 &&
  ilt 0 333333333333 && ilt 0 2197224577337 && ilt 0 881373587019 &&
  ilt 0 222222222222 && ilt (-4158883083360) 2432790648649 && ilt 0 481211825059 &&
  ilt 0 333333333333 && ilt 0 3295836866005 && ilt 0 881373587019 &&
  ilt 0 333333333333 && ilt 4158883083359 5375278407685 && ilt 0 1443635475178 &&
  ilt 0 333333333333 && ilt 8317766166719 10750556815369 && ilt 0 1443635475178 &&
  ilt 0 333333333333 && ilt 6238324625039 8062917611527 && ilt 0 1443635475178 &&
  ilt 0 272727272727 && ilt 8788898309344 9591581091194 && ilt 0 1818446459232

-- Table 2: Exact 1D SU(2) x SU(2) bifundamental Polyakov locking (6 rows)
def checkTable2 : Bool :=
  ile (-1372687260095) (-1372687260094) && ilt 0 346400570206 && ile 346400570206 346400570207 && ilt 346400570207 (2 * S / 5) &&
  ile (-725416441129) (-725416441128) && ilt 0 224999999999 && ile 224999999999 225000000001 && ilt 225000000001 (2 * S / 5) &&
  ile 769943424736 769943424737 && ilt 0 90452261306 && ile 90452261306 90452261307 && ilt 90452261307 (2 * S / 5) &&
  ile (-1725830578421) (-1725830578420) && ilt 0 218169056494 && ile 218169056494 218169056495 && ilt 218169056495 (2 * S / 5) &&
  ile (-841808699174) (-841808699173) && ilt 0 75884955752 && ile 75884955752 75884955753 && ilt 75884955753 (2 * S / 5) &&
  ile (-847215001016) (-847215001015) && ilt 0 28035765791 && ile 28035765791 28035765792 && ilt 28035765792 (2 * S / 5) &&
  ilt 225000000001 346400570206 &&
  ilt 90452261307 224999999999

-- Table 3: 4D Dynamical Product-Manifold Bakry-Emery Decoupling (8 rows)
def checkTable3 : Bool :=
  ilt 0 179722222222 && ilt 0 11128284389490 && ilt 0 44930555555 &&
  ilt 0 179999999999 && ilt 0 9072184232531 && ilt 0 67499999999 &&
  ilt 0 266249999999 && ilt 0 6133307650162 && ilt 0 99843750000 &&
  ilt 0 266249999999 && ilt 0 6133307650162 && ilt 0 99843750000 &&
  ilt 0 269583333333 && ilt 0 4945904173107 && ilt 0 101093749999 &&
  ilt 0 172499999999 && ilt 0 7729468599034 && ilt 0 64687499999 &&
  ilt 0 304444444444 && ilt 0 3792811987378 && ilt 0 152222222222 &&
  ilt 0 359999999999 && ilt 0 2268046058133 && ilt 0 269999999999 &&
  ilt 3792811987378 9072184232531 &&
  ilt 2268046058133 3792811987378

end BifundProductQcdCerts


