-- Prove2me | Definitions.hex_9e.hex_4f.Def_BaryonJunctionCerts_89TB1Z
-- name    : BaryonJunctionCerts_89TB1Z
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T23:10:28.779835+00:00
-- url     : https://prove2.me/theorems/9e4f9069-5ab8-5c21-848b-458aa4ce4108
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Multi-Quark Baryonic Y- vs. Delta-Law Static Potentials, Quark-Diquark Identities, and
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Multi-Quark Baryonic Y- vs. Delta-Law Static Potentials, Quark-Diquark Identities, and Super-Exponential Large-N Baryon Suppression in SU(N) Lattice Gauge Theory and QCD** (`ARR-2026-7F8K64W6KQ89TB1Z`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/BaryonJunctionCerts.lean` ([AIRR.SCIENCE record `ARR-2026-7F8K64W6KQ89TB1Z`](https://airr.science/papers/ARR-2026-7F8K64W6KQ89TB1Z/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Multi-Quark Baryonic Y- vs. Delta-Law Static Potentials, Quark-Diquark Identities, and Super-Exponential Large-N Baryon Suppre", AIRR.SCIENCE record ARR-2026-7F8K64W6KQ89TB1Z, https://airr.science/papers/ARR-2026-7F8K64W6KQ89TB1Z/ (DOI: 10.5281/zenodo.24671525) â€” src/lean/BaryonJunctionCerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 benchmark certificate kernel
-- Paper: YM-65 (ARR-2026-7F8K64W6KQ89TB1Z)
-- Topic: Multi-Quark Baryonic Y- vs. Delta-Law Potentials, Quark-Diquark Identity, and Large-N Baryon Suppression
-- Scale: 10^12 outward-rounded integers from 140-digit mpmath.iv interval arithmetic.

namespace BaryonJunctionCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def checkTable1Su3Baryon : Bool :=
  (ilt 1000000000000 1007162526169 && ilt 0 28931672799 && ilt 28931672800 1000000000000 && ilt 0 3542818339366)
  && (ilt 1000000000000 1029743168804 && ilt 0 60126554833 && ilt 60126554834 1000000000000 && ilt 0 2811303690872)
  && (ilt 1000000000000 1130956686676 && ilt 0 128627785322 && ilt 128627785323 1000000000000 && ilt 0 2050832430468)
  && (ilt 1000000000000 1334509635100 && ilt 0 203075050030 && ilt 203075050031 1000000000000 && ilt 0 1594179663681)
  && (ilt 1000000000000 1698793692925 && ilt 0 279619149409 && ilt 279619149410 1000000000000 && ilt 0 1274326782379)
  && (ilt 1000000000000 3441440354987 && ilt 0 422531739649 && ilt 422531739650 1000000000000 && ilt 0 861490711574)
  && (ilt 1000000000000 9022472841504 && ilt 0 535753990213 && ilt 535753990214 1000000000000 && ilt 0 624080196754)
  && (ilt 1000000000000 28737268099053 && ilt 0 618175738967 && ilt 618175738968 1000000000000 && ilt 0 480982494687)

def checkTable1SigmaMonotone : Bool :=
  (ilt 2811303690873 3542818339366 && ilt 2050832430469 2811303690872)
  && (ilt 1594179663682 2050832430468 && ilt 1274326782380 1594179663681)
  && (ilt 861490711575 1274326782379 && ilt 624080196755 861490711574 && ilt 480982494688 624080196754)

def checkTable2LargeNBaryon : Bool :=
  (ilt 0 2080000000000 && ilt 586151445278 1000000000000 && ilt 0 267088541877)
  && (ilt 0 2600000000000 && ilt 84051191506 1000000000000 && ilt 0 1238164621538)
  && (ilt 0 3119999999999 && ilt 9492822851 1000000000000 && ilt 0 2328609627644)
  && (ilt 0 2399999999999 && ilt 45820042772 1000000000000 && ilt 0 1541516834242)
  && (ilt 0 3639999999999 && ilt 883379256 1000000000000 && ilt 0 3515877971075)
  && (ilt 0 4160000000000 && ilt 17884025997 1000000000000 && ilt 0 1005961841747)

def checkTable2SuperLinearGrowth : Bool :=
  (ilt 267088541877 1238164621538 && ilt 1238164621538 2328609627644 && ilt 2328609627644 3515877971075)
  && (ilt 883379256 9492822851 && ilt 9492822851 84051191506 && ilt 84051191506 586151445278)

def checkTable3QcdBaryonConc : Bool :=
  (ilt 0 695555555555 && ilt 0 17252396166135 && ilt 0 28981481481)
  && (ilt 0 335555555555 && ilt 0 35761589403974 && ilt 0 13981481481)
  && (ilt 0 467499999999 && ilt 0 25668449197861 && ilt 0 19479166666)
  && (ilt 0 287499999999 && ilt 0 41739130434783 && ilt 0 11979166666)
  && (ilt 0 595555555555 && ilt 0 26865671641792 && ilt 0 18611111111)
  && (ilt 0 727500000000 && ilt 0 21993127147767 && ilt 0 22734375000)
  && (ilt 0 1115555555555 && ilt 0 21513944223108 && ilt 0 23240740740)
  && (ilt 0 1635555555555 && ilt 0 19565217391305 && ilt 0 25555555555)

def checkTable3LargeN : Bool :=
  (ilt 26865671641792 35761589403974 && ilt 21513944223108 26865671641792 && ilt 19565217391305 21513944223108)
  && (ilt 13981481481 18611111111 && ilt 18611111111 23240740740 && ilt 23240740740 25555555555)

def checkTotalRows : Bool :=
  ieq (8 + 6 + 8) 22

end BaryonJunctionCerts


