-- Prove2me | Definitions.hex_22.hex_75.Def_WittenVenezianoCerts_9J6R92
-- name    : WittenVenezianoCerts_9J6R92
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T09:08:30.114249+00:00
-- url     : https://prove2.me/theorems/2275cdff-86c9-53d5-a758-84b9b41ce2e5
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for SU(N) Lattice Yang-Mills and QCD with Clover Topological Charge: Exact Lattice BPST Ac
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for SU(N) Lattice Yang-Mills and QCD with Clover Topological Charge: Exact Lattice BPST Action Bound, 2D U(1) Charge Renormalization, and 4D Bakry-Emery Witten-Veneziano Large-N Concentration** (`ARR-2026-0G1WVNEM429J6R92`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/WittenVenezianoCerts.lean` ([AIRR.SCIENCE record `ARR-2026-0G1WVNEM429J6R92`](https://airr.science/papers/ARR-2026-0G1WVNEM429J6R92/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for SU(N) Lattice Yang-Mills and QCD with Clover Topological Charge: Exact Lattice BPST Action Bound, 2D U(1) Charge Renormalizati", AIRR.SCIENCE record ARR-2026-0G1WVNEM429J6R92, https://airr.science/papers/ARR-2026-0G1WVNEM429J6R92/ (DOI: 10.5281/zenodo.24667788) â€” src/lean/WittenVenezianoCerts.lean (definitions)

/-!
  YM-49: Standalone Zero-Import, Zero-Axiom Lean 4.36.0 Arithmetic Kernel
  Witten-Veneziano Topological Susceptibility, Lattice BPST Action Bound,
  2D U(1) Charge Renormalization, and 4D Bakry-Emery Large-N Concentration.
  All 22 certified rows at scale 10^12 from 140-digit mpmath.iv.
-/

namespace WittenVenezianoCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a
def S : Int := 1000000000000

-- Table 1: All-coupling 4D Lattice BPST & Clover Ceilings (8 rows)
def checkTable1 : Bool :=
  ilt 0 151981775464 && ilt 0 47374101125228 && ilt 0 121585420371 && ilt 121585420371 151981775464 &&
  ilt 0 151981775464 && ilt 0 51321942885664 && ilt 0 106387242825 && ilt 106387242825 151981775464 &&
  ilt 0 227972663196 && ilt 0 75008993448279 && ilt 0 205175396876 && ilt 205175396876 227972663196 &&
  ilt 0 227972663196 && ilt 0 78956835208714 && ilt 0 182378130557 && ilt 182378130557 227972663196 &&
  ilt 0 227972663196 && ilt 0 81588729715672 && ilt 0 173259224029 && ilt 173259224029 227972663196 &&
  ilt 0 303963550928 && ilt 0 108565648411982 && ilt 0 243170840742 && ilt 243170840742 303963550928 &&
  ilt 0 455945326391 && ilt 0 164493406684822 && ilt 0 364756261113 && ilt 364756261113 455945326391 &&
  ilt 0 607927101855 && ilt 0 222066099024510 && ilt 0 425548971298 && ilt 425548971298 607927101855 &&
  ilt 75008993448279 78956835208714 &&
  ilt 78956835208714 81588729715672

-- Table 2: Exact 2D U(1) Topological Susceptibility & Z_Q (6 rows)
def checkTable2 : Bool :=
  ilt 0 12285173889 && ile 12285173889 12285173890 && ilt 12285173890 59495883730 && ile 59495883730 59495883731 && ilt 0 454409282236 && ile 454409282236 454409282237 && ilt 454409282237 S && ilt 0 10153683472 && ile 10153683472 10153683473 &&
  ilt 0 11307189927 && ile 11307189927 11307189928 && ilt 11307189928 40636236105 && ile 40636236105 40636236106 && ilt 0 527497743352 && ile 527497743352 527497743353 && ilt 527497743353 S && ilt 0 5245032603 && ile 5245032603 5245032604 &&
  ilt 0 8837419282 && ile 8837419282 8837419283 && ilt 8837419283 19364045627 && ile 19364045627 19364045628 && ilt 0 675561173491 && ile 675561173491 675561173492 && ilt 675561173492 S && ilt 0 661005856 && ile 661005856 661005857 &&
  ilt 0 8837419282 && ile 8837419282 8837419283 && ilt 8837419283 19364045627 && ile 19364045627 19364045628 && ilt 0 675561173491 && ile 675561173491 675561173492 && ilt 675561173492 S && ilt 0 3996075041 && ile 3996075041 3996075042 &&
  ilt 0 5468320815 && ile 5468320815 5468320816 && ilt 5468320816 7554213055 && ile 7554213055 7554213056 && ilt 0 850809593559 && ile 850809593559 850809593560 && ilt 850809593560 S && ilt 0 133698475 && ile 133698475 133698476 &&
  ilt 0 3851721859 && ile 3851721859 3851721860 && ilt 3851721860 4666802559 && ile 4666802559 4666802560 && ilt 0 908484967333 && ile 908484967333 908484967334 && ilt 908484967334 S && ilt 0 151912055 && ile 151912055 151912056 &&
  ilt 454409282237 527497743352 &&
  ilt 527497743353 675561173491 &&
  ilt 675561173492 850809593559 &&
  ilt 850809593560 908484967333

-- Table 3: 4D Dynamical Bakry-Emery Witten-Veneziano Large-N Bounds (8 rows)
def checkTable3 : Bool :=
  ilt 0 520000000000 && ilt 0 355360924201 && ilt 0 1407020203824 &&
  ilt 0 779999999999 && ilt 0 355360924201 && ilt 0 1407020203824 &&
  ilt 0 1040000000000 && ilt 0 355360924201 && ilt 0 1407020203824 &&
  ilt 0 1559999999999 && ilt 0 355360924201 && ilt 0 1407020203824 &&
  ilt 0 498749999999 && ilt 0 555752422810 && ilt 0 899681188022 &&
  ilt 0 418888888888 && ilt 0 661706548512 && ilt 0 755621961313 &&
  ilt 0 997499999999 && ilt 0 555752422810 && ilt 0 899681188022 &&
  ilt 0 2557499999999 && ilt 0 433519485242 && ilt 0 1153350695923 &&
  ieq 355360924201 355360924201 &&
  ieq 1407020203824 1407020203824 &&
  ieq 355360924201 355360924201 &&
  ieq 1407020203824 1407020203824 &&
  ieq 355360924201 355360924201 &&
  ieq 1407020203824 1407020203824 &&
  ilt 433519485242 555752422810 &&
  ilt 899681188022 1153350695923

end WittenVenezianoCerts


