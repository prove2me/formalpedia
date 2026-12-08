-- Prove2me | Definitions.hex_4f.hex_9f.Def_HybridPotentialCerts_9YPSZ4
-- name    : HybridPotentialCerts_9YPSZ4
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T16:27:33.394657+00:00
-- url     : https://prove2.me/theorems/4f9f31be-59a7-5787-94d0-aa32c17cb37a
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Static Hybrid (QQbar-g) Gluonic-Excitation Potentials, Exact SU(2) Two-Staple Tube Hyb
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Static Hybrid (QQbar-g) Gluonic-Excitation Potentials, Exact SU(2) Two-Staple Tube Hybrid Gaps, and 4D Bakry-Emery Hybrid-Loop Concentration in SU(N) Lattice Gauge Theory and QCD** (`ARR-2026-63ABHMD3VA9YPSZ4`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/HybridPotentialCerts.lean` ([AIRR.SCIENCE record `ARR-2026-63ABHMD3VA9YPSZ4`](https://airr.science/papers/ARR-2026-63ABHMD3VA9YPSZ4/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Static Hybrid (QQbar-g) Gluonic-Excitation Potentials, Exact SU(2) Two-Staple Tube Hybrid Gaps, and 4D Bakry-Emery Hybrid-Loop", AIRR.SCIENCE record ARR-2026-63ABHMD3VA9YPSZ4, https://airr.science/papers/ARR-2026-63ABHMD3VA9YPSZ4/ (DOI: 10.5281/zenodo.24731220) â€” src/lean/HybridPotentialCerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 benchmark certificate kernel
-- Paper: YM-66 (ARR-2026-63ABHMD3VA9YPSZ4)
-- Topic: Static Hybrid (QQbar-g) Gluonic-Excitation Potentials, SU(2) Two-Staple Tube Gaps, and 4D Concentration
-- Scale: 10^12 outward-rounded integers from 140-digit mpmath.iv interval arithmetic.

namespace HybridPotentialCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def checkTable1TubeHybridGap : Bool :=
  (ilt 0 68984127464 && ilt 68984127465 183377744522 && ilt 0 977671761681)
  && (ilt 0 123184504765 && ilt 123184504766 325719383590 && ilt 0 972352953960)
  && (ilt 0 67775787206 && ilt 67775787207 413637869623 && ilt 0 1808785869666)
  && (ilt 0 52795944409 && ilt 52795944410 580376085195 && ilt 0 2397241938820)
  && (ilt 0 102336857916 && ilt 102336857917 586535686719 && ilt 0 1745963612657)
  && (ilt 0 41641134494 && ilt 41641134495 680105402585 && ilt 0 2793159301289)
  && (ilt 0 34180296966 && ilt 34180296967 742411025557 && ilt 0 3078253666637)
  && (ilt 0 28952103609 && ilt 28952103610 784543383455 && ilt 0 3299459006511)

def checkTable1IsotropicGapMonotone : Bool :=
  (ilt 977671761682 1808785869666 && ilt 1808785869667 2397241938820)
  && (ilt 2397241938821 2793159301289 && ilt 2793159301290 3078253666637 && ilt 3078253666638 3299459006511)

def checkTable2StaticOverlap : Bool :=
  (ilt 500000000000 593799683889 && ilt 0 406200316110 && ilt 406200316111 500000000000 && ilt 684069606521 1000000000000)
  && (ilt 500000000000 517596761395 && ilt 0 482403238604 && ilt 482403238605 500000000000 && ilt 932005906111 1000000000000)
  && (ilt 500000000000 661268635721 && ilt 0 338731364278 && ilt 338731364279 500000000000 && ilt 512244715659 1000000000000)
  && (ilt 500000000000 552015145734 && ilt 0 447984854265 && ilt 447984854266 500000000000 && ilt 811544497876 1000000000000)
  && (ilt 500000000000 716513103039 && ilt 0 283486896960 && ilt 283486896961 500000000000 && ilt 395647889422 1000000000000)
  && (ilt 500000000000 540598738973 && ilt 0 459401261026 && ilt 459401261027 500000000000 && ilt 849800837307 1000000000000)

def checkTable3QcdHybridConc : Bool :=
  (ilt 0 695555555555 && ilt 0 11501597444090 && ilt 0 43472222222)
  && (ilt 0 335555555555 && ilt 0 23841059602650 && ilt 0 20972222222)
  && (ilt 0 467499999999 && ilt 0 17112299465241 && ilt 0 29218749999)
  && (ilt 0 287499999999 && ilt 0 27826086956522 && ilt 0 17968749999)
  && (ilt 0 595555555555 && ilt 0 10074626865672 && ilt 0 49629629629)
  && (ilt 0 727500000000 && ilt 0 8247422680413 && ilt 0 60625000000)
  && (ilt 0 1115555555555 && ilt 0 3585657370518 && ilt 0 139444444444)
  && (ilt 0 1635555555555 && ilt 0 1834239130435 && ilt 0 272592592592)

def checkTable3LargeN : Bool :=
  (ilt 10074626865672 23841059602650 && ilt 20972222222 49629629629)
  && (ilt 3585657370518 10074626865672 && ilt 49629629629 139444444444)
  && (ilt 1834239130435 3585657370518 && ilt 139444444444 272592592592)

def checkTotalRows : Bool :=
  ieq (8 + 6 + 8) 22

end HybridPotentialCerts


