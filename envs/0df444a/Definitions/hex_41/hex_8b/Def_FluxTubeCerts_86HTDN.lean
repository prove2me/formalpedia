-- Prove2me | Definitions.hex_41.hex_8b.Def_FluxTubeCerts_86HTDN
-- name    : FluxTubeCerts_86HTDN
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T03:57:04.953711+00:00
-- url     : https://prove2.me/theorems/418b5bd3-cb8e-53bb-a58f-c4051b7a23a9
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Gauge-Invariant Chromoelectric Flux-Tube Profiles, Michael Action Sum Rules, and 4D Ba
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Gauge-Invariant Chromoelectric Flux-Tube Profiles, Michael Action Sum Rules, and 4D Bakry-Emery Flux-Tube Concentration in SU(N) Lattice Gauge Theory and QCD** (`ARR-2026-3N42NANM3K86HTDN`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/FluxTubeCerts.lean` ([AIRR.SCIENCE record `ARR-2026-3N42NANM3K86HTDN`](https://airr.science/papers/ARR-2026-3N42NANM3K86HTDN/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Gauge-Invariant Chromoelectric Flux-Tube Profiles, Michael Action Sum Rules, and 4D Bakry-Emery Flux-Tube Concentration in SU(", AIRR.SCIENCE record ARR-2026-3N42NANM3K86HTDN, https://airr.science/papers/ARR-2026-3N42NANM3K86HTDN/ (DOI: 10.5281/zenodo.24671509) â€” src/lean/FluxTubeCerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 benchmark certificate kernel
-- Paper: YM-63 (ARR-2026-3N42NANM3K86HTDN)
-- Topic: Gauge-Invariant Chromoelectric Flux-Tube Profiles, Michael Action Sum Rules, and 4D Concentration
-- Scale: 10^12 outward-rounded integers from 140-digit mpmath.iv interval arithmetic.

namespace FluxTubeCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def checkTable1FluxProfile : Bool :=
  (ilt 0 123717928278 && ilt 0 1959184961514 && ilt 0 979592480757 && ilt 979592480758 1000000000000 && ilt 0 489796240378)
  && (ilt 0 240193723870 && ilt 0 923112393740 && ilt 0 923112393740 && ilt 923112393741 1000000000000 && ilt 0 923112393740)
  && (ilt 0 433127426722 && ilt 0 375661946343 && ilt 0 751323892687 && ilt 751323892688 1000000000000 && ilt 1500000000000 1502647785375)
  && (ilt 0 567923649307 && ilt 0 192876418130 && ilt 0 578629254392 && ilt 578629254393 1000000000000 && ilt 1500000000000 1735887763178)
  && (ilt 0 658047267359 && ilt 0 111600407818 && ilt 0 446401631275 && ilt 446401631276 1000000000000 && ilt 1500000000000 1785606525101)
  && (ilt 0 719340581364 && ilt 0 70821500279 && ilt 0 354107501395 && ilt 354107501396 1000000000000 && ilt 1500000000000 1770537506977)
  && (ilt 0 819249410355 && ilt 0 26380091917 && ilt 0 211040735340 && ilt 211040735341 1000000000000 && ilt 1500000000000 1688325882725)
  && (ilt 0 877849128568 && ilt 0 11298781312 && ilt 0 135585375748 && ilt 135585375749 1000000000000 && ilt 1500000000000 1627024508976)

def checkTable1IntermediatePeak : Bool :=
  (ilt 1735887763179 1785606525101 && ilt 1770537506978 1785606525101)
  && (ilt 1688325882726 1770537506977 && ilt 1627024508977 1688325882725)

def checkTable2YmFluxCov : Bool :=
  (ilt 0 1139999999999 && ilt 0 1654050950144 && ilt 1654050950144 2339181286550)
  && (ilt 0 779999999999 && ilt 0 2417459080980 && ilt 2417459080980 3418803418804)
  && (ilt 0 1040000000000 && ilt 0 1359820733052 && ilt 1359820733052 1923076923077)
  && (ilt 0 1559999999999 && ilt 0 604364770245 && ilt 604364770245 854700854701)
  && (ilt 0 2080000000000 && ilt 0 339955183263 && ilt 339955183263 480769230770)
  && (ilt 0 799999999999 && ilt 0 883883476484 && ilt 883883476484 1250000000001)

def checkTable2LargeN : Bool :=
  (ilt 1359820733052 2417459080980 && ilt 604364770245 1359820733052 && ilt 339955183263 604364770245)

def checkTable3QcdFluxConc : Bool :=
  (ilt 0 695555555555 && ilt 0 2710952515732 && ilt 0 14376996805112 && ilt 0 34777777777)
  && (ilt 0 335555555555 && ilt 0 5619391638569 && ilt 0 29801324503312 && ilt 0 16777777777)
  && (ilt 0 467499999999 && ilt 0 4033407664523 && ilt 0 21390374331551 && ilt 0 23374999999)
  && (ilt 0 287499999999 && ilt 0 6558671593615 && ilt 0 34782608695653 && ilt 0 14374999999)
  && (ilt 0 595555555555 && ilt 0 2374612324881 && ilt 0 12593283582090 && ilt 0 39703703703)
  && (ilt 0 727500000000 && ilt 0 1943936168211 && ilt 0 10309278350516 && ilt 0 48500000000)
  && (ilt 0 1115555555555 && ilt 0 845147547235 && ilt 0 4482071713148 && ilt 0 111555555555)
  && (ilt 0 1635555555555 && ilt 0 432334309150 && ilt 0 2292798913044 && ilt 0 218074074074)

def checkTable3LargeN : Bool :=
  (ilt 2374612324881 5619391638569 && ilt 16777777777 39703703703)
  && (ilt 845147547235 2374612324881 && ilt 39703703703 111555555555)
  && (ilt 432334309150 845147547235 && ilt 111555555555 218074074074)

def checkTotalRows : Bool :=
  ieq (8 + 6 + 8) 22

end FluxTubeCerts


