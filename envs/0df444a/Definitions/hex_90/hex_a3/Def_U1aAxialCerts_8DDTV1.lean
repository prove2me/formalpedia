-- Prove2me | Definitions.hex_90.hex_a3.Def_U1aAxialCerts_8DDTV1
-- name    : U1aAxialCerts_8DDTV1
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T21:47:58.827158+00:00
-- url     : https://prove2.me/theorems/90a384b6-8392-5cf6-9646-26714b8bff33
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Axial U(1)_A Symmetry Breaking and Restoration in SU(N) Lattice QCD
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Axial U(1)_A Symmetry Breaking and Restoration in SU(N) Lattice QCD** (`ARR-2026-776GJB54PH8DDTV1`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/U1aAxialCerts.lean` ([AIRR.SCIENCE record `ARR-2026-776GJB54PH8DDTV1`](https://airr.science/papers/ARR-2026-776GJB54PH8DDTV1/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Axial U(1)_A Symmetry Breaking and Restoration in SU(N) Lattice QCD", AIRR.SCIENCE record ARR-2026-776GJB54PH8DDTV1, https://airr.science/papers/ARR-2026-776GJB54PH8DDTV1/ (DOI: 10.5281/zenodo.24670973) â€” src/lean/U1aAxialCerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 benchmark certificate kernel
-- Paper: YM-60 (ARR-2026-776GJB54PH8DDTV1)
-- Topic: Axial U(1)_A Symmetry Breaking and Restoration in SU(N) Lattice QCD
-- Scale: 10^12 outward-rounded integers from 140-digit mpmath.iv interval arithmetic.

namespace U1aAxialCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def checkTable1U1aBounds : Bool :=
  (ilt 0 275480922520 && ilt 275480922520 329896907216 && ile 329896907216 329896907217 && ilt 329896907217 4108838824144)
  && (ilt 0 719999999999 && ilt 719999999999 799999999999 && ile 799999999999 800000000000 && ilt 800000000000 2146625258399)
  && (ilt 0 841490138787 && ilt 841490138787 864864864864 && ile 864864864864 864864864865 && ilt 864864864865 1060660171779)
  && (ilt 0 392634319526 && ilt 392634319526 393846153846 && ile 393846153846 393846153847 && ilt 393846153847 402492235949)
  && (ilt 0 881544110762 && ilt 881544110762 1360933383515 && ile 1360933383515 1360933383516 && ilt 1360933383516 4108838824144)
  && (ilt 0 1411200000000 && ilt 1411200000000 1760000000000 && ile 1760000000000 1760000000001 && ilt 1760000000001 2146625258399)
  && (ilt 0 1399713453760 && ilt 1399713453760 2540794106494 && ile 2540794106494 2540794106495 && ilt 2540794106495 4108838824144)
  && (ilt 0 1570537278106 && ilt 1570537278106 2067692307692 && ile 2067692307692 2067692307693 && ilt 2067692307693 2146625258399)

def checkTable1NtauMonotone : Bool :=
  (ilt 329896907217 1360933383515 && ilt 1360933383516 2540794106494)
  && (ilt 800000000000 1760000000000 && ilt 1760000000001 2067692307692)

def checkTable2GapEnvelope : Bool :=
  (ilt 0 78027435 && ilt 78027435 295857988166 && ilt 295857988166 200000000000001)
  && (ilt 0 78027435 && ilt 78027435 19605920989 && ilt 19605920989 200000000000001)
  && (ilt 0 310943339 && ilt 310943339 951248513675 && ilt 951248513675 50000000000001)
  && (ilt 0 310943339 && ilt 310943339 73964497042 && ilt 73964497042 50000000000001)
  && (ilt 0 1893491124 && ilt 1893491124 320000000000 && ilt 320000000000 8000000000000)
  && (ilt 0 6920415224 && ilt 6920415224 500000000000 && ilt 500000000000 2000000000000)

def checkTable3QcdBounds : Bool :=
  (ilt 0 695555555555 && ilt 0 1409002913 && ilt 0 51970799974 && ilt 0 354860870399999)
  && (ilt 0 335555555555 && ilt 0 2920648422 && ilt 0 107727552264 && ilt 0 171194860799999)
  && (ilt 0 467499999999 && ilt 0 373103807 && ilt 0 32620709342 && ilt 0 1340109619199999)
  && (ilt 0 287499999999 && ilt 0 606699234 && ilt 0 53044109974 && ilt 0 824131583999999)
  && (ilt 0 595555555555 && ilt 0 1234191918 && ilt 0 45522930201 && ilt 0 405123379199999)
  && (ilt 0 727500000000 && ilt 0 179820649 && ilt 0 15721836719 && ilt 0 2780548300799999)
  && (ilt 0 1115555555555 && ilt 0 439260869 && ilt 0 16202052184 && ilt 0 1138275763199999)
  && (ilt 0 1635555555555 && ilt 0 224703420 && ilt 0 8288142184 && ilt 0 2225155276799999)

def checkTable3LargeN : Bool :=
  (ilt 1234191918 2920648422 && ilt 45522930201 107727552264 && ilt 171194860799999 405123379199999)
  && (ilt 439260869 1234191918 && ilt 16202052184 45522930201 && ilt 405123379199999 1138275763199999)
  && (ilt 224703420 439260869 && ilt 8288142184 16202052184 && ilt 1138275763199999 2225155276799999)

def checkTotalRows : Bool :=
  ieq (8 + 6 + 8) 22

end U1aAxialCerts


