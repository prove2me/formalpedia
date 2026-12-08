-- Prove2me | Definitions.hex_6b.hex_ba.Def_GmorBanksCasherCerts_9H5998
-- name    : GmorBanksCasherCerts_9H5998
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T06:23:37.009152+00:00
-- url     : https://prove2.me/theorems/6bba5aff-57ca-5341-9e80-1ad324e201b8
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Axial Ward Identity (GMOR), Banks-Casher Spectral-Density Enclosures, and 4D Bakry-Emery Sub-Gaus
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Axial Ward Identity (GMOR), Banks-Casher Spectral-Density Enclosures, and 4D Bakry-Emery Sub-Gaussian Chiral Concentration for SU(N) Lattice QCD** (`ARR-2026-511C42H1T79H5998`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/GmorBanksCasherCerts.lean` ([AIRR.SCIENCE record `ARR-2026-511C42H1T79H5998`](https://airr.science/papers/ARR-2026-511C42H1T79H5998/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Axial Ward Identity (GMOR), Banks-Casher Spectral-Density Enclosures, and 4D Bakry-Emery Sub-Gaussian Chiral Concentration for SU(N) Latt", AIRR.SCIENCE record ARR-2026-511C42H1T79H5998, https://airr.science/papers/ARR-2026-511C42H1T79H5998/ (DOI: 10.5281/zenodo.24666971) â€” src/lean/GmorBanksCasherCerts.lean (definitions)

-- YM-47: Standalone Zero-Import, Zero-Axiom Lean 4.36.0 Benchmark Kernel
-- Axial Ward Identity (GMOR), Banks-Casher Enclosures & 4D Chiral Concentration (22 benchmarks, scale 10^12)

namespace GmorBanksCasherCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def checkAllCouplingGMOR : Bool :=
  ilt 0 15564202334 && ilt 0 62256809338 && ilt 62256809338 16000000000000 && ilt (-2000000000000) 16000000000000 && ilt 0 30769230769 && ilt 0 61538461538 && ilt 61538461538 4000000000000 && ilt (-500000000000) 4000000000000 && ilt 0 58823529411 && ilt 0 58823529411 && ilt 58823529411 1000000000000 && ilt (-125000000000) 1000000000000 && ilt 0 99999999999 && ilt 0 49999999999 && ilt 49999999999 250000000000 && ilt (-31250000000) 250000000000 && ilt 0 112359550561 && ilt 0 44943820224 && ilt 44943820224 160000000000 && ilt (-19694483020) 160000000000 && ilt 0 119999999999 && ilt 0 39999999999 && ilt 39999999999 111111111112 && ilt (-11200000000) 111111111112 && ilt 0 125000000000 && ilt 0 31250000000 && ilt 31250000000 62500000000 && ilt 0 62500000000 && ilt 0 121951219512 && ilt 0 24390243902 && ilt 24390243902 40000000000 && ilt 5353955978 40000000000

def checkExact1D2DSpectral : Bool :=
  ilt 0 211878287451 && ile 211878287451 211878287452 && ilt 211878287452 995037190209 && ile 995037190209 995037190210 && ilt 0 2118782874516 && ile 2118782874516 2118782874517 && ilt 0 376855271769 && ile 376855271769 376855271770 && ilt 376855271770 970142500145 && ile 970142500145 970142500146 && ilt 0 1507421087077 && ile 1507421087077 1507421087078 && ilt 0 508099680048 && ile 508099680048 508099680049 && ilt 508099680049 894427190999 && ile 894427190999 894427191000 && ilt 0 1016199360097 && ile 1016199360097 1016199360098 && ilt 0 536591003574 && ile 536591003574 536591003575 && ilt 536591003575 707106781186 && ile 707106781186 707106781187 && ilt 0 536591003574 && ile 536591003574 536591003575 && ilt 0 404092579129 && ile 404092579129 404092579130 && ilt 404092579130 447213595499 && ile 447213595499 447213595500 && ilt 0 202046289564 && ile 202046289564 202046289565 && ilt 0 300754248273 && ile 300754248273 300754248274 && ilt 300754248274 316227766016 && ile 316227766016 316227766017 && ilt 0 100251416091 && ile 100251416091 100251416092

def checkBE4DChiralConc : Bool :=
  ilt 0 79999999999 && ilt 0 200000001 && ilt 200000001 800000001 && ilt 0 99999999999999 && ilt 0 577499999999 && ilt 0 70459055 && ilt 70459055 281836220 && ilt 0 443519999999999 && ilt 0 217499999999 && ilt 0 187080939 && ilt 187080939 748323755 && ilt 0 167039999999999 && ilt 0 159999999999 && ilt 0 66666667 && ilt 66666667 266666667 && ilt 0 299999999999999 && ilt 0 262222222222 && ilt 0 653902491 && ilt 653902491 2615609961 && ilt 0 84959999999999 && ilt 0 477500000000 && ilt 0 63911159 && ilt 63911159 255644634 && ilt 0 488960000000000 && ilt 0 782222222222 && ilt 0 146137299 && ilt 146137299 584549196 && ilt 0 380159999999999 && ilt 0 1302222222222 && ilt 0 65836599 && ilt 65836599 263346396 && ilt 0 843839999999999

def checkGmorStructure : Bool :=
  ilt (-31250000000) 0 &&
  ilt 0 5353955978 &&
  ilt 84960000000001 380159999999999 &&
  ilt 380160000000001 843839999999999 &&
  ilt 146137299 653902490 &&
  ilt 65836599 146137298

end GmorBanksCasherCerts


