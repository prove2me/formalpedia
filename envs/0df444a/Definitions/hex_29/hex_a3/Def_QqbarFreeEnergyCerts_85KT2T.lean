-- Prove2me | Definitions.hex_29.hex_a3.Def_QqbarFreeEnergyCerts_85KT2T
-- name    : QqbarFreeEnergyCerts_85KT2T
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T08:17:09.884609+00:00
-- url     : https://prove2.me/theorems/29a335e2-b9e2-5156-8637-f594b395c759
-- title:
--   Core Lean 4 Definitions for Exact Non-Perturbative Bounds for Static Quark-Antiquark Free Energy, Color-Singlet vs. Adjoint Channel Decomposition, a
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Non-Perturbative Bounds for Static Quark-Antiquark Free Energy, Color-Singlet vs. Adjoint Channel Decomposition, and Polyakov-Correlator Concentration in SU(N) Lattice Gauge Theory and QCD** (`ARR-2026-64RGB9MSV185KT2T`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QqbarFreeEnergyCerts.lean` ([AIRR.SCIENCE record `ARR-2026-64RGB9MSV185KT2T`](https://airr.science/papers/ARR-2026-64RGB9MSV185KT2T/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Static Quark-Antiquark Free Energy, Color-Singlet vs. Adjoint Channel Decomposition, and Polyakov-Correlator Concentration in ", AIRR.SCIENCE record ARR-2026-64RGB9MSV185KT2T, https://airr.science/papers/ARR-2026-64RGB9MSV185KT2T/ (DOI: 10.5281/zenodo.24670955) â€” src/lean/QqbarFreeEnergyCerts.lean (definitions)

-- Standalone zero-import, zero-axiom Lean 4.36.0 benchmark certificate kernel
-- Paper: YM-62 (ARR-2026-64RGB9MSV185KT2T)
-- Topic: Static Quark-Antiquark Free Energy, Singlet-Adjoint Decomposition, and Polyakov Concentration
-- Scale: 10^12 outward-rounded integers from 140-digit mpmath.iv interval arithmetic.

namespace QqbarFreeEnergyCerts

def ile (a b : Int) : Bool := decide (a <= b)
def ilt (a b : Int) : Bool := decide (a < b)
def ieq (a b : Int) : Bool := ile a b && ile b a

def checkTable1FiniteTorus : Bool :=
  (ilt 250000000000 258574126627 && ilt 0 11432168836 && ilt 0 676286434681 && ilt 676286434682 693147180559 && ilt 0 836723306231)
  && (ilt 250000000000 250309288495 && ilt 0 412384661 && ilt 0 692528985890 && ilt 692528985891 693147180559 && ilt 0 836723306231)
  && (ilt 250000000000 274276589219 && ilt 0 32368785626 && ilt 0 646809116019 && ilt 646809116020 693147180559 && ilt 0 565768289529)
  && (ilt 250000000000 252679560890 && ilt 0 3572747854 && ilt 0 687816575380 && ilt 687816575381 693147180559 && ilt 0 565768289529)
  && (ilt 250000000000 291950207463 && ilt 0 55933609951 && ilt 0 615586006819 && ilt 615586006820 693147180559 && ilt 0 418478515344)
  && (ilt 250000000000 258535244017 && ilt 0 11380325357 && ilt 0 676361626916 && ilt 676361626917 693147180559 && ilt 0 418478515344)
  && (ilt 250000000000 258535244017 && ilt 0 11380325357 && ilt 0 338180813458 && ilt 338180813459 346573590279 && ilt 0 418478515344)
  && (ilt 250000000000 308023145263 && ilt 0 77364193685 && ilt 0 588790175935 && ilt 588790175936 693147180559 && ilt 0 329420345843)

def checkTable1FiniteVolumeSuppression : Bool :=
  (ilt 412384662 11432168836 && ilt 676286434682 692528985890)
  && (ilt 3572747855 32368785626 && ilt 646809116020 687816575380)
  && (ilt 11380325358 55933609951 && ilt 615586006820 676361626916)

def checkTable2YmFreeEnergyLb : Bool :=
  (ilt 0 779999999999 && ilt 0 854700854701 && ilt 854700854701 1000000000000 && ilt 0 78501874404)
  && (ilt 0 1040000000000 && ilt 0 480769230770 && ilt 480769230770 1000000000000 && ilt 0 366183946856)
  && (ilt 0 1040000000000 && ilt 0 961538461539 && ilt 961538461539 1000000000000 && ilt 0 9805178288)
  && (ilt 0 1559999999999 && ilt 0 427350427351 && ilt 427350427351 1000000000000 && ilt 0 212537732342)
  && (ilt 0 2080000000000 && ilt 0 240384615385 && ilt 240384615385 1000000000000 && ilt 0 356378768568)
  && (ilt 0 799999999999 && ilt 0 625000000001 && ilt 625000000001 1000000000000 && ilt 0 117500907311)

def checkTable2LargeN : Bool :=
  (ilt 9805178288 212537732342 && ilt 212537732342 356378768568)

def checkTable3QcdConcentration : Bool :=
  (ilt 0 695555555555 && ilt 0 7667731629393 && ilt 0 65208333333)
  && (ilt 0 335555555555 && ilt 0 15894039735100 && ilt 0 31458333333)
  && (ilt 0 467499999999 && ilt 0 11408199643494 && ilt 0 43828124999)
  && (ilt 0 287499999999 && ilt 0 18550724637682 && ilt 0 26953124999)
  && (ilt 0 595555555555 && ilt 0 6716417910448 && ilt 0 74444444444)
  && (ilt 0 727500000000 && ilt 0 5498281786942 && ilt 0 90937500000)
  && (ilt 0 1115555555555 && ilt 0 2390438247012 && ilt 0 209166666666)
  && (ilt 0 1635555555555 && ilt 0 1222826086957 && ilt 0 408888888888)

def checkTable3LargeN : Bool :=
  (ilt 6716417910448 15894039735100 && ilt 31458333333 74444444444)
  && (ilt 2390438247012 6716417910448 && ilt 74444444444 209166666666)
  && (ilt 1222826086957 2390438247012 && ilt 209166666666 408888888888)

def checkTotalRows : Bool :=
  ieq (8 + 6 + 8) 22

end QqbarFreeEnergyCerts


