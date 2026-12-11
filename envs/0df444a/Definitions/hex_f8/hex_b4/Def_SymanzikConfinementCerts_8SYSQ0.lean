-- Prove2me | Definitions.hex_f8.hex_b4.Def_SymanzikConfinementCerts_8SYSQ0
-- name    : SymanzikConfinementCerts_8SYSQ0
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T03:22:45.972084+00:00
-- url     : https://prove2.me/theorems/f8b479eb-2116-5fa7-8240-47d79c882c07
-- title:
--   Core Lean 4 Definitions for Constructive Quark Confinement, Four-Line Ginibre Domination, and All-Coupling Variational Free-Energy Enclosures for Sy
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Constructive Quark Confinement, Four-Line Ginibre Domination, and All-Coupling Variational Free-Energy Enclosures for Symanzik-Improved (Luscher-Weisz, Iwasaki, and DBW2) Lattice Yang-Mills Theory** (`ARR-2026-1H7QZH3PZQ8SYSQ0`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SymanzikConfinementCerts.lean` ([AIRR.SCIENCE record `ARR-2026-1H7QZH3PZQ8SYSQ0`](https://airr.science/papers/ARR-2026-1H7QZH3PZQ8SYSQ0/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Quark Confinement, Four-Line Ginibre Domination, and All-Coupling Variational Free-Energy Enclosures for Symanzik-Improved (Luscher-Weisz, Iwasaki,", AIRR.SCIENCE record ARR-2026-1H7QZH3PZQ8SYSQ0, https://airr.science/papers/ARR-2026-1H7QZH3PZQ8SYSQ0/ (DOI: 10.5281/zenodo.24655135) — src/lean/SymanzikConfinementCerts.lean (definitions)

/-
  YM-18 (ARR-2026-1H7QZH3PZQ8SYSQ0): Standalone Zero-Import, Zero-Axiom Lean 4.36.0
  Verification Kernel for Symanzik-Improved (Luscher-Weisz, Iwasaki, DBW2)
  Lattice Yang-Mills Confinement and Free-Energy Enclosures.
  Zero imports, zero sorry, zero axioms (checked via #print axioms).
-/

namespace SymanzikConfinementCerts

def SCALE : Nat := 1000000000000

def checkAllList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && checkAllList p xs

structure ConfRow where
  d : Nat
  rpNum : Nat
  rrNum : Nat
  fpHi : Nat
  frHi : Nat
  fcHi : Nat
  alphaHi : Nat
  sigmaLo : Nat

def table1Rows : List ConfRow := [
  { d := 3, rpNum := 1443, rrNum := 1835, fpHi := 812378759424, frHi := 998439732028, fcHi := 6450107084209, alphaHi := 467198211112, sigmaLo := 761001676431 },
  { d := 3, rpNum := 1649, rrNum := 1787, fpHi := 932814498378, frHi := 998904094673, fcHi := 6598710123466, alphaHi := 876186075015, sigmaLo := 132176796201 },
  { d := 4, rpNum := 911, rrNum := 1359, fpHi := 696086537749, frHi := 997167030218, fcHi := 8341068708142, alphaHi := 514358598863, sigmaLo := 664834593624 },
  { d := 4, rpNum := 1044, rrNum := 1327, fpHi := 805605420268, frHi := 998229555594, fcHi := 8526770310589, alphaHi := 873537614747, sigmaLo := 135204088233 },
  { d := 3, rpNum := 1260, rrNum := 1879, fpHi := 706630592335, frHi := 998203547500, fcHi := 6321731695335, alphaHi := 475000737517, sigmaLo := 744438922281 },
  { d := 3, rpNum := 1443, rrNum := 1835, fpHi := 812378759424, frHi := 998439732028, fcHi := 6450107084209, alphaHi := 883338268853, sigmaLo := 124047061304 },
  { d := 4, rpNum := 793, rrNum := 1389, fpHi := 601746830233, frHi := 998469701909, fcHi := 8193534150911, alphaHi := 480056397639, sigmaLo := 733851686902 },
  { d := 4, rpNum := 911, rrNum := 1359, fpHi := 696086537749, frHi := 997167030218, fcHi := 8341068708142, alphaHi := 887771617328, sigmaLo := 119040756762 },
  { d := 3, rpNum := 1260, rrNum := 1879, fpHi := 706630592335, frHi := 998203547500, fcHi := 6321731695335, alphaHi := 506009295753, sigmaLo := 681200238810 },
  { d := 3, rpNum := 1349, rrNum := 1858, fpHi := 758358722166, frHi := 999126990013, fcHi := 6387407743538, alphaHi := 867896732659, sigmaLo := 141682542991 },
  { d := 4, rpNum := 739, rrNum := 1402, fpHi := 558216789737, frHi := 997019812228, fcHi := 8115214209590, alphaHi := 430675137591, sigmaLo := 842401214172 },
  { d := 4, rpNum := 850, rrNum := 1374, fpHi := 646692325119, frHi := 996870388046, fcHi := 8258648814579, alphaHi := 855987979575, sigmaLo := 155498945492 }
]

def checkConfRow (r : ConfRow) : Bool :=
  (r.d == 3 || r.d == 4) &&
  (r.rpNum > 0) && (r.rpNum < 10000) &&
  (r.rrNum > 0) && (r.rrNum < 10000) &&
  (r.fpHi > 0) && (r.fpHi < SCALE) &&
  (r.frHi > 0) && (r.frHi < SCALE) &&
  (r.fcHi > 0) &&
  (r.alphaHi > 0) && (r.alphaHi < SCALE) &&
  (r.sigmaLo > 0) &&
  -- Elementary bound -ln(alpha) >= 1 - alpha (up to 1-ulp floor tolerance)
  (r.sigmaLo + r.alphaHi + 1 >= SCALE)

structure EncRow where
  d : Nat
  fLo : Nat
  fHi : Nat
  classical : Nat
  gap : Nat

def table2Rows : List EncRow := [
  { d := 3, fLo := 204693579259, fHi := 432753160162, classical := 1499999999999, gap := 228059580903 },
  { d := 3, fLo := 2778475400065, fHi := 3735358316172, classical := 5999999999999, gap := 956882916107 },
  { d := 4, fLo := 153520184444, fHi := 532134965424, classical := 1499999999999, gap := 378614780980 },
  { d := 4, fLo := 3272361593920, fHi := 4097748108237, classical := 5999999999999, gap := 825386514317 },
  { d := 3, fLo := 749413619579, fHi := 1469140467614, classical := 2985999999999, gap := 719726848035 },
  { d := 3, fLo := 8063822498158, fHi := 9235011707831, classical := 11943999999999, gap := 1171189209673 },
  { d := 4, fLo := 853151239861, fHi := 1673022930852, classical := 2985999999999, gap := 819871690991 },
  { d := 4, fLo := 8727479701448, fHi := 9714428613609, classical := 11943999999999, gap := 986948912161 },
  { d := 3, fLo := 5849995463661, fHi := 7154357197032, classical := 9451599999999, gap := 1304361733371 },
  { d := 3, fLo := 32803185080119, fHi := 34361089212662, classical := 37806399999999, gap := 1557904132543 },
  { d := 4, fLo := 6444446319193, fHi := 7555768165534, classical := 9451599999999, gap := 1111321846341 },
  { d := 4, fLo := 33749512571870, fHi := 35035017017450, classical := 37806399999999, gap := 1285504445580 }
]

def checkEncRow (r : EncRow) : Bool :=
  (r.d == 3 || r.d == 4) &&
  (r.fLo > 0) && (r.fLo < r.fHi) && (r.fHi < r.classical) &&
  (r.fLo + r.gap == r.fHi)

end SymanzikConfinementCerts


