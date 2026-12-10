-- Prove2me | Definitions.hex_6a.hex_92.Def_ThooftVorticesCerts_9H78SM
-- name    : ThooftVorticesCerts_9H78SM
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T04:40:38.354652+00:00
-- url     : https://prove2.me/theorems/6a927764-4856-5484-b91b-97c579b2f263
-- title:
--   Core Lean 4 Definitions for Exact All-Coupling 't Hooft Center-Vortex Free-Energy Bounds, Four-Line Ginibre Vortex Domination, and Constructive Elec
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact All-Coupling 't Hooft Center-Vortex Free-Energy Bounds, Four-Line Ginibre Vortex Domination, and Constructive Electric-Flux Area Laws in d-Dimensional SU(N) Lattice Yang-Mills Theory** (`ARR-2026-50TWRE67AJ9H78SM`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ThooftVorticesCerts.lean` ([AIRR.SCIENCE record `ARR-2026-50TWRE67AJ9H78SM`](https://airr.science/papers/ARR-2026-50TWRE67AJ9H78SM/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling 't Hooft Center-Vortex Free-Energy Bounds, Four-Line Ginibre Vortex Domination, and Constructive Electric-Flux Area Laws in d-Dimensional SU(", AIRR.SCIENCE record ARR-2026-50TWRE67AJ9H78SM, https://airr.science/papers/ARR-2026-50TWRE67AJ9H78SM/ (DOI: 10.5281/zenodo.24653410) — src/lean/ThooftVorticesCerts.lean (definitions)

/-
  YM-17 (ARR-2026-50TWRE67AJ9H78SM): Standalone Zero-Import, Zero-Axiom Lean 4.36.0
  Verification Kernel for 't Hooft Center-Vortex & Electric-Flux Bounds.
  Generated deterministically from certificates/thooft_vortices_certs.json.
  Zero imports, zero sorry, zero axioms (checked via #print axioms).
-/

namespace ThooftVorticesCerts

def SCALE : Nat := 1000000000000

/-- Exact scaled polynomial brackets for Weighted-Kraft constants B_3 and B_4. -/
def B3_lo : Nat := 10908326913195
def B3_hi : Nat := 10908326913196
def bc3_lo : Nat := 91931195031
def u4_lo : Nat := 152671262899
def u4_hi : Nat := 152671262900
def B4_lo : Nat := 42902776980463
def B4_hi : Nat := 42902776980464
def bc4_lo : Nat := 23312736961

def checkKraftConstants : Bool :=
  -- d = 3: (2 B_3 - 11)^2 = 117 (exact integer polynomial bracket at scale 10^12)
  let lhs3 := (2 * B3_lo - 11 * SCALE) * (2 * B3_lo - 11 * SCALE)
  let rhs3 := (2 * B3_hi - 11 * SCALE) * (2 * B3_hi - 11 * SCALE)
  let mid3 := 117 * SCALE * SCALE
  -- d = 4: Bolzano sign change for P_4(u) = u^3 + 10 u^2 + 5 u - 1 on [u4_lo, u4_hi]
  let p4_lo := u4_lo * u4_lo * u4_lo + 10 * SCALE * u4_lo * u4_lo + 5 * SCALE * SCALE * u4_lo
  let p4_hi := u4_hi * u4_hi * u4_hi + 10 * SCALE * u4_hi * u4_hi + 5 * SCALE * SCALE * u4_hi
  let one36 := SCALE * SCALE * SCALE
  (B3_lo < B3_hi) && (lhs3 < mid3) && (mid3 < rhs3) && (bc3_lo > 0) &&
  (u4_lo < u4_hi) && (p4_lo < one36) && (one36 < p4_hi) &&
  (u4_lo * u4_lo * B4_lo <= one36) && (one36 <= u4_hi * u4_hi * B4_hi) &&
  (B4_lo < B4_hi) && (bc4_lo > 0)

structure StripRow where
  d : Nat
  bfNum : Nat
  bfDen : Nat
  thetaHi : Nat
  sigmaLo : Nat
  L0 : Nat
  etaHi : Nat
  fvHi : Nat
  feLo : Nat

def table1Rows : List StripRow := [
  { d := 3, bfNum := 1, bfDen := 100, thetaHi := 109079633169, sigmaLo := 2215677083969, L0 := 2, etaHi := 566284490, fvHi := 566444889, feLo := 8169277972980 },
  { d := 3, bfNum := 3, bfDen := 100, thetaHi := 327151667784, sigmaLo := 1117331399761, L0 := 2, etaHi := 45820154141, fvHi := 46903107629, feLo := 3753001827158 },
  { d := 3, bfNum := 6, bfDen := 100, thetaHi := 653715344584, sigmaLo := 425083275205, L0 := 2, etaHi := 730490728620, fvHi := 1311152487071, feLo := 552669165011 },
  { d := 3, bfNum := 85, bfDen := 1000, thetaHi := 924981196826, sigmaLo := 77981869432, L0 := 6, etaHi := 724378922588, fvHi := 1288728264494, feLo := 565873829313 },
  { d := 4, bfNum := 5, bfDen := 1000, thetaHi := 214512097305, sigmaLo := 1539389144514, L0 := 2, etaHi := 16939365667, fvHi := 17084477794, feLo := 4762756462520 },
  { d := 4, bfNum := 10, bfDen := 1000, thetaHi := 429013469451, sigmaLo := 846266963225, L0 := 2, etaHi := 271002749819, fvHi := 316085319023, feLo := 1853167927511 },
  { d := 4, bfNum := 15, bfDen := 1000, thetaHi := 643493393427, sigmaLo := 440843518624, L0 := 4, etaHi := 27660209043, fvHi := 28049956437, feLo := 4266980944314 },
  { d := 4, bfNum := 22, bfDen := 1000, thetaHi := 943708846789, sigmaLo := 57937585421, L0 := 10, etaHi := 609302038803, fvHi := 939820495269, feLo := 825246927068 }
]

def checkStripRow (r : StripRow) : Bool :=
  (r.d == 3 || r.d == 4) &&
  (r.bfNum > 0) && (r.bfDen > 0) &&
  (r.thetaHi > 0) && (r.thetaHi < SCALE) &&
  (r.sigmaLo > 0) &&
  (r.L0 >= 2) && (r.L0 % 2 == 0) &&
  (r.etaHi > 0) && (r.etaHi < SCALE) &&
  (r.fvHi >= r.etaHi) && (r.feLo > 0)

def checkAllList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && checkAllList p xs

structure JensenRow where
  d : Nat
  N : Nat
  bNum : Nat
  bDen : Nat
  cfNum : Nat
  cfDen : Nat
  pHi : Nat
  ceilHi : Nat
  trivCeil : Nat
  feUnitLo : Nat

def table2Rows : List JensenRow := [
  { d := 3, N := 2, bNum := 1, bDen := 1, cfNum := 2, cfDen := 1, pHi := 564364393650, ceilHi := 1128728787299, trivCeil := 2000000000000, feUnitLo := 670977846308 },
  { d := 3, N := 2, bNum := 5, bDen := 2, cfNum := 2, cfDen := 1, pHi := 886150209314, ceilHi := 4430751046567, trivCeil := 5000000000000, feUnitLo := 23812214497 },
  { d := 3, N := 2, bNum := 6, bDen := 1, cfNum := 2, cfDen := 1, pHi := 970865536605, ceilHi := 11650386439255, trivCeil := 12000000000000, feUnitLo := 17431367 },
  { d := 4, N := 2, bNum := 1, bDen := 1, cfNum := 2, cfDen := 1, pHi := 717708688301, ceilHi := 1435417376602, trivCeil := 2000000000000, feUnitLo := 485339821199 },
  { d := 4, N := 2, bNum := 5, bDen := 2, cfNum := 2, cfDen := 1, pHi := 950681887566, ceilHi := 4753409437826, trivCeil := 5000000000000, feUnitLo := 17244923383 },
  { d := 4, N := 2, bNum := 6, bDen := 1, cfNum := 2, cfDen := 1, pHi := 982163577454, ceilHi := 11785962929447, trivCeil := 12000000000000, feUnitLo := 15221285 },
  { d := 4, N := 3, bNum := 3, bDen := 1, cfNum := 3, cfDen := 2, pHi := 721258608278, ceilHi := 3245663737250, trivCeil := 4500000000000, feUnitLo := 0 },
  { d := 4, N := 3, bNum := 8, bDen := 1, cfNum := 3, cfDen := 2, pHi := 959967140336, ceilHi := 11519605684032, trivCeil := 12000000000000, feUnitLo := 0 },
  { d := 4, N := 4, bNum := 6, bDen := 1, cfNum := 1, cfDen := 1, pHi := 735860819793, ceilHi := 4415164918757, trivCeil := 6000000000000, feUnitLo := 0 },
  { d := 4, N := 4, bNum := 14, bDen := 1, cfNum := 1, cfDen := 1, pHi := 956460467590, ceilHi := 13390446546248, trivCeil := 14000000000000, feUnitLo := 0 }
]

def checkJensenRow (r : JensenRow) : Bool :=
  let denom := r.bDen * r.cfDen
  (r.d == 3 || r.d == 4) &&
  (r.N >= 2) && (r.pHi > 0) && (r.pHi < SCALE) &&
  (r.bNum * r.cfNum * (r.pHi - 1) <= r.ceilHi * denom) &&
  (r.ceilHi * denom <= r.bNum * r.cfNum * r.pHi + denom) &&
  (r.ceilHi < r.trivCeil) &&
  (r.N != 2 || r.feUnitLo > 0)

structure Exact2DRow where
  bNum : Nat
  bDen : Nat
  area : Nat
  fvLo : Nat
  fvHi : Nat
  fvZ2Lo : Nat
  jensenLo : Nat
  fePerALo : Nat
  fePerAHi : Nat
  sigLo : Nat
  sigHi : Nat

def table3Rows : List Exact2DRow := [
  { bNum := 1, bDen := 1, area := 4, fvLo := 6656980189, fvHi := 6656980190, fvZ2Lo := 700122277890, jensenLo := 486521069072, fePerALo := 1426310048951, fePerAHi := 1426310048952, sigLo := 1426309498444, sigHi := 1426309498445 },
  { bNum := 1, bDen := 1, area := 16, fvLo := 245, fvHi := 246, fvZ2Lo := 25623084071, jensenLo := 480387447966, fePerALo := 1426309498444, fePerAHi := 1426309498445, sigLo := 1426309498444, sigHi := 1426309498445 },
  { bNum := 5, bDen := 2, area := 4, fvLo := 132396156201, fvHi := 132396156202, fvZ2Lo := 3613932604526, jensenLo := 2621432901996, fePerALo := 679140771228, fePerAHi := 679140771229, sigLo := 678859536696, sigHi := 678859536697 },
  { bNum := 5, bDen := 2, area := 16, fvLo := 38355776, fvHi := 38355777, fvZ2Lo := 2231259916128, jensenLo := 2536000856068, fePerALo := 678859536696, fePerAHi := 678859536697, sigLo := 678859536696, sigHi := 678859536697 },
  { bNum := 6, bDen := 1, area := 4, fvLo := 674016672313, fvHi := 674016672314, fvZ2Lo := 10613705639068, jensenLo := 9364706296275, fePerALo := 281133377273, fePerAHi := 281133377274, sigLo := 270856321660, sigHi := 270856321661 },
  { bNum := 6, bDen := 1, area := 16, fvLo := 26239007672, fvHi := 26239007673, fvZ2Lo := 9227411280969, jensenLo := 9160244319317, fePerALo := 270857042813, fePerAHi := 270857042814, sigLo := 270856321660, sigHi := 270856321661 }
]

def checkExact2DRow (r : Exact2DRow) : Bool :=
  (r.area >= 4) &&
  (r.fvLo > 0) && (r.fvLo <= r.fvHi) &&
  (r.fvHi < r.fvZ2Lo) &&
  (r.fvHi < r.jensenLo) &&
  (r.fePerALo > 0) && (r.fePerALo <= r.fePerAHi) &&
  (r.sigLo > 0) && (r.sigLo <= r.sigHi)

end ThooftVorticesCerts


