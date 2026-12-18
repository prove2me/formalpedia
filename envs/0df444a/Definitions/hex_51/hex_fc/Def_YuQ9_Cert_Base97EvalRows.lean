-- Prove2me | Definitions.hex_51.hex_fc.Def_YuQ9_Cert_Base97EvalRows
-- name    : YuQ9_Cert_Base97EvalRows
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:28:37.129847+00:00
-- url     : https://prove2.me/theorems/51fc88b7-711e-562b-a385-1287c17819a5
-- title:
--   YuQ9.Cert.Base97EvalRows: verbatim lift of upstream YuQ9/Cert/Base97EvalRows.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Base97EvalRows.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 67 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 563-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_2d.hex_e9.Def_YuHalf_Cert_Ball96
import Definitions.hex_8e.hex_66.Def_YuQ9_Cert_Ball96Ext
import Definitions.hex_7b.hex_1e.Def_YuQ9_Cert_Base97EvalTails
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Base97EvalRows`: Pure-`Init` Base97 Exclusions, Row Polynomials, and RHS Evaluators

Pure Lean 4 core (`Init` + `YuHalf.Cert.Ball96` + `YuQ9.Cert.Ball96Ext` + `YuQ9.Cert.Base97EvalTails`
only — **ZERO Mathlib imports**) implementing `BoxParams`, all 6 non-Fourier exclusions,
separable affine-coupled row polynomials (`h₀..h₄`, active rows `0..114`), and row RHS evaluators.
Re-exported by `YuQ9.Cert.Base97Eval`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.Base97Eval

open YuHalf.Cert

/-- Kernel-fast Boolean negation. -/
def bnot (x : Bool) : Bool := bsel x false true

/-! ## 1. Box Parameters, Canonical Tangents, and Certified Stein Minorants -/

/-- Exact rational box `[rLo, rHi] × [bLo, bHi] × [vLo, vHi]` with upper anchor `r0`,
precomputed `Ball96` enclosures, and `W₁` range guards. -/
structure BoxParams where
  rLo : RatPair
  rHi : RatPair
  r0  : RatPair
  bLo : RatPair
  bHi : RatPair
  vLo : RatPair
  vHi : RatPair
  rLoB : B
  rHiB : B
  r0B  : B
  bLoB : B
  bHiB : B
  vLoB : B
  vHiB : B
  allowW1Range : Bool := true
  allowW1Ge25  : Bool := true

namespace BoxParams

/-- Build `BoxParams` from exact rational endpoints, computing all `Ball96` balls via `qToB`. -/
def mkExact (rLo rHi r0 bLo bHi vLo vHi : RatPair)
    (allowW1Range : Bool := true) (allowW1Ge25 : Bool := true) : BoxParams :=
  { rLo, rHi, r0, bLo, bHi, vLo, vHi
    rLoB := qToB rLo, rHiB := qToB rHi, r0B := qToB r0
    bLoB := qToB bLo, bHiB := qToB bHi
    vLoB := qToB vLo, vHiB := qToB vHi
    allowW1Range, allowW1Ge25 }

/-- Build `BoxParams` with default upper anchor `r0 := rHi`. -/
def mkDefault (rLo rHi bLo bHi vLo vHi : RatPair)
    (allowW1Range : Bool := true) (allowW1Ge25 : Bool := true) : BoxParams :=
  mkExact rLo rHi rHi bLo bHi vLo vHi allowW1Range allowW1Ge25

/-- Rational ordering and domain check:
`0 ≤ rLo ≤ rHi ≤ r0 ≤ 1`, `0 ≤ bLo ≤ bHi ≤ 1`, `0 ≤ vLo ≤ vHi ≤ 1`, and all balls `ok`. -/
def valid (bp : BoxParams) : Bool :=
  band (qLe (0, 1) bp.rLo)
  (band (qLe bp.rLo bp.rHi)
  (band (qLe bp.rHi bp.r0)
  (band (qLe bp.r0 (1, 1))
  (band (qLe (0, 1) bp.bLo)
  (band (qLe bp.bLo bp.bHi)
  (band (qLe bp.bHi (1, 1))
  (band (qLe (0, 1) bp.vLo)
  (band (qLe bp.vLo bp.vHi)
  (band (qLe bp.vHi (1, 1))
  (band bp.rLoB.ok (band bp.rHiB.ok (band bp.r0B.ok
  (band bp.bLoB.ok (band bp.bHiB.ok (band bp.vLoB.ok bp.vHiB.ok)))))))))))))))

/-- Interval hull `[rLo, rHi]` in `Ball96`. -/
def rIvB (bp : BoxParams) : B := B.hull bp.rLoB bp.rHiB

end BoxParams

/-- Canonical 7 rational Khintchine tangent points `TS` matching `YuQ9.Base97.Rows.TS_val`. -/
def tsRat : Nat → RatPair
  | 0 => (5, 8)
  | 1 => (7, 10)
  | 2 => (3, 4)
  | 3 => (4, 5)
  | 4 => (17, 20)
  | 5 => (9, 10)
  | _ => (19, 20)

/-- `Ball96` enclosure of `TS[j]`. -/
def tsB (j : Nat) : B := qToB (tsRat j)

/-- Scale `10^{12}` for the 5 certified Stein-kernel quartic minorants (`SteinCert.S12`). -/
def steinS12 : Nat := 1000000000000

/-- The 5 certified Stein-kernel minorants `(a12, b12, c12, d12)` (`SteinCert.minorant0..4`). -/
def steinMinorant : Nat → Nat × Nat × Nat × Nat
  | 0 => (1620921068920, 1962609121626, 722953396459, 30875290995)
  | 1 => (1549469732542, 1782976197519, 611725571318, 22025384679)
  | 2 => (1491735769901, 1645193723073, 529540197064, 16271179549)
  | 3 => (1347910613635, 1320889820058, 344875100254, 6214575320)
  | _ => (1044759480500, 675324120114, 0, 0)

/-- Evaluate `minorantMomentLB j M δbar2` in `Ball96`. -/
def steinMinorantLBB (j : Nat) (mB dbar2B : B) : B :=
  let (a12, b12, c12, d12) := steinMinorant j
  let num := B.sub (B.add (B.sub (B.ofInt (Int.ofNat a12))
                                 (B.mul (B.ofInt (Int.ofNat b12)) mB))
                          (B.mul (B.ofInt (Int.ofNat c12)) (B.sub B.one dbar2B)))
                   (B.mul B.three (B.ofInt (Int.ofNat d12)))
  B.div num (B.ofInt (Int.ofNat steinS12))

/-- Evaluate `steinBootI M δbar2` in `Ball96` matching `YuQ9.Base97.Stein.steinBootI`. -/
def steinBootIB (mB dbar2B : B) : B :=
  let m0 := steinMinorantLBB 0 mB dbar2B
  let m1 := steinMinorantLBB 1 mB dbar2B
  let m2 := steinMinorantLBB 2 mB dbar2B
  let m3 := steinMinorantLBB 3 mB dbar2B
  let m4 := steinMinorantLBB 4 mB dbar2B
  B.min (B.ofRat 3 4)
    (B.max (B.ofRat 3 8) (B.max m0 (B.max m1 (B.max m2 (B.max m3 m4)))))

/-- Lower bound `w_min` on `β² + v`: `max(2/5, B_lo² + V_lo)` when `allowW1Ge25 = true`,
and `B_lo² + V_lo` unconditionally otherwise. -/
def boxWMinB (bp : BoxParams) : B :=
  let wLo := B.add (B.sq bp.bLoB) bp.vLoB
  bsel bp.allowW1Ge25 (B.max (B.ofRat 2 5) wLo) wLo

/-- Always-`2/5`-clamped `w_min = max(2/5, B_lo² + V_lo)` for Rows `76..96`. -/
def rowWMinB (bp : BoxParams) : B :=
  B.max (B.ofRat 2 5) (B.add (B.sq bp.bLoB) bp.vLoB)

/-- `C₀ = 1 / √(1 - B_hi² / w_min)` gated by `B_hi² < w_min`. -/
def khintchineC0B (bHi2B wMinB : B) : B :=
  gateB (B.lt bHi2B wMinB)
    (B.inv (B.sqrt (B.sub B.one (B.div bHi2B wMinB))))

/-- Refined Khintchine cap `κ (C₀ / 2 - 1 / 8)`. -/
def khintchineRefCapB (c0B : B) : B :=
  B.mul kappaB (B.sub (B.scalePow2 c0B (-1)) (B.ofRat 1 8))

/-- Stein97 bootstrap cap `κ (C₀ / 2 - I / 3)`. -/
def khintchineSteinCapB (bHi2B wMinB c0B : B) : B :=
  B.withStrict (B.div bHi2B wMinB) fun dbar2 =>
  B.withStrict (B.min B.one (B.mul kappaB
    (B.add B.one (B.mul (B.sub (B.scalePow2 c0B (-1)) (B.ofRat 1 8)) dbar2)))) fun mB =>
  B.withStrict (steinBootIB mB dbar2) fun iB =>
  B.mul kappaB (B.sub (B.scalePow2 c0B (-1)) (B.div iB B.three))

/-! ## 2. Six Non-Fourier Box Exclusion Checkers -/

/-- Exclusion (1) `w1_range`: excludes a box if `B_lo² + V_lo > 29/32` (when `allowW1Range`)
or `B_hi² + V_hi < 2/5` (when `allowW1Ge25`). -/
def exclW1RangeOK (bp : BoxParams) : Bool :=
  band bp.valid
    (bor (band bp.allowW1Range (qLt (29, 32) (qAdd (qMul bp.bLo bp.bLo) bp.vLo)))
         (band bp.allowW1Ge25  (qLt (qAdd (qMul bp.bHi bp.bHi) bp.vHi) (2, 5))))

/-- Exclusion (1b) `w1_gt_2_5` (Claim 4 mid subcover where `W₁ ≤ 2/5`):
excludes a box if `B_lo² + V_lo > 2/5`. -/
def exclW1Gt25OK (bp : BoxParams) : Bool :=
  band bp.valid (qLt (2, 5) (qAdd (qMul bp.bLo bp.bLo) bp.vLo))

/-- Exclusion (2) `source_parseval`: excludes a box if `B_lo + V_lo > 1`. -/
def exclSourceParsevalOK (bp : BoxParams) : Bool :=
  band bp.valid (qLt (1, 1) (qAdd bp.bLo bp.vLo))

/-- Exclusion (3) `island_khintchine`: unconditional Khintchine exclusion (`Rows.excl_island_khintchine`). -/
def exclIslandKhintchineOK (bp : BoxParams) : Bool :=
  band bp.valid
    (B.withStrict (B.add (B.sq bp.bLoB) bp.vLoB) fun wLo =>
     B.withStrict (B.sq bp.bHiB) fun bHi2 =>
     band (B.lt bHi2 wLo)
       (B.withStrict (B.sqrt wLo) fun s =>
        B.withStrict (B.sqrt (B.mul wLo (B.sub wLo bHi2))) fun den =>
        band (B.pos den)
          (B.lt (B.mul kappaB (B.add B.one (B.div bHi2 den))) s)))

/-- Helper: check tangent exclusion `s³ / 2 < A V_lo + min(D B_lo², D B_hi²)` at a given `sB`. -/
def exclTangentAtOK (bLo2B bHi2B vLoB capB sB : B) : Bool :=
  B.withStrict (B.sub (B.mul (B.ofRat 3 2) sB) kappaB) fun aB =>
  B.withStrict (B.sub aB capB) fun dB =>
  band (B.nonneg sB)
    (band (B.nonneg aB)
      (B.lt (B.scalePow2 (B.powNat sB 3) (-1))
        (B.add (B.mul aB vLoB) (B.min (B.mul dB bLo2B) (B.mul dB bHi2B)))))

/-- Check tangent exclusion across all 7 canonical `TS` tangent points. -/
def exclTangentTSOK (bLo2B bHi2B vLoB capB : B) : Bool :=
  bor (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 0))
  (bor (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 1))
  (bor (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 2))
  (bor (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 3))
  (bor (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 4))
  (bor (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 5))
       (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 6)))))))

/-- Exclusion (4) `refined` (`Rows.excl_refined`, using `w_min = boxWMinB bp`). -/
def exclRefinedOK (bp : BoxParams) : Bool :=
  band bp.valid
    (B.withStrict (boxWMinB bp) fun wMin =>
     B.withStrict (B.sq bp.bHiB) fun bHi2 =>
     band (B.lt bHi2 wMin)
       (B.withStrict (khintchineC0B bHi2 wMin) fun c0 =>
        B.withStrict (khintchineRefCapB c0) fun cap =>
        exclTangentTSOK (B.sq bp.bLoB) bHi2 bp.vLoB cap))

/-- Exclusion (5) `stein97` (`Rows.excl_stein97`, using `w_min = boxWMinB bp`). -/
def exclStein97OK (bp : BoxParams) : Bool :=
  band bp.valid
    (B.withStrict (boxWMinB bp) fun wMin =>
     B.withStrict (B.sq bp.bHiB) fun bHi2 =>
     band (B.lt bHi2 wMin)
       (B.withStrict (khintchineC0B bHi2 wMin) fun c0 =>
        B.withStrict (khintchineSteinCapB bHi2 wMin c0) fun cap =>
        exclTangentTSOK (B.sq bp.bLoB) bHi2 bp.vLoB cap))

/-! ## 3. Separable Affine-Coupled Row Polynomial Representation & Row Guards -/

/-- The 3 discrete source states `(c, d) ∈ {(-1, 0), (0, 1), (+1, 0)}`. -/
inductive SrcState : Type
  | neg1
  | zero
  | pos1
  deriving DecidableEq, Repr

/-- Source value `c ∈ {-1, 0, +1}` in `Ball96`. -/
def SrcState.cB : SrcState → B
  | .neg1 => B.negOne
  | .zero => B.zero
  | .pos1 => B.one

/-- Source indicator `d = 1 - c² ∈ {0, 1}` in `Ball96`. -/
def SrcState.dB : SrcState → B
  | .neg1 => B.zero
  | .zero => B.one
  | .pos1 => B.zero

/-- Separable affine-coupled row polynomial for a fixed source state `c ∈ {-1, 0, +1}`:
`P_c(a, b, y) = F_c(a, b) + a * A_c(y) + b * B_c(y) + C_c(y)
                - wU * (√u₁ + √u₂)/2 - wB * √b - wOB * √(1 - b) - wV * (√v₁ + √v₂)/2`. -/
structure SepRowPoly where
  polyF : List (Nat × Nat × B)
  polyA : List B
  polyB : List B
  polyC : List B
  wU    : B := B.zero
  wB    : B := B.zero
  wOB   : B := B.zero
  wV    : B := B.zero

namespace SepRowPoly

/-- Zero row polynomial. -/
def zero : SepRowPoly := ⟨[], [], [], [], B.zero, B.zero, B.zero, B.zero⟩

/-- Invalid row polynomial (marks every `evalB` result `ok = false`). -/
def invalid : SepRowPoly :=
  let bad : B := ⟨0, 0, false⟩
  ⟨[], [], [], [bad], B.zero, B.zero, B.zero, B.zero⟩

/-- Evaluate a univariate ascending-power list `∑ k, coeff_k * y^k` via Horner's rule in `B`. -/
def evalUniB : List B → B → B
  | [], _ => B.zero
  | c :: cs, yB => B.add c (B.mul yB (evalUniB cs yB))

/-- Evaluate a bivariate monomial list `∑ (i, j, c), c * a^i * b^j` in `B`. -/
def evalBiB : List (Nat × Nat × B) → B → B → B
  | [], _, _ => B.zero
  | (i, j, c) :: rest, aB, bB =>
    B.add (B.mul c (B.mul (B.powNat aB i) (B.powNat bB j))) (evalBiB rest aB bB)

/-- Evaluate `SepRowPoly` at `(aB, bB, yB)` in `Ball96`. -/
def evalB (p : SepRowPoly) (aB bB yB : B) : B :=
  let polyPart :=
    B.add (B.add (evalBiB p.polyF aB bB) (B.mul aB (evalUniB p.polyA yB)))
          (B.add (B.mul bB (evalUniB p.polyB yB)) (evalUniB p.polyC yB))
  let radU := bsel (B.exactEq p.wU B.zero) B.zero
    (let u1 := B.scalePow2 (B.add (B.sub B.one bB) aB) (-1)
     let u2 := B.scalePow2 (B.sub (B.sub B.one bB) aB) (-1)
     B.mul p.wU (B.scalePow2 (B.add (B.sqrtNonneg u1) (B.sqrtNonneg u2)) (-1)))
  let radB := bsel (B.exactEq p.wB B.zero) B.zero (B.mul p.wB (B.sqrtNonneg bB))
  let radOB := bsel (B.exactEq p.wOB B.zero) B.zero (B.mul p.wOB (B.sqrtNonneg (B.sub B.one bB)))
  let radV := bsel (B.exactEq p.wV B.zero) B.zero
    (let v1 := B.scalePow2 (B.add (B.add B.one bB) aB) (-1)
     let v2 := B.scalePow2 (B.sub (B.add B.one bB) aB) (-1)
     B.mul p.wV (B.scalePow2 (B.add (B.sqrtNonneg v1) (B.sqrtNonneg v2)) (-1)))
  B.sub polyPart (B.add (B.add radU radB) (B.add radOB radV))

end SepRowPoly

/-- Hard-banned slots: biased/balanced Hellinger (`38, 39, 67`), banked Q7 (`68`),
affine Khintchine (`69..75`), banked Q8 (`97`). -/
def isBannedRow (idx : Nat) : Bool :=
  bor (Nat.beq idx 38)
  (bor (Nat.beq idx 39)
  (bor (band (Nat.ble 67 idx) (Nat.ble idx 75))
       (Nat.beq idx 97)))

/-- Active Base97 / HC / RHC row indices (`0..37, 40..66, 76..96, 99..114`),
hard-rejecting banned slots and Fourier slot `98`. -/
def isActiveBase97Row (idx : Nat) : Bool :=
  band (Nat.ble idx 114) (band (bnot (isBannedRow idx)) (bnot (Nat.beq idx 98)))

/-- Whether row `idx` is active AND permitted under the box's `W₁` range flags. -/
def isRowAllowed (bp : BoxParams) (idx : Nat) : Bool :=
  band (isActiveBase97Row idx)
    (bsel (Nat.beq idx 5) bp.allowW1Range
      (bsel (bor (Nat.beq idx 6) (band (Nat.ble 76 idx) (Nat.ble idx 96)))
        bp.allowW1Ge25 true))

/-! ## 4. Shared Row Constants & Exact Binomial Expansions for HC Rows -/

/-- Exact odd double factorial `(2 j - 1)!!` for `j = 0..6`. -/
def dfactOddNat : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | 3 => 15
  | 4 => 105
  | 5 => 945
  | 6 => 10395
  | n + 1 => Nat.mul (Nat.add (Nat.mul 2 n) 1) (dfactOddNat n)

/-- Small binomial coefficient `C(n, k)` (kernel-fast for `n ≤ 10`). -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => Nat.add (chooseNat n k) (chooseNat n (k + 1))

/-- Upper secant `(secSlope, secInt)` of `v ↦ v^j` on `[V_lo, V_hi]` matching `CoreRows.secSlope/secInt`. -/
def secPowB (bp : BoxParams) (j : Nat) : B × B :=
  bsel (qEq bp.vLo bp.vHi)
    (B.mul (B.ofInt (Int.ofNat j)) (B.powNat bp.vLoB (Nat.sub j 1)),
     B.mul (B.ofInt (Int.sub 1 (Int.ofNat j))) (B.powNat bp.vLoB j))
    (B.withStrict (B.powNat bp.vLoB j) fun vloJ =>
     B.withStrict (B.div (B.sub (B.powNat bp.vHiB j) vloJ) (B.sub bp.vHiB bp.vLoB)) fun sB =>
     (sB, B.sub vloJ (B.mul sB bp.vLoB)))

/-- Linear secant `(m, z)` through `(B_lo, vLoB)` and `(B_hi, vHiB)` matching `CoreRows.row_hc_*` & `Rows.row99..110`. -/
def secLinB (bp : BoxParams) (vLoB vHiB : B) : B × B :=
  bsel (qEq bp.bLo bp.bHi)
    (⟨B.cO, 0, band vLoB.ok vHiB.ok⟩, vLoB)
    (B.withStrict (B.div (B.sub vHiB vLoB) (B.sub bp.bHiB bp.bLoB)) fun mB =>
     (mB, B.sub vLoB (B.mul mB bp.bLoB)))

/-- `cap3 = √(3 V_hi³)`. -/
def cap3B (bp : BoxParams) : B :=
  B.sqrtNonneg (B.mul B.three (B.powNat bp.vHiB 3))

/-- `d2cap = V_hi * min(1, √(3 B_hi))`. -/
def d2capB (bp : BoxParams) : B :=
  B.mul bp.vHiB (B.min B.one (B.sqrtNonneg (B.mul B.three bp.bHiB)))

/-- `d4cap = V_hi² * min(3, √(105 B_hi))`. -/
def d4capB (bp : BoxParams) : B :=
  B.mul (B.sq bp.vHiB) (B.min B.three (B.sqrtNonneg (B.mul (B.ofInt 105) bp.bHiB)))

/-- `cap5 = √(45 V_hi⁵)`. -/
def cap5B (bp : BoxParams) : B :=
  B.sqrtNonneg (B.mul (B.ofInt 45) (B.powNat bp.vHiB 5))

/-- `err3 = √(6 * max(0, 1 - B_lo - V_lo) * V_hi³)`. -/
def err3B (bp : BoxParams) : B :=
  let et := B.max B.zero (B.sub (B.sub B.one bp.bLoB) bp.vLoB)
  B.sqrtNonneg (B.mul (B.mul B.six et) (B.powNat bp.vHiB 3))

/-- Regression error `e_a = 20 B_hi² cap3 + dv (10 cap3 + (15/2) V_hi²)`. -/
def eaB (bp : BoxParams) : B :=
  B.withStrict (cap3B bp) fun c3 =>
  B.withStrict (B.scalePow2 (B.sub bp.vHiB bp.vLoB) (-1)) fun dv =>
  B.add (B.mul (B.mul (B.ofInt 20) (B.sq bp.bHiB)) c3)
        (B.mul dv (B.add (B.mul (B.ofInt 10) c3) (B.mul (B.ofRat 15 2) (B.sq bp.vHiB))))

/-- Regression error `e_b = 8 B_hi² d2cap + 6 dv d2cap`. -/
def ebB (bp : BoxParams) : B :=
  B.withStrict (d2capB bp) fun d2 =>
  B.withStrict (B.scalePow2 (B.sub bp.vHiB bp.vLoB) (-1)) fun dv =>
  B.mul (B.add (B.mul B.eight (B.sq bp.bHiB)) (B.mul B.six dv)) d2

/-- Regression error `e_β = 3 db V_hi²`. -/
def ebetaB (bp : BoxParams) : B :=
  let db := B.scalePow2 (B.sub bp.bHiB bp.bLoB) (-1)
  B.mul (B.mul B.three db) (B.sq bp.vHiB)

/-- Forward HC exponent `k / (1 + (k - 1) r₀²)`. -/
def hcExpB (bp : BoxParams) (k : Nat) : B :=
  B.div (B.ofInt (Int.ofNat k))
        (B.add B.one (B.mul (B.ofInt (Int.ofNat (Nat.sub k 1))) (B.sq bp.r0B)))

/-- Borell `√·`-RHC exponent `1 / (2 - r₀²)`. -/
def rhcExpB (bp : BoxParams) : B :=
  B.inv (B.sub B.two (B.sq bp.r0B))

/-- Expand `(1 + s b)^m` into `[(0, l, C(m,l) * s^l)]` (for `s ∈ {-1, +1}`). -/
def binomOnePlusB (m : Nat) (negSign : Bool) : List (Nat × Nat × B) :=
  let rec go (l : Nat) : List (Nat × Nat × B) :=
    let cNat := chooseNat m l
    let cInt : Int := bsel (band negSign (Nat.beq (Nat.mod l 2) 1))
                           (Int.neg (Int.ofNat cNat)) (Int.ofNat cNat)
    let term := (0, l, B.ofInt cInt)
    match l with
    | 0 => [term]
    | l' + 1 => term :: go l'
  go m

/-- Expand `2^{-k} ∑_{0 ≤ 2j ≤ k} C(k, 2j) a^{2j} (1 ± b)^{k - 2j}` for `(u₁^k+u₂^k)/2` (`negB = true`)
and `(v₁^k+v₂^k)/2` (`negB = false`). -/
def hcUVPolyF (k : Nat) (negB : Bool) : List (Nat × Nat × B) :=
  let den := Nat.pow 2 k
  let rec goJ (j : Nat) : List (Nat × Nat × B) :=
    let twoJ := Nat.mul 2 j
    let rem := Nat.sub k twoJ
    let cJ := chooseNat k twoJ
    let rec goL (l : Nat) : List (Nat × Nat × B) :=
      let cNat := Nat.mul cJ (chooseNat rem l)
      let cInt : Int := bsel (band negB (Nat.beq (Nat.mod l 2) 1))
                             (Int.neg (Int.ofNat cNat)) (Int.ofNat cNat)
      let term := (twoJ, l, B.ofRat cInt den)
      match l with
      | 0 => [term]
      | l' + 1 => term :: goL l'
    let cur := goL rem
    match j with
    | 0 => cur
    | j' + 1 => List.append cur (goJ j')
  goJ (Nat.div k 2)

/-- Expand `(f₁^k + (1 - f₁)^k + f₂^k + (1 - f₂)^k) / 4` where `f₁ = (1 + a + r₀ b)/2`,
`f₂ = (1 + a - r₀ b)/2`:
`2^{-k} ∑_{m=0}^{⌊k/2⌋} ∑_{l=0}^m C(k, 2m) C(2m, 2l) r₀^{2l} a^{2m - 2l} b^{2l}`. -/
def hcFPolyF (k : Nat) (r0B : B) : List (Nat × Nat × B) :=
  let den := Nat.pow 2 k
  let r02 := B.sq r0B
  let rec goM (m : Nat) : List (Nat × Nat × B) :=
    let twoM := Nat.mul 2 m
    let cM := chooseNat k twoM
    let rec goL (l : Nat) : List (Nat × Nat × B) :=
      let twoL := Nat.mul 2 l
      let cNat := Nat.mul cM (chooseNat twoM twoL)
      let coeff := B.mul (B.ofRat (Int.ofNat cNat) den) (B.powNat r02 l)
      let term := (Nat.sub twoM twoL, twoL, coeff)
      match l with
      | 0 => [term]
      | l' + 1 => term :: goL l'
    let cur := goL m
    match m with
    | 0 => cur
    | m' + 1 => List.append cur (goM m')
  goM (Nat.div k 2)

/-! ## 5. Equality (`h₀..h₄`) and Row (`0..114`) Polynomial & RHS Evaluators -/

/-- Separable polynomial of equality `h_j` (`j ∈ 0..4`) anchored at `r = bp.r0`. -/
def evalEqPoly (bp : BoxParams) (j : Nat) (st : SrcState) : SepRowPoly :=
  let c := st.cB
  let d := st.dB
  let r0 := bp.r0B
  match j with
  | 0 => ⟨[], [], [], [B.one], B.zero, B.zero, B.zero, B.zero⟩
  | 1 => ⟨[(0, 1, B.one)], [], [], [B.neg d], B.zero, B.zero, B.zero, B.zero⟩
  | 2 => ⟨[], [], [], [B.zero, c, B.negOne], B.zero, B.zero, B.zero, B.zero⟩
  | 3 => ⟨[], [B.zero, B.one], [], [B.zero, B.zero, B.neg r0], B.zero, B.zero, B.zero, B.zero⟩
  | 4 =>
    let r02 := B.sq r0
    let r03 := B.mul r02 r0
    let inv3 := B.ofRat 1 3
    ⟨[], [B.zero, B.zero, B.zero, inv3], [],
     [B.zero, B.zero, B.zero, B.mul (B.neg (B.mul r03 c)) inv3,
      B.mul (B.neg (B.mul r0 (B.sub B.one r02))) inv3],
     B.zero, B.zero, B.zero, B.zero⟩
  | _ => SepRowPoly.invalid

/-- RHS of equality `h_j` (`1` for `j = 0`, `0` for `j = 1..4`, invalid otherwise). -/
def evalEqRhs : Nat → B
  | 0 => B.one
  | 1 | 2 | 3 | 4 => B.zero
  | _ => ⟨0, 0, false⟩

/-- Helper: McCormick `(B0, V0, σ)` for Rows `7..10`. -/
def mcCormickSpec (bp : BoxParams) (idx : Nat) : B × B × B :=
  match idx with
  | 7  => (bp.bLoB, bp.vLoB, B.one)
  | 8  => (bp.bHiB, bp.vHiB, B.one)
  | 9  => (bp.bLoB, bp.vHiB, B.negOne)
  | _  => (bp.bHiB, bp.vLoB, B.negOne)

/-- Helper: `(z, B0, V0)` for coupled `(d, Y²)` Rows `26..33`. -/
def coupledDY2Spec (bp : BoxParams) (idx : Nat) : B × B × B :=
  match idx with
  | 26 => (B.half,   bp.bLoB, bp.vLoB)
  | 27 => (B.half,   bp.bHiB, bp.vHiB)
  | 28 => (B.one,    bp.bLoB, bp.vLoB)
  | 29 => (B.one,    bp.bHiB, bp.vHiB)
  | 30 => (B.two,    bp.bLoB, bp.vLoB)
  | 31 => (B.two,    bp.bHiB, bp.vHiB)
  | 32 => (B.negOne, bp.bLoB, bp.vHiB)
  | _  => (B.negOne, bp.bHiB, bp.vLoB)

/-- Helper: `z` for coupled `(c, Y³)` Rows `34..37`. -/
def coupledCY3Z : Nat → B
  | 34 => B.ofRat 1 8
  | 35 => B.ofRat 1 4
  | 36 => B.half
  | _  => B.one

/-- Helper: `k` for forward HC Rows `40..49` (`k ∈ {2,3,4,6,8}`). -/
def hc40K : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | _ => 8

/-- Helper: `(z3, z5)` for chaos Rows `58..66`. -/
def chaosZ3Z5 (idx : Nat) : B × B :=
  let off := Nat.sub idx 58
  let z3 := match Nat.div off 3 with
    | 0 => B.ofRat 1 8
    | 1 => B.ofRat 1 4
    | _ => B.half
  let z5 := match Nat.mod off 3 with
    | 0 => B.ofRat (-1) 32
    | 1 => B.ofRat (-1) 16
    | _ => B.ofRat (-1) 8
  (z3, z5)

/-- Helper: `k` for complement HC Rows `103..106` & `107..110` (`k ∈ {2,3,4,6}`). -/
def hcCompK : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | _ => 6

/-- Helper: `k` for full-cube HC Rows `111..114` (`k ∈ {3,4,6,8}`). -/
def hcFullK : Nat → Nat
  | 0 => 3
  | 1 => 4
  | 2 => 6
  | _ => 8

/-- Separable polynomial of active Base97 / HC / RHC row `idx ∈ [0..114]` anchored at `r = bp.r0`
(returns `SepRowPoly.invalid` on banned/disallowed slots). -/
def evalRowPoly (bp : BoxParams) (idx : Nat) (st : SrcState) : SepRowPoly :=
  if bnot (isRowAllowed bp idx) then SepRowPoly.invalid
  else
  let c := st.cB
  let d := st.dB
  let r0 := bp.r0B
  let bSum := B.add bp.bLoB bp.bHiB
  let bm := B.scalePow2 bSum (-1)
  let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
  let cb := B.sub (B.mul bSum d) (B.mul bp.bLoB bp.bHiB)
  if Nat.beq idx 0 then ⟨[], [], [], [d], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 1 then ⟨[], [], [], [B.neg d], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 2 then ⟨[], [], [], [B.zero, B.zero, B.one], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 3 then ⟨[], [], [], [B.zero, B.zero, B.negOne], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 4 then ⟨[], [], [], [d, B.zero, B.one], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 5 then ⟨[], [], [], [B.mul (B.scalePow2 bm 1) d, B.zero, B.one], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 6 then ⟨[], [], [], [B.neg (B.mul bSum d), B.zero, B.negOne], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 10 then
    let (b0, v0, sig) := mcCormickSpec bp idx
    let r02 := B.sq r0
    let om := B.sub B.one r02
    ⟨[], [], [B.zero, B.zero, B.neg sig],
     [B.mul sig (B.mul om (B.mul v0 d)), B.zero, B.mul sig (B.add (B.mul r02 d) (B.mul om b0))],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 11 then
    let r02 := B.sq r0
    let r04 := B.sq r02
    ⟨[(2, 0, B.one)], [], [], [B.mul r04 d, B.zero, B.neg (B.mul r02 (B.sub B.one r02))],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 12 then
    let r02 := B.sq r0
    ⟨[(2, 0, B.one), (1, 0, B.neg (B.mul r02 c))], [], [],
     [B.zero, B.zero, B.neg (B.mul r02 (B.sub B.one r0))],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 13 then
    ⟨[(0, 2, B.one), (0, 1, B.neg (B.mul r0 d))], [], [],
     [B.neg (B.mul (B.sub B.one r0) cb)],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 14 then
    let om := B.sub B.one r0
    let od := B.sub B.one d
    let qtr := B.ofRat 1 4
    let c0 := B.scalePow2 (B.sub (B.sub B.one (B.mul r0 od))
                                 (B.mul om (B.add (B.sub B.one (B.scalePow2 d 1)) cb))) (-2)
    ⟨[(2, 0, qtr), (1, 0, B.scalePow2 (B.neg (B.mul r0 c)) (-2)),
      (0, 2, qtr), (0, 1, B.scalePow2 (B.add B.negTwo (B.mul r0 od)) (-2))],
     [], [], [c0], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 15 then
    let r02 := B.sq r0
    let r03 := B.mul r02 r0
    let k := B.mul r02 (B.sub B.one r0)
    ⟨[(2, 0, B.one), (0, 2, r02), (1, 0, B.neg (B.mul r02 c)), (0, 1, B.neg (B.mul r03 d))],
     [], [], [B.neg (B.mul k cb), B.zero, B.neg k], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 16 then
    let r02 := B.sq r0
    let k := B.mul r02 (B.sub B.one r02)
    ⟨[(2, 0, B.one), (0, 2, r02)], [], [], [B.neg (B.mul k cb), B.zero, B.neg k],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 21 then
    let j := Nat.sub idx 15
    let (s, _) := secPowB bp j
    let invDf := B.ofRat 1 (dfactOddNat j)
    let cList := match j with
      | 2 => [B.zero, B.zero, B.neg s, B.zero, invDf]
      | 3 => [B.zero, B.zero, B.neg s, B.zero, B.zero, B.zero, invDf]
      | 4 => [B.zero, B.zero, B.neg s, B.zero, B.zero, B.zero, B.zero, B.zero, invDf]
      | 5 => [B.zero, B.zero, B.neg s, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, invDf]
      | _ => [B.zero, B.zero, B.neg s, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, invDf]
    ⟨[], [], [], cList, B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 22 then
    ⟨[], [], [], [B.zero, B.zero, B.sub (B.mul B.six vm) (B.scalePow2 (B.sq bp.bHiB) 1), B.zero, B.negOne],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 23 then
    ⟨[], [], [], [B.zero, B.zero, B.scalePow2 vm 1, B.zero, B.negOne],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 24 then
    let (s3, _) := secPowB bp 3
    ⟨[], [], [], [B.zero, B.zero, B.neg (B.scalePow2 s3 1), B.zero, bp.vLoB, B.zero, B.ofRat (-1) 15],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 25 then
    let (s2, _) := secPowB bp 2
    let c2 := B.sub (B.mul B.six (B.sq vm)) (B.mul (B.mul (B.ofRat 8 5) (B.sq bp.bHiB)) s2)
    let c4 := B.div (B.sub (B.mul B.eight (B.sq bp.bLoB)) (B.mul (B.ofInt 15) bp.vHiB)) (B.ofInt 15)
    ⟨[], [], [], [B.zero, B.zero, c2, B.zero, c4, B.zero, B.ofRat 1 15],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 33 then
    let (z, b0, v0) := coupledDY2Spec bp idx
    let k := B.mul (B.powNat r0 3) (B.sub B.one r0)
    let z2 := B.sq z
    let c0 := B.sub (B.neg (B.mul (B.sub B.one r0) cb))
                    (B.mul k (B.add (B.mul (B.scalePow2 z 1) (B.sub (B.mul b0 v0) (B.mul v0 d)))
                                    (B.mul z2 (B.sq vm))))
    let c2 := B.neg (B.mul k (B.sub (B.mul (B.scalePow2 z 1) (B.sub d b0))
                                    (B.mul (B.scalePow2 z2 1) vm)))
    let c4 := B.neg (B.mul k z2)
    ⟨[(0, 2, B.one), (0, 1, B.neg (B.mul r0 d))], [], [],
     [c0, B.zero, c2, B.zero, c4], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 37 then
    let z := coupledCY3Z idx
    let r02 := B.sq r0
    let k := B.mul (B.powNat r0 5) (B.sub B.one r0)
    let z2 := B.sq z
    let (s3, i3) := secPowB bp 3
    let c0 := B.neg (B.mul (B.mul k z2) (B.mul (B.ofRat 3 2) i3))
    let c2 := B.sub (B.neg (B.mul r02 (B.sub B.one r0)))
                    (B.mul (B.mul k z2) (B.mul (B.ofRat 3 2) s3))
    let c3 := B.neg (B.mul (B.mul k (B.scalePow2 z 1)) c)
    let c4 := B.mul k (B.add (B.scalePow2 z 1) (B.mul (B.mul (B.ofRat 9 4) z2) bp.vLoB))
    let c6 := B.neg (B.mul (B.mul k (B.ofRat 3 4)) z2)
    ⟨[(2, 0, B.one), (1, 0, B.neg (B.mul r02 c))], [], [],
     [c0, B.zero, c2, c3, c4, B.zero, c6], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 49 then
    let off := Nat.sub idx 40
    let k := hc40K (Nat.div off 2)
    let e := hcExpB bp k
    if Nat.beq (Nat.mod off 2) 0 then
      let uLo := rpow01Ball (B.scalePow2 (B.sub B.one bp.bLoB) (-1)) e
      let uHi := rpow01Ball (B.scalePow2 (B.sub B.one bp.bHiB) (-1)) e
      let (m, _) := secLinB bp uLo uHi
      ⟨hcUVPolyF k true, [], [], [B.neg (B.mul m d)], B.zero, B.zero, B.zero, B.zero⟩
    else
      let uLo := rpow01Ball bp.bLoB e
      let uHi := rpow01Ball bp.bHiB e
      let (m, _) := secLinB bp uLo uHi
      ⟨[(0, k, B.one)], [], [], [B.neg (B.mul m d)], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 50 then
    let r02 := B.sq r0
    let r05 := B.powNat r0 5
    let k := B.mul (B.powNat r0 3) (B.sub B.one r02)
    let q6 := B.mul (B.mul r0 (B.sub B.one r02)) (B.sub B.two (B.mul B.three r02))
    let (s3, _) := secPowB bp 3
    ⟨[], [B.zero, B.zero, B.zero, B.zero, B.zero, B.ofRat 1 15], [],
     [B.zero, B.zero, B.neg (B.mul k s3),
      B.neg (B.mul (B.mul (B.ofRat 2 3) (B.mul k vm)) c),
      B.mul (B.ofRat 1 6) (B.mul k vm),
      B.neg (B.div (B.mul r05 c) (B.ofInt 15)),
      B.neg (B.div q6 (B.ofInt 30))],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 51 then
    let r02 := B.sq r0
    let r05 := B.powNat r0 5
    let k := B.mul (B.powNat r0 3) (B.sub B.one r02)
    let q6 := B.mul (B.mul r0 (B.sub B.one r02)) (B.sub B.two (B.mul B.three r02))
    ⟨[], [B.zero, B.zero, B.zero, B.zero, B.zero, B.ofRat (-1) 15], [],
     [B.zero, B.zero, B.mul (B.mul B.three k) (B.sq vm),
      B.mul (B.mul (B.ofRat 2 3) (B.mul k vm)) c,
      B.neg (B.mul (B.ofRat 1 6) (B.mul k vm)),
      B.div (B.mul r05 c) (B.ofInt 15),
      B.div q6 (B.ofInt 30)],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 52 then
    let r02 := B.sq r0
    let r04 := B.sq r02
    let k2 := B.mul r02 (B.sub B.one r02)
    let hs := B.mul (B.sub B.one r02) (B.sub B.one (B.mul B.three r02))
    let (s2, _) := secPowB bp 2
    ⟨[], [], [B.zero, B.zero, B.zero, B.zero, B.ofRat 1 3],
     [B.zero, B.zero, B.neg (B.mul (B.scalePow2 k2 1) (B.add (B.mul vm d) (B.mul bp.bHiB s2))),
      B.zero, B.neg (B.div (B.add (B.mul r04 d) (B.mul bm hs)) B.three)],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 53 then
    let r02 := B.sq r0
    let r04 := B.sq r02
    let k2 := B.mul r02 (B.sub B.one r02)
    let hs := B.mul (B.sub B.one r02) (B.sub B.one (B.mul B.three r02))
    ⟨[], [], [B.zero, B.zero, B.zero, B.zero, B.ofRat (-1) 3],
     [B.zero, B.zero, B.mul (B.scalePow2 k2 1) (B.add (B.mul vm d) (B.scalePow2 (B.mul bp.bLoB vm) 1)),
      B.zero, B.div (B.add (B.mul r04 d) (B.mul bm hs)) B.three],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 54 then
    let (s2, _) := secPowB bp 2
    let c2 := B.sub (B.mul B.three (B.sq vm)) (B.scalePow2 (B.mul (B.sq bp.bHiB) s2) 1)
    ⟨[], [], [], [B.zero, B.zero, c2, B.zero, B.zero, B.zero, B.ofRat (-1) 15],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 57 then
    let j := Nat.sub idx 51
    let cj := B.ofInt (Int.ofNat (chooseNat j 2))
    let (s, _) := secPowB bp (Nat.sub j 1)
    let c2 := B.sub (B.mul (B.ofInt (Int.ofNat j)) (B.powNat vm (Nat.sub j 1)))
                    (B.mul (B.mul cj (B.sq bp.bHiB)) s)
    let negInvDf := B.ofRat (-1) (dfactOddNat j)
    let cList := match j with
      | 4 => [B.zero, B.zero, c2, B.zero, B.zero, B.zero, B.zero, B.zero, negInvDf]
      | 5 => [B.zero, B.zero, c2, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, negInvDf]
      | _ => [B.zero, B.zero, c2, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, negInvDf]
    ⟨[], [], [], cList, B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 66 then
    let (z3, z5) := chaosZ3Z5 idx
    let r02 := B.sq r0
    let r03 := B.mul r02 r0
    let k3 := B.mul (B.powNat r0 5) (B.sub B.one r0)
    let k5 := B.mul (B.powNat r0 7) (B.sub B.one r03)
    let z32 := B.sq z3
    let z52 := B.sq z5
    let (s3, i3) := secPowB bp 3
    let (s5, i5) := secPowB bp 5
    let ea := eaB bp
    let c0 := B.sub (B.neg (B.mul (B.mul k3 z32) (B.mul (B.ofRat 3 2) i3)))
                    (B.mul k5 (B.add (B.mul (B.scalePow2 z5 1) (B.sub (B.neg (B.mul (B.ofInt 15) i3)) ea))
                                     (B.mul z52 (B.mul (B.ofInt 120) i5))))
    let c2 := B.sub (B.sub (B.neg (B.mul r02 (B.sub B.one r0)))
                           (B.mul (B.mul k3 z32) (B.mul (B.ofRat 3 2) s3)))
                    (B.mul k5 (B.add (B.mul (B.ofInt (-30)) (B.mul z5 s3))
                                     (B.mul (B.ofInt 120) (B.mul z52 s5))))
    let c3 := B.add (B.neg (B.mul (B.mul k3 (B.scalePow2 z3 1)) c))
                    (B.mul (B.mul k5 (B.mul (B.ofInt 20) (B.mul z5 vm))) c)
    let c4 := B.sub (B.mul k3 (B.add (B.scalePow2 z3 1) (B.mul (B.mul (B.ofRat 9 4) z32) bp.vLoB)))
                    (B.mul k5 (B.mul B.five (B.mul z5 vm)))
    let c5 := B.neg (B.mul (B.mul k5 (B.scalePow2 z5 1)) c)
    let c6 := B.sub (B.neg (B.mul (B.mul k3 (B.ofRat 3 4)) z32))
                    (B.mul k5 (B.mul B.three z5))
    ⟨[(2, 0, B.one), (1, 0, B.neg (B.mul r02 c))], [], [],
     [c0, B.zero, c2, c3, c4, c5, c6], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 96 then
    let wMin := rowWMinB bp
    let bHi2 := B.sq bp.bHiB
    let c0 := khintchineC0B bHi2 wMin
    let (s, cap) :=
      if Nat.ble idx 82 then (tsB (Nat.sub idx 76), c0)
      else if Nat.ble idx 89 then (tsB (Nat.sub idx 83), khintchineRefCapB c0)
      else (tsB (Nat.sub idx 90), khintchineSteinCapB bHi2 wMin c0)
    let aB := B.sub (B.mul (B.ofRat 3 2) s) kappaB
    let dB := B.sub aB cap
    ⟨[], [], [], [B.mul (B.mul dB bSum) d, B.zero, aB], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 102 then
    let e := rhcExpB bp
    if Nat.beq idx 99 then
      let lLo := rpow01Ball (B.scalePow2 (B.sub B.one bp.bLoB) (-1)) e
      let lHi := rpow01Ball (B.scalePow2 (B.sub B.one bp.bHiB) (-1)) e
      let (m, _) := secLinB bp (B.neg lLo) (B.neg lHi)
      ⟨[], [], [], [B.neg (B.mul m d)], B.one, B.zero, B.zero, B.zero⟩
    else if Nat.beq idx 100 then
      let lLo := rpow01Ball bp.bLoB e
      let lHi := rpow01Ball bp.bHiB e
      let (m, _) := secLinB bp (B.neg lLo) (B.neg lHi)
      ⟨[], [], [], [B.neg (B.mul m d)], B.zero, B.one, B.zero, B.zero⟩
    else if Nat.beq idx 101 then
      let lLo := rpow01Ball (B.sub B.one bp.bLoB) e
      let lHi := rpow01Ball (B.sub B.one bp.bHiB) e
      let (m, _) := secLinB bp (B.neg lLo) (B.neg lHi)
      ⟨[], [], [], [B.neg (B.mul m d)], B.zero, B.zero, B.one, B.zero⟩
    else
      let lLo := rpow01Ball (B.scalePow2 (B.add B.one bp.bLoB) (-1)) e
      let lHi := rpow01Ball (B.scalePow2 (B.add B.one bp.bHiB) (-1)) e
      let (m, _) := secLinB bp (B.neg lLo) (B.neg lHi)
      ⟨[], [], [], [B.neg (B.mul m d)], B.zero, B.zero, B.zero, B.one⟩
  else if Nat.ble idx 106 then
    let k := hcCompK (Nat.sub idx 103)
    let e := hcExpB bp k
    let uLo := rpow01Ball (B.sub B.one bp.bLoB) e
    let uHi := rpow01Ball (B.sub B.one bp.bHiB) e
    let (m, _) := secLinB bp uLo uHi
    ⟨binomOnePlusB k true, [], [], [B.neg (B.mul m d)], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 110 then
    let k := hcCompK (Nat.sub idx 107)
    let e := hcExpB bp k
    let uLo := rpow01Ball (B.scalePow2 (B.add B.one bp.bLoB) (-1)) e
    let uHi := rpow01Ball (B.scalePow2 (B.add B.one bp.bHiB) (-1)) e
    let (m, _) := secLinB bp uLo uHi
    ⟨hcUVPolyF k false, [], [], [B.neg (B.mul m d)], B.zero, B.zero, B.zero, B.zero⟩
  else
    let k := hcFullK (Nat.sub idx 111)
    ⟨hcFPolyF k r0, [], [], [], B.zero, B.zero, B.zero, B.zero⟩

/-- RHS upper enclosure of active Base97 / HC / RHC row `idx ∈ [0..114]` evaluated at correlation
ball `rB` (returns `ok = false` on banned/disallowed slots). -/
def evalRowRhsAt (bp : BoxParams) (idx : Nat) (rB : B) : B :=
  if bnot (isRowAllowed bp idx) then ⟨0, 0, false⟩
  else
  let bSum := B.add bp.bLoB bp.bHiB
  let bm := B.scalePow2 bSum (-1)
  let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
  if Nat.beq idx 0 then bp.bHiB
  else if Nat.beq idx 1 then B.neg bp.bLoB
  else if Nat.beq idx 2 then bp.vHiB
  else if Nat.beq idx 3 then B.neg bp.vLoB
  else if Nat.beq idx 4 then B.one
  else if Nat.beq idx 5 then B.add (B.ofRat 29 32) (B.sq bm)
  else if Nat.beq idx 6 then B.sub (B.ofRat (-2) 5) (B.mul bp.bLoB bp.bHiB)
  else if Nat.ble idx 10 then
    let (b0, v0, sig) := mcCormickSpec bp idx
    B.mul sig (B.mul (B.sub B.one (B.sq rB)) (B.mul b0 v0))
  else if Nat.beq idx 11 then B.powNat rB 4
  else if Nat.ble idx 15 then B.zero
  else if Nat.beq idx 16 then B.powNat rB 4
  else if Nat.ble idx 21 then (secPowB bp (Nat.sub idx 15)).2
  else if Nat.beq idx 22 then B.mul B.three (B.sq vm)
  else if Nat.beq idx 23 then B.sq vm
  else if Nat.beq idx 24 then B.scalePow2 (secPowB bp 3).2 1
  else if Nat.beq idx 25 then
    B.add (B.mul B.four (B.powNat vm 3))
          (B.mul (B.mul (B.ofRat 8 5) (B.sq bp.bHiB)) (secPowB bp 2).2)
  else if Nat.ble idx 37 then B.zero
  else if Nat.ble idx 49 then
    let off := Nat.sub idx 40
    let k := hc40K (Nat.div off 2)
    let e := hcExpB bp k
    if Nat.beq (Nat.mod off 2) 0 then
      let uLo := rpow01Ball (B.scalePow2 (B.sub B.one bp.bLoB) (-1)) e
      let uHi := rpow01Ball (B.scalePow2 (B.sub B.one bp.bHiB) (-1)) e
      (secLinB bp uLo uHi).2
    else
      let uLo := rpow01Ball bp.bLoB e
      let uHi := rpow01Ball bp.bHiB e
      (secLinB bp uLo uHi).2
  else if Nat.beq idx 50 then
    let r2 := B.sq rB
    let k := B.mul (B.powNat rB 3) (B.sub B.one r2)
    B.mul k (B.add (secPowB bp 3).2 (B.div (eaB bp) (B.ofInt 15)))
  else if Nat.beq idx 51 then
    let r2 := B.sq rB
    let k := B.mul (B.powNat rB 3) (B.sub B.one r2)
    B.mul k (B.add (B.scalePow2 (B.powNat vm 3) 1) (B.div (eaB bp) (B.ofInt 15)))
  else if Nat.beq idx 52 then
    let r2 := B.sq rB
    let k2 := B.mul r2 (B.sub B.one r2)
    let ha := B.mul (B.sub B.one r2) (B.add B.one (B.mul B.three r2))
    let num := B.add (B.add (B.mul (B.mul B.six k2) (B.mul bp.bHiB (secPowB bp 2).2))
                            (B.mul k2 (ebB bp)))
                     (B.mul ha (ebetaB bp))
    B.div num B.three
  else if Nat.beq idx 53 then
    let r2 := B.sq rB
    let k2 := B.mul r2 (B.sub B.one r2)
    let ha := B.mul (B.sub B.one r2) (B.add B.one (B.mul B.three r2))
    let num := B.add (B.add (B.mul (B.mul B.six k2) (B.mul bp.bLoB (B.sq vm)))
                            (B.mul k2 (ebB bp)))
                     (B.mul ha (ebetaB bp))
    B.div num B.three
  else if Nat.beq idx 54 then
    B.add (B.scalePow2 (B.powNat vm 3) 1)
          (B.scalePow2 (B.mul (B.sq bp.bHiB) (secPowB bp 2).2) 1)
  else if Nat.ble idx 57 then
    let j := Nat.sub idx 51
    let cj := B.ofInt (Int.ofNat (chooseNat j 2))
    B.add (B.mul (B.ofInt (Int.ofNat (Nat.sub j 1))) (B.powNat vm j))
          (B.mul (B.mul cj (B.sq bp.bHiB)) (secPowB bp (Nat.sub j 1)).2)
  else if Nat.ble idx 66 then B.zero
  else if Nat.ble idx 96 then
    let wMin := rowWMinB bp
    let bHi2 := B.sq bp.bHiB
    let c0 := khintchineC0B bHi2 wMin
    let (s, cap) :=
      if Nat.ble idx 82 then (tsB (Nat.sub idx 76), c0)
      else if Nat.ble idx 89 then (tsB (Nat.sub idx 83), khintchineRefCapB c0)
      else (tsB (Nat.sub idx 90), khintchineSteinCapB bHi2 wMin c0)
    let aB := B.sub (B.mul (B.ofRat 3 2) s) kappaB
    let dB := B.sub aB cap
    let bProd := B.mul bp.bLoB bp.bHiB
    let bm2 := B.sq bm
    B.add (B.scalePow2 (B.powNat s 3) (-1)) (B.max (B.mul dB bProd) (B.mul dB bm2))
  else if Nat.ble idx 102 then
    let e := rhcExpB bp
    if Nat.beq idx 99 then
      let lLo := rpow01Ball (B.scalePow2 (B.sub B.one bp.bLoB) (-1)) e
      let lHi := rpow01Ball (B.scalePow2 (B.sub B.one bp.bHiB) (-1)) e
      (secLinB bp (B.neg lLo) (B.neg lHi)).2
    else if Nat.beq idx 100 then
      let lLo := rpow01Ball bp.bLoB e
      let lHi := rpow01Ball bp.bHiB e
      (secLinB bp (B.neg lLo) (B.neg lHi)).2
    else if Nat.beq idx 101 then
      let lLo := rpow01Ball (B.sub B.one bp.bLoB) e
      let lHi := rpow01Ball (B.sub B.one bp.bHiB) e
      (secLinB bp (B.neg lLo) (B.neg lHi)).2
    else
      let lLo := rpow01Ball (B.scalePow2 (B.add B.one bp.bLoB) (-1)) e
      let lHi := rpow01Ball (B.scalePow2 (B.add B.one bp.bHiB) (-1)) e
      (secLinB bp (B.neg lLo) (B.neg lHi)).2
  else if Nat.ble idx 106 then
    let k := hcCompK (Nat.sub idx 103)
    let e := hcExpB bp k
    let uLo := rpow01Ball (B.sub B.one bp.bLoB) e
    let uHi := rpow01Ball (B.sub B.one bp.bHiB) e
    (secLinB bp uLo uHi).2
  else if Nat.ble idx 110 then
    let k := hcCompK (Nat.sub idx 107)
    let e := hcExpB bp k
    let uLo := rpow01Ball (B.scalePow2 (B.add B.one bp.bLoB) (-1)) e
    let uHi := rpow01Ball (B.scalePow2 (B.add B.one bp.bHiB) (-1)) e
    (secLinB bp uLo uHi).2
  else
    let k := hcFullK (Nat.sub idx 111)
    rpow01Ball B.half (hcExpB bp k)

/-- Box-uniform RHS enclosure of row `idx` across `r ∈ [rLo, rHi]` (using `bp.rIvB`). -/
def evalRowRhs (bp : BoxParams) (idx : Nat) : B :=
  evalRowRhsAt bp idx bp.rIvB

/-- RHS enclosure of row `idx` evaluated at the upper anchor `bp.r0B`. -/
def evalRowRhsAnchor (bp : BoxParams) (idx : Nat) : B :=
  evalRowRhsAt bp idx bp.r0B


end YuQ9.Cert.Base97Eval


