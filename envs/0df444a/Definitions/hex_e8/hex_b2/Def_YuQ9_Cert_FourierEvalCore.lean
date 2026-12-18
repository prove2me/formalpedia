-- Prove2me | Definitions.hex_e8.hex_b2.Def_YuQ9_Cert_FourierEvalCore
-- name    : YuQ9_Cert_FourierEvalCore
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:18:59.544116+00:00
-- url     : https://prove2.me/theorems/e8b214cd-6e83-5583-a0c8-b1fec82eab3e
-- title:
--   YuQ9.Cert.FourierEvalCore: verbatim lift of upstream YuQ9/Cert/FourierEvalCore.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/FourierEvalCore.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 97 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 557-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_2d.hex_e9.Def_YuHalf_Cert_Ball96
import Definitions.hex_8e.hex_66.Def_YuQ9_Cert_Ball96Ext
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.FourierEvalCore`: Pure-`Init` 96-Bit Outward Quadrature Primitives for Fourier Engines

Pure Lean 4 core (`Init` + `YuHalf.Cert.Ball96` + `YuQ9.Cert.Ball96Ext` only — **ZERO Mathlib
imports**) implementing outward-rounded `Ball96Ext` quadrature calculators used by
`YuQ9.Cert.FourierEval`:

1. Exact `QPair := Int × Nat` rational arithmetic & exact `Bool` predicates.
2. Ball endpoint & upper/lower-bound combinators (`bBad`, `bestUb`, `maxUb`, `minLb`, `posPartB`).
3. Gaussian tail `I_exp(T, α)` (exact closed form via `exp`/`erfc` AND asymptotic tail bound).
4. Body integral `I_body(u; s) / u⁴` (closed-form `M_body` AND 5-panel truncated moments `M₁..M₃, R₁`).
5. Cosine-tail integrals `I_cos(u; s) / u⁴` and cubic `I_cos_cubic(u; s, width) / u⁴` via exact
   lobe-by-lobe completing-the-square Gaussian-secant quadrature + `cos(z) e^{z²/2}` attenuation +
   telescoping tail remainder.
6. `NEW_c` (`direct_c`) boxcar-averaged Neyman–Pearson primitives `G_tilde`, `G_ab`, `I_exp_tot_ab`,
   and uniform-panel `I_body_ab`.
7. `cos2pi` (Proposition 4.2) `P_min` and `G_k(U)` point / region-2 panel upper bounds.
8. `S_4`-Lagrange (Theorem 4.3, `w1d_tilt = 4`) primitives: `G_2pt`, `M₁` antiderivative,
   strictly convex `ψ_k` single-tangent lobe lower bound, panel supremum `supLagrangePanelUb`,
   body + tail model builder `buildS4Model`, `F_cap(S)`, and convex majorant secant slope `F̃(S)`.

Real-number soundness proofs live in `YuQ9/Cert/FourierSoundCore.lean`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierEval

open YuHalf.Cert

/-! ## 1. Exact Rational Pairs (`QPair := Int × Nat`) -/

/-- Exact rational pair `(n, d)` representing `n / d` (`d > 0` when valid). -/
abbrev QPair := Int × Nat

def qZero : QPair := (0, 1)
def qOne : QPair := (1, 1)

def qOk (q : QPair) : Bool := Nat.blt 0 q.2

/-- Exact integer less-than `a < b`. -/
def intLt (a b : Int) : Bool := decide (a < b)

/-- Exact integer less-or-equal `a ≤ b`. -/
def intLe (a b : Int) : Bool := decide (a ≤ b)

/-- Exact integer equality `a == b`. -/
def intEq (a b : Int) : Bool := decide (a = b)

def qLe (a b : QPair) : Bool :=
  band (band (qOk a) (qOk b)) (intLe (a.1 * Int.ofNat b.2) (b.1 * Int.ofNat a.2))

def qLt (a b : QPair) : Bool :=
  band (band (qOk a) (qOk b)) (intLt (a.1 * Int.ofNat b.2) (b.1 * Int.ofNat a.2))

def qEq (a b : QPair) : Bool :=
  band (band (qOk a) (qOk b)) (intEq (a.1 * Int.ofNat b.2) (b.1 * Int.ofNat a.2))

def qPos (q : QPair) : Bool :=
  band (qOk q) (intLt 0 q.1)

def qNonneg (q : QPair) : Bool :=
  band (qOk q) (intLe 0 q.1)

def qAdd (a b : QPair) : QPair :=
  (a.1 * Int.ofNat b.2 + b.1 * Int.ofNat a.2, Nat.mul a.2 b.2)

def qNeg (a : QPair) : QPair := (-a.1, a.2)

def qSub (a b : QPair) : QPair :=
  (a.1 * Int.ofNat b.2 - b.1 * Int.ofNat a.2, Nat.mul a.2 b.2)

def qMul (a b : QPair) : QPair :=
  (a.1 * b.1, Nat.mul a.2 b.2)

def qSq (a : QPair) : QPair := qMul a a

def qMin (a b : QPair) : QPair := bsel (qLe a b) a b

def qMax (a b : QPair) : QPair := bsel (qLe a b) b a

def qPosPart (a : QPair) : QPair := bsel (qNonneg a) a qZero

/-- Convert a valid rational `q` to an outward `Ball96` enclosure (`ok = false` if `q.2 = 0`). -/
def qToB (q : QPair) : B :=
  bsel (qOk q) (B.ofRat q.1 q.2) ⟨0, 0, false⟩

/-- Exact rational division `a / b` (`qOk` only when `b > 0` or `b < 0` with sign flip). -/
def qDiv (a b : QPair) : QPair :=
  if b.1 > 0 then (a.1 * Int.ofNat b.2, Nat.mul a.2 b.1.natAbs)
  else if b.1 < 0 then (-a.1 * Int.ofNat b.2, Nat.mul a.2 b.1.natAbs)
  else (0, 0)

/-! ## 2. Outward Ball Helpers & Constant Enclosures -/

/-- Invalid dummy ball (`ok = false`). -/
def badB : B := ⟨0, 0, false⟩

/-- Require a boolean side condition `c = true`, else return `badB`. -/
def guardB (c : Bool) (a : B) : B := bsel c a badB

/-- Choose the tighter valid upper bound between `a` and `b` (radius `0` singleton). -/
def bestUb (a b : B) : B :=
  bsel a.ok
    (bsel b.ok
      (bsel (Nat.blt (Nat.add a.M a.R) (Nat.add b.M b.R)) a.upperBall b.upperBall)
      a.upperBall)
    b.upperBall

/-- Maximum of two valid balls (radius `0` upper endpoint). Requires BOTH `ok = true`. -/
def maxUb (a b : B) : B := (B.max a b).upperBall

/-- Clamp a ball from below by `0` (`max x 0`). -/
def posPartB (a : B) : B := B.max a B.zero

/-- Sound `min` for nonneg upper bounds requiring BOTH `ok = true` (uses `B.min`). -/
def minB (a b : B) : B := B.min a b

/-- `2 / π` enclosure. -/
def twoOverPiB : B := B.div B.two B.piBall

/-- `√(2π) = √2 · √π` enclosure. -/
def sqrt2PiB : B := B.mul B.sqrt2Ball B.sqrtPiBall

/-- `1 / √(2π)` enclosure. -/
def invSqrt2PiB : B := B.inv sqrt2PiB

/-- `√(π / 2) = √π / √2` enclosure. -/
def sqrtPiDiv2B : B := B.div B.sqrtPiBall B.sqrt2Ball

/-- `π²` enclosure. -/
def piSqB : B := B.sq B.piBall

/-- `2 π²` enclosure. -/
def twoPiSqB : B := B.scalePow2 piSqB 1

/-- `π³` enclosure. -/
def piCubeB : B := B.mul piSqB B.piBall

/-- `1 / 12` enclosure. -/
def inv12B : B := B.ofRat 1 12

/-- `1 / 45` enclosure. -/
def inv45B : B := B.ofRat 1 45

/-- `1 / 15` enclosure. -/
def inv15B : B := B.ofRat 1 15

/-- `c₄ = 43 / 10000` body polynomial constant (matches `BodyAux.body_poly_bound`). -/
def c4BodyB : B := B.ofRat 43 10000

/-- `15 · c₄ = 645 / 10000` (matches `Khintchine.M_body`). -/
def c4Body15B : B := B.ofRat 645 10000

/-- `C_max = 1/12 + (π/2)²/45 + (43/10000)(π/2)⁴` upper cap on `(1 - e^{x²/2} cos x)/x⁴` for `|x| ≤ π/2`. -/
def cMaxBodyB : B :=
  B.withStrict (B.sq B.halfPiBall) fun h2 =>
  B.add inv12B (B.add (B.mul h2 inv45B) (B.mul c4BodyB (B.sq h2)))

/-- `15 / 4` exact ball (`B.ofRat 15 4`). -/
def q15_4B : B := B.ofRat 15 4

/-- `5 / 2` exact ball. -/
def q5_2B : B := B.ofRat 5 2

/-- `3 / 5` enclosure. -/
def q3_5B : B := B.ofRat 3 5

/-- `3 / 4` exact ball. -/
def q3_4B : B := B.ofRat 3 4

/-! ## 3. Gaussian Tail `I_exp(T, α) = (2/π) ∫_T^∞ e^{-α t² / 2} / t² dt` -/

/-- Two-sided `Bmem`-sound enclosure of `I_exp(T, α)` using exact closed form
`(2/π) (e^{-α T² / 2} / T - √(π α / 2) erfc(√(α / 2) T))`. Valid for `T > 0, α > 0`. -/
def iExpExactB (tB aB : B) : B :=
  bsel (band (B.pos tB) (B.pos aB))
    (B.withStrict (B.scalePow2 aB (-1)) fun halfA =>
     B.withStrict (B.sqrt halfA) fun sa =>
     B.withStrict (B.mul sa tB) fun sT =>
     B.withStrict (B.exp (B.neg (B.sq sT))) fun eTerm =>
     B.withStrict (B.mul (B.sqrt (B.mul B.piBall halfA)) (B.erfc sT)) fun erfcTerm =>
     B.mul twoOverPiB (B.sub (B.div eTerm tB) erfcTerm))
    badB

/-- Asymptotic upper bound `(2/π) e^{-α T²/2} / (α T³)` on `I_exp(T, α)`. -/
def iExpAsymUb (tB aB : B) : B :=
  bsel (band (B.pos tB) (B.pos aB))
    (B.withStrict (B.scalePow2 (B.mul aB (B.sq tB)) (-1)) fun expo =>
     B.withStrict (B.exp (B.neg expo)) fun eTerm =>
     B.mul twoOverPiB (B.div eTerm (B.mul aB (B.powNat tB 3))))
    badB

/-- Tight valid upper bound on `I_exp(T, α)` (also antitone in `T` and `α`):
takes `min(exact, asym)`, using `tB.lowerBall` and `aB.lowerBall`, clamped above `0`. -/
def iExpUb (tB aB : B) : B :=
  bsel (band (B.pos tB) (B.pos aB))
    (B.withStrict tB.lowerBall fun tLo =>
     B.withStrict aB.lowerBall fun aLo =>
     posPartB (bestUb (iExpExactB tLo aLo) (iExpAsymUb tLo aLo)))
    badB

/-- Upper bound on the panel integral `I_exp(ta, α) - I_exp(tb, α) = (2/π) ∫_{ta}^{tb} e^{-α t²/2}/t² dt`
for `0 < ta ≤ tb, α > 0`. Takes the tightest of exact difference, full tail `I_exp(ta, α)`,
and rectangle `2/π · (tb - ta) · e^{-α ta²/2} / ta²`. -/
def iExpDiffUb (taB tbB aB : B) : B :=
  bsel (band (band (B.pos taB) (B.le taB tbB)) (B.pos aB))
    (B.withStrict (B.sub (iExpExactB taB aB) (iExpExactB tbB aB)) fun dExact =>
     B.withStrict (iExpUb taB aB) fun dTail =>
     B.withStrict (B.exp (B.neg (B.scalePow2 (B.mul aB (B.sq taB)) (-1)))) fun eA =>
     B.withStrict (B.mul twoOverPiB
       (B.div (B.mul (B.sub tbB taB) eA) (B.sq taB))) fun dRect =>
     posPartB (bestUb (bestUb dExact dTail) dRect))
    badB

/-! ## 4. Body Integral `I_body(u; s) / u⁴` -/

/-- Closed-form `Khintchine.M_body u s`:
`√(2/π) / (1 + s²)^{3/2} · (1/12 + u² / (15(1+s²)) + (645/10000) u⁴ / (1+s²)²)`. -/
def mBodyClosedB (uB sB : B) : B :=
  bsel (band (B.nonneg uB) (B.nonneg sB))
    (B.withStrict (B.add B.one (B.sq sB)) fun sig2 =>
     B.withStrict (B.sqrt sig2) fun sig =>
     B.withStrict (B.sq uB) fun u2 =>
     let p := B.add inv12B
       (B.add (B.div u2 (B.mul (B.ofInt 15) sig2))
              (B.mul c4Body15B (B.div (B.sq u2) (B.sq sig2))))
     B.mul (B.div B.sqrt2DivPiBall (B.mul sig2 sig)) p)
    badB

/-- Truncated Gaussian moment bound on `sup_{u ∈ (uLo, uHi]} I_body(u; s) / u⁴`
for `0 ≤ uLo ≤ uHi`, `uHi > 0`, `s ≥ 0`. Always valid via `bestUb` with `mBodyClosedB`. -/
def iBodyPanelUb (uLoB uHiB sB : B) : B :=
  bsel (band (band (B.nonneg uLoB) (B.pos uHiB)) (band (B.le uLoB uHiB) (B.nonneg sB)))
    (B.withStrict uHiB.upperBall fun uHi =>
     B.withStrict sB.lowerBall fun sLo =>
     B.withStrict (mBodyClosedB uHi sLo) fun closed =>
     let alpha := B.add B.one (B.sq sLo)
     let sHalf := B.sqrt (B.scalePow2 alpha (-1))
     let pref := B.sqrt (B.div B.piBall (B.scalePow2 alpha 1))
     B.withStrict (B.div B.halfPiBall uHi) fun tHi =>
     B.withStrict (B.mul sHalf tHi) fun zHi =>
     B.withStrict (B.exp (B.neg (B.sq zHi))) fun eHi =>
     let m0 := B.mul pref (B.erf zHi)
     let m1 := B.div (B.sub m0 (B.mul tHi eHi)) alpha
     let tHi3 := B.powNat tHi 3
     let m2 := B.div (B.sub (B.mul B.three m1) (B.mul tHi3 eHi)) alpha
     let tHi5 := B.mul tHi3 (B.sq tHi)
     let m3 := B.div (B.sub (B.mul B.five m2) (B.mul tHi5 eHi)) alpha
     let r1Hi := B.div (B.add (B.mul pref (B.erfc zHi)) (B.mul tHi eHi)) alpha
     let r1Lo :=
       bsel (B.pos uLoB)
         (B.withStrict uLoB.lowerBall fun uLo =>
          B.withStrict (B.div B.halfPiBall uLo) fun tLo =>
          B.withStrict (B.mul sHalf tLo) fun zLo =>
          B.div (B.add (B.mul pref (B.erfc zLo)) (B.mul tLo (B.exp (B.neg (B.sq zLo))))) alpha)
         B.zero
     let tailR1 := posPartB (B.sub r1Hi r1Lo)
     let u2 := B.sq uHi
     let bodyInt :=
       B.add (B.mul inv12B m1)
         (B.add (B.mul (B.mul u2 inv45B) m2)
           (B.add (B.mul (B.mul c4BodyB (B.sq u2)) m3)
                  (B.mul cMaxBodyB tailR1)))
     bestUb (B.mul twoOverPiB bodyInt) closed)
    badB

/-- 5-panel `I_body(u; s) / u⁴` upper bound over `(0, uHi]` matching `exact_fourier_w1d.py`. -/
def iBodyUb5 (uHiB sB : B) : B :=
  bsel (band (B.pos uHiB) (B.nonneg sB))
    (B.withStrict uHiB.upperBall fun uHi =>
     B.withStrict sB.lowerBall fun sLo =>
     let c1 := (B.mul uHi (B.ofRat 7 20)).upperBall
     let c2 := (B.mul uHi (B.ofRat 11 20)).upperBall
     let c3 := (B.mul uHi (B.ofRat 18 25)).upperBall
     let c4 := (B.mul uHi (B.ofRat 43 50)).upperBall
     let v0 := iBodyPanelUb B.zero c1 sLo
     let v1 := iBodyPanelUb c1 c2 sLo
     let v2 := iBodyPanelUb c2 c3 sLo
     let v3 := iBodyPanelUb c3 c4 sLo
     let v4 := iBodyPanelUb c4 uHi sLo
     let best5 := maxUb (maxUb (maxUb v0 v1) (maxUb v2 v3)) v4
     bestUb best5 (mBodyClosedB uHi sLo))
    badB

/-! ## 5. Cosine-Tail Quadrature `I_cos(u; s)/u⁴` and `I_cos_cubic(u; s, width)/u⁴` -/

/-- Default Gaussian quadrature multipliers (scaled around lobe peak `z₀ = -s² k π / σ²`). -/
def cosMultsK1 : List QPair :=
  [(-3, 1), (-2, 1), (-3, 2), (-1, 1), (-1, 2), (0, 1), (1, 2), (1, 1), (3, 2), (2, 1), (3, 1)]

def cosMultsK2 : List QPair :=
  [(-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1)]

/-- Filter exact radius-0 interior knots strictly inside `(-π/2, π/2)` and strictly increasing. -/
def buildInteriorKnots (z0 v : B) (mults : List QPair) (prev : B) : List B :=
  match mults with
  | [] => []
  | m :: rest =>
    let zp := (B.add z0 (B.mul (qToB m) v)).upperBall
    bsel (band (band (B.lt (B.neg B.halfPiBall) zp) (B.lt zp B.halfPiBall)) (B.lt prev zp))
      (zp :: buildInteriorKnots z0 v rest zp)
      (buildInteriorKnots z0 v rest prev)

/-- Attenuation factor `(cos z_min · exp(z_min²/2))^{1/u²}` on `[za, zb] ⊆ [-π/2, π/2]`,
safely falling back to `1` if straddling `0` or if `cos`/`rpow` fails `.ok`. -/
def lobeCorrFactor (za zb invU2 : B) : B :=
  bsel (B.pos za)
    (let base := B.mul (B.cos za) (B.exp (B.scalePow2 (B.sq za) (-1)))
     let c := B.rpow base invU2
     bestUb (bsel (band (B.pos base) (B.le (B.cos za) B.one)) c badB) B.one)
    (bsel (B.negPred zb)
      (let zm := B.neg zb
       let base := B.mul (B.cos zm) (B.exp (B.scalePow2 (B.sq zm) (-1)))
       let c := B.rpow base invU2
       bestUb (bsel (band (B.pos base) (B.le (B.cos zm) B.one)) c badB) B.one)
      B.one)

/-- Evaluate one secant-linear Gaussian panel `[za, zb]` on lobe `k ≥ 1` (`τ = kπ + z`).
If `isCubic = false`, approximates `1 / (kπ + z)²` divided by `u` (factor `1/σ` and `v/σ`).
If `isCubic = true`, approximates `1 / (kπ + z)³` (factor `v` and `v²`). -/
def cosSecantPanel (isCubic : Bool) (kPi z0 invS2v inv2v2 g0Scale g1Scale invU2 za zb : B) : B :=
  B.withStrict (B.sub za z0) fun dza =>
  B.withStrict (B.sub zb z0) fun dzb =>
  B.withStrict (B.erf (B.mul dza invS2v)) fun ea =>
  B.withStrict (B.erf (B.mul dzb invS2v)) fun eb =>
  B.withStrict (B.exp (B.neg (B.mul (B.sq dza) inv2v2))) fun ga =>
  B.withStrict (B.exp (B.neg (B.mul (B.sq dzb) inv2v2))) fun gb =>
  let pa := B.add kPi za
  let pb := B.add kPi zb
  let fa := bsel isCubic (B.inv (B.powNat pa 3)) (B.inv (B.sq pa))
  let fb := bsel isCubic (B.inv (B.powNat pb 3)) (B.inv (B.sq pb))
  let g0 := B.mul g0Scale (B.sub eb ea)
  let g1 := B.mul g1Scale (B.sub ga gb)
  let slope := B.div (B.sub fb fa) (B.sub zb za)
  let linInt := posPartB (B.add (B.mul (B.sub fa (B.mul slope dza)) g0) (B.mul slope g1))
  let corr := lobeCorrFactor za zb invU2
  (B.mul linInt corr).upperBall

/-- Sum `cosSecantPanel` across consecutive pairs `za :: inner ++ [π/2]`. -/
def sumLobePanels (isCubic : Bool) (kPi z0 invS2v inv2v2 g0Scale g1Scale invU2 : B)
    (za : B) : List B → B → B
  | [], acc =>
    B.add acc (cosSecantPanel isCubic kPi z0 invS2v inv2v2 g0Scale g1Scale invU2 za B.halfPiBall)
  | zb :: rest, acc =>
    let term := cosSecantPanel isCubic kPi z0 invS2v inv2v2 g0Scale g1Scale invU2 za zb
    sumLobePanels isCubic kPi z0 invS2v inv2v2 g0Scale g1Scale invU2 zb rest (B.add acc term)

/-- Single lobe `k ≥ 1` upper bound (without outer `2/π` or `4/(π·width)` factor). -/
def evalOneLobe (isCubic : Bool) (k : Nat) (s2 sig2 v invS2v inv2v2 g0Scale g1Scale invU2 u2 : B)
    (mults : List QPair) : B :=
  B.withStrict (B.mul (B.ofInt (Int.ofNat k)) B.piBall) fun kPi =>
  let expo := B.neg (B.div (B.mul s2 (B.sq kPi)) (B.scalePow2 (B.mul sig2 u2) 1))
  B.withStrict (B.exp expo) fun decay =>
  B.withStrict (B.neg (B.div (B.mul s2 kPi) sig2)) fun z0 =>
  let negHalfPi := B.neg B.halfPiBall
  let inner := buildInteriorKnots z0 v mults negHalfPi
  let sk := sumLobePanels isCubic kPi z0 invS2v inv2v2 g0Scale g1Scale invU2 negHalfPi inner B.zero
  (B.mul decay sk).upperBall

/-- Tail bound over all lobes `k ≥ kStart` (`kStart ≥ 2`) for `I_cos / u⁴`. -/
def iCosTailFrom (kStart : Nat) (s2 sig sig2 u2 : B) : B :=
  let kPi := B.mul (B.ofInt (Int.ofNat kStart)) B.piBall
  let expo := B.neg (B.div (B.mul s2 (B.sq kPi)) (B.scalePow2 (B.mul sig2 u2) 1))
  let denom := B.mul piSqB (B.ofInt (Int.ofNat (Nat.sub kStart 1)))
  (B.mul (B.exp expo) (B.div (B.div sqrt2PiB sig) denom)).upperBall

/-- Recursive loop over lobes `1..nK` for `I_cos(u; s) / u⁴` (with early cutoff at `expo < -18`). -/
def iCosLobeLoop (u2 s2 sig sig2 v invS2v inv2v2 g0Scale g1Scale invU2 : B)
    (k rem : Nat) (acc : B) : B :=
  match rem with
  | 0 => B.add acc (iCosTailFrom k s2 sig sig2 u2)
  | rem' + 1 =>
    let kPi := B.mul (B.ofInt (Int.ofNat k)) B.piBall
    let expo := B.neg (B.div (B.mul s2 (B.sq kPi)) (B.scalePow2 (B.mul sig2 u2) 1))
    bsel (band (Nat.blt 1 k) (B.lt expo (B.ofInt (-18))))
      (B.add acc (iCosTailFrom k s2 sig sig2 u2))
      (let mults := bsel (Nat.beq k 1) cosMultsK1 cosMultsK2
       let lobe := evalOneLobe false k s2 sig2 v invS2v inv2v2 g0Scale g1Scale invU2 u2 mults
       iCosLobeLoop u2 s2 sig sig2 v invS2v inv2v2 g0Scale g1Scale invU2 (k + 1) rem'
         (B.add acc lobe))

/-- Pointwise upper bound on `I_cos(u; s) / u⁴` for exact `u > 0`, `s > 0` (`nK ≥ 1`, default `3`). -/
def iCosPtUb (uB sB : B) (nK : Nat := 3) : B :=
  bsel (band (band (B.pos uB) (B.pos sB)) (Nat.blt 0 nK))
    (B.withStrict (B.sq sB) fun s2 =>
     B.withStrict (B.add B.one s2) fun sig2 =>
     B.withStrict (B.sqrt sig2) fun sig =>
     B.withStrict (B.sq uB) fun u2 =>
     B.withStrict (B.div uB sig) fun v =>
     B.withStrict (B.inv (B.mul B.sqrt2Ball v)) fun invS2v =>
     B.withStrict (B.inv (B.scalePow2 (B.sq v) 1)) fun inv2v2 =>
     B.withStrict (B.div sqrtPiDiv2B sig) fun g0Scale =>
     B.withStrict (B.div v sig) fun g1Scale =>
     B.withStrict (B.inv u2) fun invU2 =>
     let tot := iCosLobeLoop u2 s2 sig sig2 v invS2v inv2v2 g0Scale g1Scale invU2 1 nK B.zero
     (B.mul twoOverPiB tot).upperBall)
    badB

/-- Monotonicity cutoff `u_mono(s) = s π / √(1 + s²)`. -/
def uMonoB (sB : B) : B :=
  B.div (B.mul sB B.piBall) (B.sqrt (B.add B.one (B.sq sB)))

/-- Ratio-`11/10` slice loop upper-bounding `sup_{u ∈ [cur, uHi]} I_cos(u; s) / u⁴`
for `0 < cur ≤ uHi` (`fuel` bounds recursion depth). -/
def iCosSliceLoop (sB uHi : B) (nK : Nat) : Nat → B → B → B
  | 0, cur, best =>
    -- Single coarse slice fallback `[cur, uHi]`
    let r := B.div uHi cur
    maxUb best (B.mul r (iCosPtUb uHi sB nK))
  | fuel + 1, cur, best =>
    bsel (B.le uHi cur) best
      (let step := (B.mul cur (B.ofRat 11 10)).upperBall
       let nxt := bsel (B.lt step uHi) step uHi
       let r := B.div nxt cur
       let val := (B.mul r (iCosPtUb nxt sB nK)).upperBall
       bsel (B.lt step uHi)
         (iCosSliceLoop sB uHi nK fuel nxt (maxUb best val))
         (maxUb best val))

/-- Upper bound on `sup_{u ∈ (uLo, uHi]} I_cos(u; s) / u⁴` for `0 ≤ uLo ≤ uHi`, `uHi > 0, s > 0`.
Uses `Khintchine.I_cos_div_pow_four_strictMonoOn` up to `u_mono(s)` and geometric slices above. -/
def iCosIntervalUb (uLoB uHiB sB : B) (nK : Nat := 3) : B :=
  bsel (band (band (B.nonneg uLoB) (B.pos uHiB)) (band (B.le uLoB uHiB) (B.pos sB)))
    (B.withStrict uHiB.upperBall fun uHi =>
     B.withStrict sB.lowerBall fun sLo =>
     B.withStrict (uMonoB sLo) fun um =>
     bsel (B.le uHi um)
       (iCosPtUb uHi sLo nK)
       (B.withStrict um.lowerBall fun umLo =>
        bsel (B.le uLoB umLo)
          (bsel (B.pos umLo)
            (let v0 := iCosPtUb umLo sLo nK
             iCosSliceLoop sLo uHi nK 32 umLo v0)
            badB)
          (B.withStrict uLoB.lowerBall fun uLo =>
           bsel (B.pos uLo) (iCosSliceLoop sLo uHi nK 32 uLo B.zero) badB)))
    badB

/-- Tail bound over all lobes `k ≥ kStart` (`kStart ≥ 2`) for `I_cos_cubic / u⁴`. -/
def iCosCubicTailFrom (kStart : Nat) (s2 sig2 v u2 : B) : B :=
  let kPi := B.mul (B.ofInt (Int.ofNat kStart)) B.piBall
  let expo := B.neg (B.div (B.mul s2 (B.sq kPi)) (B.scalePow2 (B.mul sig2 u2) 1))
  let km := B.sub (B.ofInt (Int.ofNat kStart)) B.half
  let km2 := B.sq km
  let remSum := B.add (B.inv (B.mul km2 km)) (B.inv (B.scalePow2 km2 1))
  (B.div (B.mul (B.mul (B.exp expo) (B.mul v sqrt2PiB)) remSum) piCubeB).upperBall

/-- Recursive loop over lobes `1..nK` for `I_cos_cubic(u; s, width) / u⁴`. -/
def iCosCubicLobeLoop (u2 s2 sig2 v invS2v inv2v2 g0Scale g1Scale invU2 : B)
    (k rem : Nat) (acc : B) : B :=
  match rem with
  | 0 => B.add acc (iCosCubicTailFrom k s2 sig2 v u2)
  | rem' + 1 =>
    let kPi := B.mul (B.ofInt (Int.ofNat k)) B.piBall
    let expo := B.neg (B.div (B.mul s2 (B.sq kPi)) (B.scalePow2 (B.mul sig2 u2) 1))
    bsel (band (Nat.blt 1 k) (B.lt expo (B.ofInt (-18))))
      (B.add acc (iCosCubicTailFrom k s2 sig2 v u2))
      (let mults := bsel (Nat.beq k 1) cosMultsK1 cosMultsK2
       let lobe := evalOneLobe true k s2 sig2 v invS2v inv2v2 g0Scale g1Scale invU2 u2 mults
       iCosCubicLobeLoop u2 s2 sig2 v invS2v inv2v2 g0Scale g1Scale invU2 (k + 1) rem'
         (B.add acc lobe))

/-- Upper bound on `sup_{u ∈ (0, δ]} I_cos_cubic(u; s, width) / u⁴` (monotone in `u > 0` by
`NewCAux.I_cos_cubic_div_pow_four_mono`). -/
def iCosCubicUb (dB sB widthB : B) (nK : Nat := 3) : B :=
  bsel (band (band (B.pos dB) (B.pos sB)) (band (B.pos widthB) (Nat.blt 0 nK)))
    (B.withStrict dB.upperBall fun dHi =>
     B.withStrict sB.lowerBall fun sLo =>
     B.withStrict (B.sq sLo) fun s2 =>
     B.withStrict (B.add B.one s2) fun sig2 =>
     B.withStrict (B.sqrt sig2) fun sig =>
     B.withStrict (B.sq dHi) fun u2 =>
     B.withStrict (B.div dHi sig) fun v =>
     B.withStrict (B.inv (B.mul B.sqrt2Ball v)) fun invS2v =>
     B.withStrict (B.inv (B.scalePow2 (B.sq v) 1)) fun inv2v2 =>
     B.withStrict (B.mul v sqrtPiDiv2B) fun g0Scale =>
     B.withStrict (B.sq v) fun g1Scale =>
     B.withStrict (B.inv u2) fun invU2 =>
     let pref := B.div B.four (B.mul B.piBall widthB)
     let tot := iCosCubicLobeLoop u2 s2 sig2 v invS2v inv2v2 g0Scale g1Scale invU2 1 nK B.zero
     (B.mul pref tot).upperBall)
    badB

/-- Combined upper bound `M_free(d, s) ≥ sup_{u ∈ (0, d]} g_fk u s`. -/
def mFreeUb (dB sB : B) (nK : Nat := 3) : B :=
  (B.add (iBodyUb5 dB sB) (iCosIntervalUb B.zero dB sB nK)).upperBall

/-- `A_free(d, s) = a₀ (√(1 + s²) - 1) + 2 I_exp(π / (2 d), 1 + s²)`. -/
def aFreeUb (dB sB : B) : B :=
  bsel (band (B.pos dB) (B.nonneg sB))
    (B.withStrict (B.add B.one (B.sq sB)) fun sig2 =>
     B.withStrict (B.div B.halfPiBall dB.upperBall) fun tCut =>
     (B.add (B.mul B.sqrt2DivPiBall (B.sub (B.sqrt sig2) B.one))
            (B.scalePow2 (iExpUb tCut sig2) 1)).upperBall)
    badB

/-! ## 6. `NEW_c` Boxcar-Averaged Neyman–Pearson Primitives (`NewCAux`) -/

/-- Exact `NewCAux.G_tilde σ m = σ m φ(m/σ) - (m² + σ²) Φ(-m/σ)` (`σ > 0`). -/
def gTildeB (sigB mB : B) : B :=
  let z := B.div mB sigB
  let phiZ := B.mul invSqrt2PiB (B.exp (B.neg (B.scalePow2 (B.sq z) (-1))))
  let phiNeg := B.PhiNeg z
  B.sub (B.mul (B.mul sigB mB) phiZ) (B.mul (B.add (B.sq mB) (B.sq sigB)) phiNeg)

/-- Exact `E[ψ_{a,b}(σ Z)] = (G_tilde σ b - G_tilde σ a) / (b - a)`. -/
def gAbB (aB bB sigB : B) : B :=
  B.div (B.sub (gTildeB sigB bB) (gTildeB sigB aB)) (B.sub bB aB)

/-- Upper bound on `(4/π) ∫_T^∞ |K_{a,b}(t)| e^{-α t²/2} dt` (`NewCAux.I_exp_tot_ab_le`). -/
def iExpTotAbUb (tB alphaB widthB : B) : B :=
  bsel (band (band (B.pos tB) (B.pos alphaB)) (B.pos widthB))
    (let b1 := B.scalePow2 (iExpUb tB alphaB) 1
     B.withStrict tB.lowerBall fun tLo =>
     B.withStrict alphaB.lowerBall fun aLo =>
     let t2 := B.sq tLo
     let eTail := B.exp (B.neg (B.scalePow2 (B.mul aLo t2) (-1)))
     let f1 := B.inv (B.mul aLo (B.sq t2))
     let f2 := B.inv (B.scalePow2 t2 1)
     let fMin := bestUb f1 f2
     let b2 := B.mul (B.div B.eight (B.mul B.piBall widthB)) (B.mul eTail fMin)
     bestUb b1 b2)
    badB

/-- One uniform-panel step for `I_body^{(a,b)}` (`NewCAux.direct_c_S4_lower_bound`). -/
def iBodyAbLoop (step mu h sig2 d2 d4 : B) (k rem : Nat) (acc : B) : B :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let tLo := B.mul step (B.ofInt (Int.ofNat k))
    let tHi := B.mul step (B.ofInt (Int.ofNat (k + 1)))
    let tIv := B.hull tLo tHi
    let sincIv :=
      bsel (Nat.beq k 0)
        (let sLo := B.max (B.sub B.one (B.div (B.sq (B.mul h tHi)) B.six)) B.negOne
         B.hull sLo B.one)
        (let ht := B.mul h tIv
         B.div (B.sin ht) ht)
    let kt4 := B.mul (B.sq tIv) (B.mul (B.cos (B.mul mu tIv)) sincIv)
    let kt4Pos := posPartB kt4
    let th2 := B.sq tHi
    let poly := B.add inv12B
      (B.add (B.mul (B.mul d2 th2) inv45B)
             (B.mul (B.mul c4BodyB d4) (B.sq th2)))
    let expHi := B.exp (B.neg (B.scalePow2 (B.mul sig2 (B.sq tLo)) (-1)))
    let term := B.mul (B.mul (B.mul kt4Pos.upperBall poly) expHi) (B.sub tHi tLo)
    let acc' := bsel (B.nonpos kt4) (bsel acc.ok acc badB) (B.add acc term).upperBall
    iBodyAbLoop step mu h sig2 d2 d4 (k + 1) rem' acc'

/-- Upper bound on `(2/π) ∫_0^{π/(2δ)} max(K_{a,b}(t), 0) e^{-(1+s²)t²/2} (t⁴/12 + δ² t⁶/45 + c₄ δ⁴ t⁸) dt`. -/
def iBodyAbUb (dB aB bB sB : B) (nPanels : Nat := 64) : B :=
  bsel (band (band (B.pos dB) (B.nonneg sB))
             (band (band (B.nonneg aB) (B.lt aB bB)) (Nat.blt 0 nPanels)))
    (B.withStrict dB.upperBall fun dHi =>
     B.withStrict (B.add B.one (B.sq sB)) fun sig2 =>
     let mu := B.scalePow2 (B.add aB bB) (-1)
     let h := B.scalePow2 (B.sub bB aB) (-1)
     let tFull := B.div B.halfPiBall dHi
     let tCap := B.nine
     let useCap := B.lt tCap tFull
     let tNum := bsel useCap tCap tFull
     let step := B.div tNum (B.ofInt (Int.ofNat nPanels))
     let d2 := B.sq dHi
     let d4 := B.sq d2
     let bodySum := iBodyAbLoop step mu h sig2 d2 d4 0 nPanels B.zero
     let tail :=
       bsel useCap
         (let sHalf := B.sqrt (B.scalePow2 sig2 (-1))
          let pref := B.sqrt (B.div B.piBall (B.scalePow2 sig2 1))
          let zc := B.mul sHalf tCap
          let r1 := B.div (B.add (B.mul pref (B.erfc zc))
                                 (B.mul tCap (B.exp (B.neg (B.sq zc))))) sig2
          B.mul cMaxBodyB r1)
         B.zero
     (B.mul twoOverPiB (B.add bodySum tail)).upperBall)
    badB

/-! ## 7. `cos2pi` (Proposition 4.2) Primitives (`Cos2Pi`) -/

/-- Exact `cos2piPmin B_lo V_lo = 1 - 2 π² (1 - B_lo - V_lo)`. -/
def cos2piPminB (bLo vLo : B) : B :=
  B.sub B.one (B.mul twoPiSqB (B.sub B.one (B.add bLo vLo)))

/-- Pointwise `G_k(V_lo, k, U) = (-cos(2π √(U/k)))^k · exp(-2π² max(0, V_lo - U))` (`k ≥ 1`). -/
def cos2piGkPtB (vLo : B) (k : Nat) (uB : B) : B :=
  bsel (band (Nat.blt 0 k) (B.pos uB))
    (let a := B.sqrt (B.div uB (B.ofInt (Int.ofNat k)))
     let c := B.neg (B.cos2pi a)
     let rem := B.max (B.sub vLo uB) B.zero
     let eRem := B.exp (B.neg (B.mul twoPiSqB rem))
     bsel (B.nonneg c) (B.mul (B.powNat c k) eRem) badB)
    badB

/-- Region-2 panel upper bound `G_k(V_lo, k, U)` for `U ∈ [ta, tb] ⊆ [k/4, min(vLo, 9k/16))`:
`(-cos(2π √(ta/k)))^k · exp(-2π² max(0, vLo - tb))` (`Cos2Pi.G_k_panel_le_region2`). -/
def cos2piGkPanelUb (vLo : B) (k : Nat) (taB tbB : B) : B :=
  bsel (band (Nat.blt 0 k) (band (B.pos taB) (B.le taB tbB)))
    (let aLo := B.sqrt (B.div taB (B.ofInt (Int.ofNat k)))
     let cHi := B.neg (B.cos2pi aLo)
     let rem := B.max (B.sub vLo tbB) B.zero
     let eHi := B.exp (B.neg (B.mul twoPiSqB rem))
     bsel (B.nonneg cHi) (B.mul (B.powNat cHi k) eHi).upperBall badB)
    badB

/-! ## 8. `S_4`-Lagrange (Theorem 4.3, `w1d_tilt = 4`) Primitives (`S4Lagrange`) -/

/-- One term of `gaussExpect_Phi2pt`: `σ φ(m/σ) - m Φ(-m/σ)`. -/
def g1ptTermB (mB sigB : B) : B :=
  let z := B.div mB sigB
  let phiZ := B.mul invSqrt2PiB (B.exp (B.neg (B.scalePow2 (B.sq z) (-1))))
  B.sub (B.mul sigB phiZ) (B.mul mB (B.PhiNeg z))

/-- Exact `E[Φ_{μ,Δ,τ}(Z)] = g1pt(μ - Δ, √(1+τ²)) + g1pt(μ + Δ, √(1+τ²))`
(matches `S4Lagrange.gaussExpect_Phi2pt`). -/
def g2ptB (muB deltaB tauB : B) : B :=
  bsel (B.pos tauB)
    (B.withStrict (B.sqrt (B.add B.one (B.sq tauB))) fun sig =>
     B.add (g1ptTermB (B.sub muB deltaB) sig) (g1ptTermB (B.add muB deltaB) sig))
    badB

/-- Exact `M1_antideriv α t = (√(π/(2α)) · erf(√(α/2) t) - t e^{-α t²/2}) / α`. -/
def m1AntiderivB (alphaB tB : B) : B :=
  bsel (band (B.pos alphaB) (B.nonneg tB))
    (B.withStrict (B.sqrt (B.scalePow2 alphaB (-1))) fun sa =>
     B.withStrict (B.sqrt (B.div B.piBall (B.scalePow2 alphaB 1))) fun pref =>
     B.withStrict (B.mul sa tB) fun z =>
     B.div (B.sub (B.mul pref (B.erf z)) (B.mul tB (B.exp (B.neg (B.sq z))))) alphaB)
    badB

/-- Exact `∫_T^∞ t² e^{-α t²/2} dt = (T e^{-α T²/2} + √(π/(2α)) · erfc(√(α/2) T)) / α`. -/
def r1TailB (alphaB tB : B) : B :=
  bsel (band (B.pos alphaB) (B.nonneg tB))
    (B.withStrict (B.sqrt (B.scalePow2 alphaB (-1))) fun sa =>
     B.withStrict (B.sqrt (B.div B.piBall (B.scalePow2 alphaB 1))) fun pref =>
     B.withStrict (B.mul sa tB) fun z =>
     B.div (B.add (B.mul tB (B.exp (B.neg (B.sq z)))) (B.mul pref (B.erfc z))) alphaB)
    badB

/-- Convex function `ψ_k(t_a, t_b, λ, k, x)` (matches `S4Lagrange.psi_k`). -/
def psiKValB (taB tbB lamB : B) (k : Nat) (xB : B) : B :=
  let kPi := B.mul (B.ofInt (Int.ofNat k)) B.piBall
  let invX := B.inv xB
  let r := B.sub (B.mul kPi invX) B.one
  let u4 := B.add (B.sub (B.mul (B.sq kPi) invX) (B.scalePow2 kPi 1)) xB
  let ta2 := B.sq taB
  let cLam := B.div lamB (B.sq tbB)
  B.add
    (B.add (B.mul (B.scalePow2 ta2 (-1)) (B.sq r))
           (B.mul (B.mul ta2 inv12B) (B.sq u4)))
    (B.mul cLam (B.sq xB))

/-- First derivative `ψ_k'(t_a, t_b, λ, k, x)` (matches `S4Lagrange.psi_k_deriv`). -/
def psiKDerivB (taB tbB lamB : B) (k : Nat) (xB : B) : B :=
  let kPi := B.mul (B.ofInt (Int.ofNat k)) B.piBall
  let kPi2 := B.sq kPi
  let invX := B.inv xB
  let invX2 := B.sq invX
  let r := B.sub (B.mul kPi invX) B.one
  let u4 := B.add (B.sub (B.mul kPi2 invX) (B.scalePow2 kPi 1)) xB
  let u4d1 := B.sub B.one (B.mul kPi2 invX2)
  let ta2 := B.sq taB
  let cLam := B.div lamB (B.sq tbB)
  B.add
    (B.add (B.neg (B.mul (B.mul ta2 r) (B.mul kPi invX2)))
           (B.mul (B.div ta2 B.six) (B.mul u4 u4d1)))
    (B.scalePow2 (B.mul cLam xB) 1)

/-- Single-tangent lower bound on `min_{x ∈ [xa, xb]} ψ_k(x)` via convexity (`psi_k_tangent_le`).
Takes pre-computed rational tangent point `x0 > 0` (`x0` need not lie in `[xa, xb]`, only `x0 > 0`!).
For `λ = 0`, using `x0 = xb` yields the exact minimum (since `ψ_k' ≤ 0` on `(0, kπ]`). -/
def psiKLobeMinLb (taB tbB lamB : B) (k : Nat) (xMaxB : B) (x0Q : QPair) : B :=
  let kPi := B.mul (B.ofInt (Int.ofNat k)) B.piBall
  let xa := B.sub kPi B.halfPiBall
  let xb := B.min kPi xMaxB
  bsel (B.le xb xa) (B.ofInt 1000)
    (let x0B := qToB x0Q
     bsel (B.pos x0B)
       (B.withStrict (psiKValB taB tbB lamB k x0B) fun v0 =>
        B.withStrict (psiKDerivB taB tbB lamB k x0B) fun d1 =>
        let tA := B.add v0 (B.mul d1 (B.sub xa x0B))
        let tB := B.add v0 (B.mul d1 (B.sub xb x0B))
        (B.min tA tB).lowerBall)
       badB)

/-- Evaluate `H_j ≥ sup_{t ∈ [ta, tb], w ∈ (0, δ²]} (log|cos(√w t)|/w - λ w)` using explicit
per-lobe tangent points `lobeX0s = [x0_1, ..., x0_K]`. Verifies `(K + 1/2)π ≥ δ · tb`. -/
def supLagrangeLobes (taB tbB lamB xMaxB : B) (k : Nat) (acc : B) : List QPair → B
  | [] =>
    -- Verify all lobes past `k - 1` have left endpoint `(k - 1/2)π ≥ xMax`
    let cut := B.sub (B.mul (B.ofInt (Int.ofNat k)) B.piBall) B.halfPiBall
    bsel (B.le xMaxB cut) acc badB
  | x0 :: rest =>
    let pMin := psiKLobeMinLb taB tbB lamB k xMaxB x0
    let cand := (B.neg pMin).upperBall
    supLagrangeLobes taB tbB lamB xMaxB (k + 1) (maxUb acc cand) rest

/-- Full `S4Lagrange` panel supremum `H_j` including `k = 0` (`-ta² / 2`). -/
def supLagrangePanelUb (taB tbB dHiB lamB : B) (lobeX0s : List QPair) : B :=
  bsel (band (band (B.pos taB) (B.le taB tbB)) (band (B.pos dHiB) (B.nonneg lamB)))
    (let xMax := (B.mul dHiB tbB).upperBall
     let h0 := (B.neg (B.scalePow2 (B.sq taB) (-1))).upperBall
     supLagrangeLobes taB tbB lamB xMax 1 h0 lobeX0s)
    badB

/-- One tail panel witness `(tHi, λ, lobeX0s)` for `S4Lagrange`. -/
structure S4TailPanel where
  tHi    : QPair
  lam    : QPair
  lobeX0 : List QPair

/-- Compact computed tail term `(c_j, λ_j, H_j)` (`c_j ≥ 0, λ_j ≥ 0`). -/
structure S4Term where
  c   : B
  lam : B
  H   : B

/-- Complete evaluated `S4Lagrange` model `(G_hi, M_body_hi, I_exp_tot, terms)`. -/
structure S4Model where
  gHi      : B
  mBodyHi  : B
  iExpTot  : B
  terms    : List S4Term
  ok       : Bool

/-- Uniform `nBody`-panel body loop for `S4Lagrange` (`s_k = k · tB / nBody`). -/
def s4BodyLoop (dt muB deltaB alphaB : B) (k rem : Nat) (prevM1 acc : B) : B :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let ta := B.mul dt (B.ofInt (Int.ofNat k))
    let tb := B.mul dt (B.ofInt (Int.ofNat (k + 1)))
    let curM1 := m1AntiderivB alphaB tb
    let dm1 := posPartB (B.sub curM1 prevM1)
    let tIv := B.hull ta tb
    let kc := B.mul (B.cos (B.mul muB tIv)) (B.cos (B.mul deltaB tIv))
    let kcPos := posPartB kc
    let term := B.mul (B.mul kcPos dm1) inv12B
    s4BodyLoop dt muB deltaB alphaB (k + 1) rem' curM1 (B.add acc term).upperBall

/-- Tail panel loop for `S4Lagrange`: walks `[t0, p1.tHi, p2.tHi, ...]` checking exact `qLe`.
Returns `(iExpAcc, tLastQ, termsRev, allOk)`. -/
def s4TailLoop (muB deltaB tau2B dHiB : B) (taQ : QPair) (iAcc : B) (terms : List S4Term) :
    List S4TailPanel → (B × QPair × List S4Term × Bool)
  | [] => (iAcc, taQ, terms, true)
  | p :: rest =>
    let ta := qToB taQ
    let tb := qToB p.tHi
    let lamB := qToB p.lam
    let stepOk := band (band (qPos taQ) (qLt taQ p.tHi)) (qNonneg p.lam)
    bsel stepOk
      (let wj := iExpDiffUb ta tb tau2B
       let tIv := B.hull ta tb
       let kcIv := B.mul (B.cos (B.mul muB tIv)) (B.cos (B.mul deltaB tIv))
       let kcAbs := kcIv.absMax
       let kcPos := posPartB kcIv
       let eTerm := B.exp (B.neg (B.scalePow2 (B.sq ta) (-1)))
       let iAdd := (B.mul (B.mul kcPos wj) eTerm).upperBall
       let iAcc' := (B.add iAcc iAdd).upperBall
       let hUb := supLagrangePanelUb ta tb dHiB lamB p.lobeX0
       let cj := (B.mul kcAbs wj).upperBall
       let allOk := band (band iAcc'.ok hUb.ok) cj.ok
       bsel allOk
         (s4TailLoop muB deltaB tau2B dHiB p.tHi iAcc' ({ c := cj, lam := lamB, H := hUb } :: terms) rest)
         (badB, p.tHi, [], false))
      (badB, taQ, [], false)

/-- Build the complete outward-sound `S4Lagrange` model on `[0, ∞)` matching
`S4Lagrange.s4_lagrange_Fcap_bound` (48 or caller-chosen uniform body panels + tail panels). -/
def buildS4Model (dHiB : B) (muQ deltaQ tauQ : QPair) (nBody : Nat) (tCapB : B)
    (t0Q : QPair) (panels : List S4TailPanel) : S4Model :=
  let muB := qToB muQ
  let deltaB := qToB deltaQ
  let tauB := qToB tauQ
  let t0B := qToB t0Q
  let tCut := B.div B.halfPiBall dHiB
  let alphaBody := (B.add (B.sub B.one (B.mul q3_5B (B.sq dHiB))) (B.sq tauB)).lowerBall
  let okBasic :=
    band (band (B.pos dHiB) (band (qNonneg muQ) (band (qOk deltaQ) (qPos tauQ))))
         (band (band (Nat.blt 0 nBody) (B.pos alphaBody))
               (band (band (qPos t0Q) (B.le t0B tCut)) (B.pos tCapB)))
  bsel okBasic
    (let gHi := (g2ptB muB deltaB tauB).upperBall
     let useCap := B.lt tCapB tCut
     let tB := bsel useCap tCapB tCut
     let dt := B.div tB (B.ofInt (Int.ofNat nBody))
     let bodySum := s4BodyLoop dt muB deltaB alphaBody 0 nBody B.zero B.zero
     let bodyTail := bsel useCap (B.mul (r1TailB alphaBody tCapB) inv12B) B.zero
     let mBodyHi := (B.mul twoOverPiB (B.add bodySum bodyTail)).upperBall
     let tau2 := B.sq tauB
     let (iAcc, tLastQ, terms, tOk) := s4TailLoop muB deltaB tau2 dHiB t0Q B.zero [] panels
     let tLast := qToB tLastQ
     let tailEndOk := B.le tCut tLast
     let rem1 := iExpUb tLast (B.add B.one tau2)
     let rem2 := iExpUb tLast tau2
     let iExpTot := (B.add (B.add iAcc rem1) rem2).upperBall
     let allOk := band (band (band gHi.ok mBodyHi.ok) tOk) (band tailEndOk iExpTot.ok)
     { gHi := gHi, mBodyHi := mBodyHi, iExpTot := iExpTot, terms := terms, ok := allOk })
    { gHi := badB, mBodyHi := badB, iExpTot := badB, terms := [], ok := false }

/-- Upper bound on `F_cap(S) = M_body · S + I_exp_tot + ∑ c_j min(1, exp(λ_j S + H_j))`. -/
def evalFcapTermsUb (sB : B) : List S4Term → B → B
  | [], acc => acc
  | tm :: rest, acc =>
    let arg := B.add (B.mul tm.lam sB) tm.H
    let factor := bsel (B.nonneg arg) B.one (bestUb (B.exp arg) B.one)
    let term := (B.mul tm.c factor).upperBall
    evalFcapTermsUb sB rest (B.add acc term).upperBall

def evalFcapUb (m : S4Model) (sB : B) : B :=
  bsel (band m.ok (B.nonneg sB))
    (let base := (B.add (B.mul m.mBodyHi sB) m.iExpTot).upperBall
     evalFcapTermsUb sB m.terms base)
    badB

/-- Upper bound on the convex-majorant difference `F̃_{S₀}(S₁) - F̃_{S₀}(S₀)`
where `F̃_{S₀}(S)` freezes capped terms (`λ_j S₀ + H_j ≥ 0`) to `c_j` and uses
`c_j (exp(λ_j S₁ + H_j) - exp(λ_j S₀ + H_j))` for remaining uncapped terms (`λ_j S₀ + H_j < 0`).
Notice: when `lam_j S₀ + H_j` straddles `0`, treating it as uncapped (`exp` difference ≥ `0`)
would give an upper bound ONLY if `c_j (exp(λ_j S₁ + H_j) - exp(λ_j S₀ + H_j)) ≥ 0` — wait:
`F̃(S₁) - F̃(S₀) = M_body (S₁ - S₀) + ∑_{j : λ_j S₀ + H_j < 0} c_j (exp(λ_j S₁ + H_j) - exp(λ_j S₀ + H_j))`,
and every term with `λ_j S₀ + H_j ≥ 0` contributes `0`! Using `max(0, exp(λ_j S₁ + H_j) - exp(λ_j S₀ + H_j))`
whenever `¬ (0 ≤ λ_j S₀ + H_j)` (checked with `B.nonneg arg0`) is ALWAYS sound because every term ≥ 0! -/
def evalFtildeDiffTermsUb (s0B s1B : B) : List S4Term → B → B
  | [], acc => acc
  | tm :: rest, acc =>
    let arg0 := B.add (B.mul tm.lam s0B) tm.H
    bsel (B.nonneg arg0)
      (evalFtildeDiffTermsUb s0B s1B rest acc)
      (let arg1 := B.add (B.mul tm.lam s1B) tm.H
       let diff := posPartB (B.sub (B.exp arg1) (B.exp arg0))
       let term := (B.mul tm.c diff).upperBall
       evalFtildeDiffTermsUb s0B s1B rest (B.add acc term).upperBall)

/-- Upper bound on the exact secant slope `(F̃_{S₀}(S₁) - F̃_{S₀}(S₀)) / (S₁ - S₀)` (`S₀ < S₁`). -/
def evalFtildeSlopeUb (m : S4Model) (s0B s1B : B) : B :=
  bsel (band m.ok (B.lt s0B s1B))
    (let ds := B.sub s1B s0B
     let lin := B.mul m.mBodyHi ds
     let num := evalFtildeDiffTermsUb s0B s1B m.terms lin.upperBall
     (B.div num ds).upperBall)
    badB

end YuQ9.Cert.FourierEval


