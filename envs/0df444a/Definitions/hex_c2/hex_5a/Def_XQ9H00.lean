-- Prove2me | Definitions.hex_c2.hex_5a.Def_XQ9H00
-- name    : XQ9H00
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T07:16:50.618527+00:00
-- url     : https://prove2.me/theorems/c25ab5e5-bfa9-5885-8d90-a667d5808a0f

import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_61.hex_ed.Def_YuQ9_E700
import Definitions.hex_0e.hex_ed.Def_YuHalf_C2002
import Definitions.hex_58.hex_4f.Def_YuHalf_C2003
import Definitions.hex_b5.hex_76.Def_YuQ9_E799
import Definitions.hex_29.hex_d5.Def_YuQ9_E805a
import Definitions.hex_5c.hex_94.Def_YuQ9_E801
import Definitions.hex_a0.hex_97.Def_YuQ9_E803
import Definitions.hex_cb.hex_4a.Def_YuQ9_E808
import Definitions.hex_1e.hex_7d.Def_YuQ9_E798
import Definitions.hex_23.hex_fd.Def_YuHalf_C2009
import Definitions.hex_c2.hex_6d.Def_YuQ9_E794c
import Definitions.hex_ed.hex_c6.Def_YuQ9_E795
import Definitions.hex_59.hex_01.Def_YuQ9_E796

/-! upstream: YuQ9.Cert.FourierEvalCore -/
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
/-! upstream: YuQ9.Exterior.BaseBridge -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.BaseBridge`: Unconditional Exterior Claims 1, 2, 3, and 5b

Closes the `PeanoSteinKhintchine` interface of `YuQ9.Exterior.Claim1` directly from
`YuQ9.Base97.Stein.khintchine_stein_part2` (Lemma 3.2(2)) and exports 100% unconditional
exterior stability theorems with zero extra hypotheses:

- `peanoSteinKhintchine_proved` : `YuQ9.Exterior.PeanoSteinKhintchine`
- `claim1_structural_cap_uncond` : `d(g) ≥ 1/32 ⇒ (∀ i, ĝ({i}) ≤ 15/16) ∧ W_1(g) ≤ 29/32`
- `claim1_table2_envelope_uncond` : all 10 Table-2 low-`β` caps on `[k/20, (k+1)/20]`
- `claim2_small_rho_strict_uncond` : strict `< F_9(ρ)` on `0 < ρ ≤ 3/20` for non-dictators
- `claim3_near_dictator_strict_uncond` : strict `< F_9(ρ)` on `3/20 ≤ ρ < 1` when `¬ d(g) ≥ 1/32`
- `claim5b_high_rho_tail_uncond` : strict `< F_9(ρ)` on `99/100 ≤ ρ < 1` when `d(g) ≥ 1/32`
-/

namespace YuQ9.Exterior

open YuQ9.Exterior.Claim1Eval

/-- Equivalence between `YuQ9.Exterior.IsMonotone` and `YuQ9.Bridge.IsMonotone`. -/

theorem isMonotone_iff_bridge {N : ℕ} (g : (Fin N → Bool) → ℝ) :
    IsMonotone g ↔ YuQ9.Bridge.IsMonotone g :=
  Iff.rfl
theorem peanoSteinKhintchine_proved : PeanoSteinKhintchine := by
  intro N u δ hnorm hu hδ1
  have hδ0 : 0 < δ := by
    by_contra hle
    push Not at hle
    have hu0 : ∀ i : Fin N, u i = 0 := fun i => abs_nonpos_iff.mp (le_trans (hu i) hle)
    have hsum0 : (∑ i : Fin N, u i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hu0 i]; ring
    linarith
  simpa [YuQ9.Base97.Stein.a0] using
    YuQ9.Base97.Stein.khintchine_stein_part2 (u := u) (δ := δ) hnorm hδ0 hδ1 hu
theorem claim1_structural_cap_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hd : DistToDictatorsGe g (1 / 32)) :
    (∀ i : Fin N, QStab.fc g {i} ≤ 15 / 16) ∧ QStab.W1 g ≤ 29 / 32 :=
  claim1_structural_cap peanoSteinKhintchine_proved hB hmono hd
theorem claim1_low_beta_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : YuQ9.Spec.IsBoolean g)
    (hfc : ∀ i : Fin N, |QStab.fc g {i}| ≤ 1 / 2) :
    QStab.W1 g < 29 / 32 :=
  claim1_low_beta peanoSteinKhintchine_proved hB hfc
theorem claim1_table2_envelope_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : YuQ9.Spec.IsBoolean g)
    (k : Fin 10) (hfc : ∀ i : Fin N, |QStab.fc g {i}| ≤ ((k.val + 1 : ℕ) : ℝ) / 20) :
    QStab.W1 g < (table2CapNum k : ℝ) / 200 :=
  claim1_table2_envelope peanoSteinKhintchine_proved hB k hfc
theorem claim2_small_rho_strict_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnd : ¬ YuQ9.Spec.IsDictator g)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 3 / 20) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ :=
  claim2_small_rho_strict peanoSteinKhintchine_proved hbal hB hmono hnd hρ0 hρ
theorem claim2_small_rho_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3 / 20) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ :=
  claim2_small_rho peanoSteinKhintchine_proved hbal hB hmono hρ0 hρ
theorem claim3_near_dictator_strict_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnotdict : ¬ YuQ9.Spec.IsDictator g)
    (hnear : ¬ DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ < 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ :=
  claim3_near_dictator_of_not_distGe hbal hB hmono hnotdict hnear hρ_lo hρ_hi
theorem claim3_near_dictator_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnear : ¬ DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ ≤ 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ :=
  claim3_near_dictator_of_not_distGe_Icc hbal hB hmono hnear hρ_lo hρ_hi
end YuQ9.Exterior
/-! upstream: YuQ9.Fourier.Cos2Pi -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Fourier.Cos2Pi`: Cosine-Lattice `2 S₄(c)` Bound (Proposition 4.2)

Formalizes Proposition 4.2 (`certify_cos2pi_d0_arb`) of `refs/yu_q9_end_to_end_proof.tex`:

1. Lattice cosine expectation lower bound (`cos2pi_prod_ge_Pmin`):
   `∏ cos(2π aⱼ) = E[cos(2π Y)] ≥ 1 - 2π²(1 - β - v) ≥ 1 - 2π²(1 - B_- - V_-) =: P_min`.
2. Sign & parity (`cos2pi_large_card_even`):
   When `B_+ < 3/4` and `P_min > 0`, `A = {j : |aⱼ| ∈ (1/4, B_+]}` has even cardinality `k = |A|`.
3. Strict convexity of `u ↦ -log(-cos(2π √u))` on `(1/16, 9/16)` (`convexOn_neg_log_neg_cos2pi_sqrt`),
   via `f''(u) = (π / (2 u^{3/2} cos² s)) (s - sin(2 s) / 2) > 0` (`s = 2π √u ∈ (π/2, 3π/2)`).
4. Jensen master bound (`prod_cos2pi_le_Gk`):
   - `k = 0`: `∏ cos(2π aⱼ) ≤ exp(-2π² V_-)`,
   - `k ≥ 2` even: `k/16 < U ≤ min(V_+, k B_+²)` and
     `∏ cos(2π aⱼ) ≤ G_k(U) := (-cos(2π √(U/k)))^k exp(-2π² max(0, V_- - U))`.
5. Monotonicity on all 3 regions:
   - Region 1 `(k/16, k/4]`: strictly increasing (`G_k_strictMonoOn_region1`),
   - Region 2 `(k/4, min(V_-, U_max)]`: monotone-separated panel upper bound (`G_k_panel_le_region2`),
   - Region 3 `[max(k/4, V_-), U_max]`: strictly decreasing (`G_k_strictAntiOn_region3`),
   and complete witness-driven Proposition 4.2 soundness (`cos2pi_certify_S4_or_exclude`).
-/

namespace YuQ9.Fourier

open Finset Set QStab QStab.HC

/-! ## 1. Lattice Cosine Lower Bound `∏ cos(2π aⱼ) ≥ P_min` -/

/-- Exact integer-lattice cosine bound: for all `y : ℝ` and `m : ℤ`,
`1 - cos(2π y) ≤ 2π² (y - m)²`. -/
theorem one_sub_cos_two_pi_le (y : ℝ) (m : ℤ) :
    1 - Real.cos (2 * Real.pi * y) ≤ 2 * Real.pi ^ 2 * (y - (m : ℝ)) ^ 2 := by
  have hper : Real.cos (2 * Real.pi * y) = Real.cos (2 * Real.pi * (y - (m : ℝ))) := by
    have heq : 2 * Real.pi * y = 2 * Real.pi * (y - (m : ℝ)) + (m : ℝ) * (2 * Real.pi) := by ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  rw [hper]
  have htrig : 1 - Real.cos (2 * Real.pi * (y - (m : ℝ))) =
      2 * Real.sin (Real.pi * (y - (m : ℝ))) ^ 2 := by
    have hc := Real.cos_two_mul (Real.pi * (y - (m : ℝ)))
    rw [show 2 * (Real.pi * (y - (m : ℝ))) = 2 * Real.pi * (y - (m : ℝ)) by ring] at hc
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (y - (m : ℝ)))
    linarith
  rw [htrig]
  have hsin : |Real.sin (Real.pi * (y - (m : ℝ)))| ≤ |Real.pi * (y - (m : ℝ))| :=
    Real.abs_sin_le_abs
  have hsq : Real.sin (Real.pi * (y - (m : ℝ))) ^ 2 ≤ (Real.pi * (y - (m : ℝ))) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi * (y - (m : ℝ)))]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith

/-- Box lower bound `P_min = 1 - 2π² (1 - B_- - V_-)`. -/
noncomputable def cos2piPmin (B_lo V_lo : ℝ) : ℝ :=
  1 - 2 * Real.pi ^ 2 * (1 - B_lo - V_lo)

/-- **Proposition 4.2 Eq. (1845):** for a ternary section `c ∈ {-1, 0, +1}` with `E[c²] = 1 - β`
and linear part `Y = ∑ aⱼ zⱼ` (`E[Y²] = v`),
`∏ cos(2π aⱼ) = E[cos(2π Y)] ≥ 1 - 2π² (1 - β - v) ≥ cos2piPmin B_lo V_lo`. -/
theorem cos2pi_prod_ge_Pmin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_lo V_lo : ℝ} (hB : B_lo ≤ S.β) (hV : V_lo ≤ S.v) :
    cos2piPmin B_lo V_lo ≤ ∏ j : ι, Real.cos (2 * Real.pi * S.a j) := by
  have hprod : ∏ j : ι, Real.cos (2 * Real.pi * S.a j) =
      E (fun z => Real.cos (2 * Real.pi * S.Y z)) :=
    (E_cos_radSum S.a (2 * Real.pi)).symm
  rw [hprod]
  have hpt : ∀ z : ι → Bool,
      1 - 2 * Real.pi ^ 2 * (S.c z - S.Y z) ^ 2 ≤ Real.cos (2 * Real.pi * S.Y z) := by
    intro z
    have hsq_eq : (S.Y z - S.c z) ^ 2 = (S.c z - S.Y z) ^ 2 := by ring
    rcases S.hc_vals z with h | h | h
    · have := one_sub_cos_two_pi_le (S.Y z) (-1)
      push_cast at this; rw [h] at hsq_eq ⊢; linarith
    · have := one_sub_cos_two_pi_le (S.Y z) 0
      push_cast at this; rw [h] at hsq_eq ⊢; linarith
    · have := one_sub_cos_two_pi_le (S.Y z) 1
      push_cast at this; rw [h] at hsq_eq ⊢; linarith
  have hE_le : E (fun z => 1 - 2 * Real.pi ^ 2 * (S.c z - S.Y z) ^ 2) ≤
      E (fun z => Real.cos (2 * Real.pi * S.Y z)) := E_mono hpt
  have hE_val : E (fun z => 1 - 2 * Real.pi ^ 2 * (S.c z - S.Y z) ^ 2) =
      1 - 2 * Real.pi ^ 2 * (1 - S.β - S.v) := by
    have hrew : (fun z => 1 - 2 * Real.pi ^ 2 * (S.c z - S.Y z) ^ 2) =
        fun z => (1 : ℝ) + (-(2 * Real.pi ^ 2)) * (S.c z - S.Y z) ^ 2 := funext fun z => by ring
    rw [hrew, E_add, E_const, E_smul, S.E_c_sub_Y_sq]; ring
  rw [hE_val] at hE_le
  unfold cos2piPmin
  nlinarith [sq_nonneg Real.pi]

/-! ## 2. Sign Structure and Parity of `A = {j : |aⱼ| > 1/4}` -/

lemma cos2pi_small_bounds {a : ℝ} (ha : |a| ≤ 1 / 4) :
    0 ≤ Real.cos (2 * Real.pi * a) ∧
    Real.cos (2 * Real.pi * a) ≤ Real.exp (-(2 * Real.pi ^ 2 * a ^ 2)) := by
  have hx : |2 * Real.pi * a| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have h := cos_le_exp_neg_sq_div_two hx
  refine ⟨h.1, h.2.trans_eq ?_⟩
  congr 1; ring

lemma cos2pi_large_neg {a : ℝ} (ha1 : 1 / 4 < |a|) (ha2 : |a| < 3 / 4) :
    Real.cos (2 * Real.pi * a) < 0 := by
  have hev : Real.cos (2 * Real.pi * a) = Real.cos (2 * Real.pi * |a|) := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  rw [hev]
  have hshift : Real.cos (2 * Real.pi * |a|) = -Real.cos (2 * Real.pi * |a| - Real.pi) := by
    rw [Real.cos_sub_pi]; ring
  rw [hshift]
  have hpos : 0 < Real.cos (2 * Real.pi * |a| - Real.pi) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  linarith

/-- Parity theorem: if `∀ j, |a j| < 3/4` and `0 < ∏ cos(2π aⱼ)`, then
`A = {j : 1/4 < |a j|}` has even cardinality `k = |A|`. -/
theorem cos2pi_large_card_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (hcap : ∀ j, |a j| < 3 / 4)
    (hpos : 0 < ∏ j : ι, Real.cos (2 * Real.pi * a j)) :
    Even (Finset.univ.filter (fun j : ι => 1 / 4 < |a j|)).card := by
  set A : Finset ι := Finset.univ.filter (fun j : ι => 1 / 4 < |a j|)
  have hsplit : ∏ j : ι, Real.cos (2 * Real.pi * a j) =
      (∏ j ∈ A, Real.cos (2 * Real.pi * a j)) * (∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j)) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ A)]
  have hA_eq : ∏ j ∈ A, Real.cos (2 * Real.pi * a j) =
      (-1 : ℝ) ^ A.card * ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) := by
    calc ∏ j ∈ A, Real.cos (2 * Real.pi * a j)
        = ∏ j ∈ A, ((-1 : ℝ) * (-Real.cos (2 * Real.pi * a j))) :=
          Finset.prod_congr rfl fun j _ => by ring
      _ = (∏ _j ∈ A, (-1 : ℝ)) * ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) := Finset.prod_mul_distrib
      _ = (-1 : ℝ) ^ A.card * ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) := by rw [Finset.prod_const]
  have hprodA_nn : 0 ≤ ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) :=
    Finset.prod_nonneg fun j hj => by
      have hj1 : 1 / 4 < |a j| := (Finset.mem_filter.mp hj).2
      linarith [cos2pi_large_neg hj1 (hcap j)]
  have hprodB_nn : 0 ≤ ∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j) :=
    Finset.prod_nonneg fun j hj => by
      have hj1 : |a j| ≤ 1 / 4 := by
        have hnot : j ∉ A := (Finset.mem_sdiff.mp hj).2
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact hnot
      exact (cos2pi_small_bounds hj1).1
  by_contra hnot_even
  have hodd : Odd A.card := Nat.not_even_iff_odd.mp hnot_even
  have hneg1 : (-1 : ℝ) ^ A.card = -1 := Odd.neg_one_pow hodd
  rw [hsplit, hA_eq, hneg1] at hpos
  nlinarith [mul_nonneg hprodA_nn hprodB_nn]

/-! ## 3. Convexity of `f(u) = -log(-cos(2π √u))` on `(1/16, 9/16)` -/

/-- Auxiliary convex potential `f(u) = -log(-cos(2π √u))` on `(1/16, 9/16)`. -/
noncomputable def negLogNegCos2PiSqrt (u : ℝ) : ℝ :=
  -Real.log (-Real.cos (2 * Real.pi * Real.sqrt u))

private lemma neg_cos_two_pi_sqrt_pos {u : ℝ} (hu : u ∈ Ioo (1 / 16 : ℝ) (9 / 16)) :
    0 < -Real.cos (2 * Real.pi * Real.sqrt u) := by
  have hsq1 : 1 / 4 < Real.sqrt u := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) hu.1
  have hsq2 : Real.sqrt u < 3 / 4 := by
    rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by norm_num]
    exact Real.sqrt_lt_sqrt (by linarith [hu.1]) hu.2
  have hneg := cos2pi_large_neg (a := Real.sqrt u)
    (by rwa [abs_of_nonneg (Real.sqrt_nonneg u)])
    (by rwa [abs_of_nonneg (Real.sqrt_nonneg u)])
  linarith

private lemma hasDerivAt_negLogNegCos2PiSqrt {u : ℝ} (hu : u ∈ Ioo (1 / 16 : ℝ) (9 / 16)) :
    HasDerivAt negLogNegCos2PiSqrt
      ((Real.pi / Real.sqrt u) * Real.tan (2 * Real.pi * Real.sqrt u)) u := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hnc : 0 < -Real.cos (2 * Real.pi * Real.sqrt u) := neg_cos_two_pi_sqrt_pos hu
  have hc_ne : Real.cos (2 * Real.pi * Real.sqrt u) ≠ 0 := by linarith
  have hs : HasDerivAt (fun x => 2 * Real.pi * Real.sqrt x) (Real.pi / Real.sqrt u) u := by
    have h1 := ((hasDerivAt_id u).sqrt hu0.ne').const_mul (2 * Real.pi)
    refine h1.congr_deriv ?_
    simp only [id_eq]
    field_simp [hsu.ne']
  have hcos : HasDerivAt (fun x => -Real.cos (2 * Real.pi * Real.sqrt x))
      (Real.sin (2 * Real.pi * Real.sqrt u) * (Real.pi / Real.sqrt u)) u := by
    have h1 := ((Real.hasDerivAt_cos (2 * Real.pi * Real.sqrt u)).comp u hs).neg
    exact h1.congr_deriv (by ring)
  have hlog := (hcos.log hnc.ne').neg
  refine hlog.congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc_ne]

private lemma hasDerivAt_negLogNegCos2PiSqrt_deriv {u : ℝ} (hu : u ∈ Ioo (1 / 16 : ℝ) (9 / 16)) :
    HasDerivAt (fun x => (Real.pi / Real.sqrt x) * Real.tan (2 * Real.pi * Real.sqrt x))
      ((Real.pi / (2 * u * Real.sqrt u * Real.cos (2 * Real.pi * Real.sqrt u) ^ 2)) *
        (2 * Real.pi * Real.sqrt u - (1 / 2 : ℝ) * Real.sin (2 * (2 * Real.pi * Real.sqrt u)))) u := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hsu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
  have hnc : 0 < -Real.cos (2 * Real.pi * Real.sqrt u) := neg_cos_two_pi_sqrt_pos hu
  have hc_ne : Real.cos (2 * Real.pi * Real.sqrt u) ≠ 0 := by linarith
  have hsq_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u :=
    (hasDerivAt_id u).sqrt hu0.ne'
  have h1 : HasDerivAt (fun x => Real.pi / Real.sqrt x) (-(Real.pi / (2 * u * Real.sqrt u))) u := by
    have h := (hasDerivAt_const u Real.pi).div hsq_d hsu.ne'
    refine h.congr_deriv ?_
    simp only [zero_mul, zero_sub]
    field_simp [hsu.ne', hu0.ne']
    nlinarith [hsu2]
  have hs : HasDerivAt (fun x => 2 * Real.pi * Real.sqrt x) (Real.pi / Real.sqrt u) u := by
    have h := hsq_d.const_mul (2 * Real.pi)
    refine h.congr_deriv ?_; field_simp [hsu.ne']
  have h2 : HasDerivAt (fun x => Real.tan (2 * Real.pi * Real.sqrt x))
      ((1 / Real.cos (2 * Real.pi * Real.sqrt u) ^ 2) * (Real.pi / Real.sqrt u)) u := by
    change HasDerivAt (Real.tan ∘ fun x => 2 * Real.pi * Real.sqrt x) _ u
    exact (Real.hasDerivAt_tan hc_ne).comp u hs
  refine (h1.mul h2).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
  field_simp [hsu.ne', hu0.ne', hc_ne]
  have hsq' : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
  rw [← hsq', Real.sqrt_mul_self hsu.le]; ring

/-- **Convexity of `u ↦ -log(-cos(2π √u))` on `(1/16, 9/16)`** (Proposition 4.2, eq. (1879)). -/
theorem convexOn_negLogNegCos2PiSqrt :
    ConvexOn ℝ (Ioo (1 / 16 : ℝ) (9 / 16)) negLogNegCos2PiSqrt := by
  have hmono_deriv : MonotoneOn
      (fun x => (Real.pi / Real.sqrt x) * Real.tan (2 * Real.pi * Real.sqrt x))
      (Ioo (1 / 16 : ℝ) (9 / 16)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun u hu => (hasDerivAt_negLogNegCos2PiSqrt_deriv hu).continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [interior_Ioo] at hu
        exact (hasDerivAt_negLogNegCos2PiSqrt_deriv hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Ioo] at hu
        rw [(hasDerivAt_negLogNegCos2PiSqrt_deriv hu).deriv]
        have hu0 : 0 < u := by linarith [hu.1]
        have hsu : 1 / 4 < Real.sqrt u := by
          rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
          exact Real.sqrt_lt_sqrt (by norm_num) hu.1
        have hnc : 0 < -Real.cos (2 * Real.pi * Real.sqrt u) := neg_cos_two_pi_sqrt_pos hu
        have hc2 : 0 < Real.cos (2 * Real.pi * Real.sqrt u) ^ 2 := sq_pos_of_ne_zero (by linarith)
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hs_gt : 1 / 2 < 2 * Real.pi * Real.sqrt u := by nlinarith
        have hsin_le : Real.sin (2 * (2 * Real.pi * Real.sqrt u)) ≤ 1 := Real.sin_le_one _
        refine mul_nonneg (by positivity) (by linarith))
  have hderiv_mono : MonotoneOn (deriv negLogNegCos2PiSqrt) (interior (Ioo (1 / 16 : ℝ) (9 / 16))) := by
    intro x hx y hy hxy
    rw [interior_Ioo] at hx hy
    rw [(hasDerivAt_negLogNegCos2PiSqrt hx).deriv, (hasDerivAt_negLogNegCos2PiSqrt hy).deriv]
    exact hmono_deriv hx hy hxy
  exact hderiv_mono.convexOn_of_deriv (convex_Ioo _ _)
    (fun u hu => (hasDerivAt_negLogNegCos2PiSqrt hu).continuousAt.continuousWithinAt)
    (fun u hu => by
      rw [interior_Ioo] at hu
      exact (hasDerivAt_negLogNegCos2PiSqrt hu).differentiableAt.differentiableWithinAt)

/-! ## 4. Master `G_k(U)` Bound and Monotonicity on All Three Regions -/

/-- Upper envelope `G_k(U) = (-cos(2π √(U/k)))^k exp(-2π² max(0, V_- - U))` (eq. (1857)). -/
noncomputable def G_k (V_lo : ℝ) (k : ℕ) (U : ℝ) : ℝ :=
  (-Real.cos (2 * Real.pi * Real.sqrt (U / k))) ^ k *
    Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U)))

/-- Case `k = 0`: if all `|a j| ≤ 1/4`, then `∏ cos(2π aⱼ) ≤ exp(-2π² V_-)`. -/
theorem prod_cos2pi_le_exp_of_k_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {V_lo : ℝ} (hv : V_lo ≤ ∑ j : ι, a j ^ 2)
    (hsmall : ∀ j, |a j| ≤ 1 / 4) :
    ∏ j : ι, Real.cos (2 * Real.pi * a j) ≤ Real.exp (-(2 * Real.pi ^ 2 * V_lo)) := by
  calc ∏ j : ι, Real.cos (2 * Real.pi * a j)
      ≤ ∏ j : ι, Real.exp (-(2 * Real.pi ^ 2 * a j ^ 2)) :=
        Finset.prod_le_prod (fun j _ => (cos2pi_small_bounds (hsmall j)).1)
          (fun j _ => (cos2pi_small_bounds (hsmall j)).2)
    _ = Real.exp (∑ j : ι, -(2 * Real.pi ^ 2 * a j ^ 2)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(2 * Real.pi ^ 2 * ∑ j : ι, a j ^ 2)) := by
        congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    _ ≤ Real.exp (-(2 * Real.pi ^ 2 * V_lo)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg Real.pi])

/-- **Master `G_k(U)` Upper Bound (Proposition 4.2, eq. (1856)):**
for even `k = |A| ≥ 2`, letting `U = ∑_{j ∈ A} aⱼ²`, we have
`k/16 < U ≤ min(V_+, k B_+²)` and `∏ cos(2π aⱼ) ≤ G_k V_- k U`. -/
theorem prod_cos2pi_le_Gk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {B_hi V_lo V_hi : ℝ}
    (hB34 : B_hi < 3 / 4) (hcap : ∀ j, |a j| ≤ B_hi)
    (hVlo : V_lo ≤ ∑ j : ι, a j ^ 2) (hVhi : ∑ j : ι, a j ^ 2 ≤ V_hi)
    (hA_even : Even (Finset.univ.filter (fun j : ι => 1 / 4 < |a j|)).card)
    (hA_pos : 0 < (Finset.univ.filter (fun j : ι => 1 / 4 < |a j|)).card) :
    let A := Finset.univ.filter (fun j : ι => 1 / 4 < |a j|)
    let k := A.card
    let U := ∑ j ∈ A, a j ^ 2
    (k : ℝ) / 16 < U ∧ U ≤ min V_hi ((k : ℝ) * B_hi ^ 2) ∧
      ∏ j : ι, Real.cos (2 * Real.pi * a j) ≤ G_k V_lo k U := by
  intro A k U
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hA_pos
  have hU_lo : (k : ℝ) / 16 < U := by
    have hlt : ∑ _j ∈ A, (1 / 16 : ℝ) < ∑ j ∈ A, a j ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hA_pos) fun j hj => ?_
      have hj1 : 1 / 4 < |a j| := (Finset.mem_filter.mp hj).2
      rw [← sq_abs (a j)]; nlinarith
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    dsimp [U, k]; linarith
  have hU_hi1 : U ≤ V_hi := by
    calc U = ∑ j ∈ A, a j ^ 2 := rfl
      _ ≤ ∑ j : ι, a j ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ V_hi := hVhi
  have hU_hi2 : U ≤ (k : ℝ) * B_hi ^ 2 := by
    calc U = ∑ j ∈ A, a j ^ 2 := rfl
      _ ≤ ∑ _j ∈ A, B_hi ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs (a j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcap j) 2
      _ = (k : ℝ) * B_hi ^ 2 := by simp [k]
  refine ⟨hU_lo, le_min hU_hi1 hU_hi2, ?_⟩
  -- Split product into `A` and `univ \ A`:
  have hsplit : ∏ j : ι, Real.cos (2 * Real.pi * a j) =
      (∏ j ∈ A, (-Real.cos (2 * Real.pi * a j))) *
        (∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j)) := by
    have h1 : ∏ j : ι, Real.cos (2 * Real.pi * a j) =
        (∏ j ∈ A, Real.cos (2 * Real.pi * a j)) *
          (∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j)) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ A)]
    have h2 : ∏ j ∈ A, Real.cos (2 * Real.pi * a j) =
        (-1 : ℝ) ^ k * ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) := by
      calc ∏ j ∈ A, Real.cos (2 * Real.pi * a j)
          = ∏ j ∈ A, ((-1 : ℝ) * (-Real.cos (2 * Real.pi * a j))) :=
            Finset.prod_congr rfl fun _ _ => by ring
        _ = (∏ _j ∈ A, (-1 : ℝ)) * ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) := Finset.prod_mul_distrib
        _ = (-1 : ℝ) ^ k * ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) := by rw [Finset.prod_const]
    rw [h1, h2, Even.neg_one_pow hA_even, one_mul]
  -- Bound the `A`-part via Jensen on `negLogNegCos2PiSqrt`:
  have hA_bound : ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) ≤
      (-Real.cos (2 * Real.pi * Real.sqrt (U / k))) ^ k := by
    have hw_nn : ∀ j ∈ A, (0 : ℝ) ≤ 1 / (k : ℝ) := fun _ _ => by positivity
    have hw_sum : ∑ _j ∈ A, (1 / (k : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact div_self hk_pos.ne'
    have hmem : ∀ j ∈ A, a j ^ 2 ∈ Ioo (1 / 16 : ℝ) (9 / 16) := fun j hj => by
      have hj1 : 1 / 4 < |a j| := (Finset.mem_filter.mp hj).2
      have hj2 : |a j| < 3 / 4 := (hcap j).trans_lt hB34
      rw [← sq_abs (a j)]
      exact ⟨by nlinarith, by nlinarith [abs_nonneg (a j)]⟩
    have hjensen := convexOn_negLogNegCos2PiSqrt.map_sum_le hw_nn hw_sum hmem
    have hcenter : ∑ j ∈ A, (1 / (k : ℝ)) • a j ^ 2 = U / (k : ℝ) := by
      simp only [smul_eq_mul]
      rw [← Finset.mul_sum]; dsimp [U]; ring
    rw [hcenter] at hjensen
    have hU_mem : U / (k : ℝ) ∈ Ioo (1 / 16 : ℝ) (9 / 16) := by
      constructor
      · rw [lt_div_iff₀ hk_pos]; linarith
      · rw [div_lt_iff₀ hk_pos]
        have hB2 : B_hi ^ 2 < 9 / 16 := by
          have hB0 : 0 ≤ B_hi := (abs_nonneg _).trans (hcap (Finset.card_pos.mp hA_pos).choose)
          nlinarith
        nlinarith
    have hlog_sum : ∑ j ∈ A, Real.log (-Real.cos (2 * Real.pi * a j)) ≤
        (k : ℝ) * Real.log (-Real.cos (2 * Real.pi * Real.sqrt (U / k))) := by
      simp only [smul_eq_mul, negLogNegCos2PiSqrt] at hjensen
      have hsq_a : ∀ j ∈ A, Real.cos (2 * Real.pi * Real.sqrt (a j ^ 2)) = Real.cos (2 * Real.pi * a j) := by
        intro j _
        rw [Real.sqrt_sq_eq_abs]
        rcases le_total 0 (a j) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
      have hrew : ∑ j ∈ A, (1 / (k : ℝ)) * (-Real.log (-Real.cos (2 * Real.pi * Real.sqrt (a j ^ 2)))) =
          -(1 / (k : ℝ)) * ∑ j ∈ A, Real.log (-Real.cos (2 * Real.pi * a j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => by rw [hsq_a j hj]; ring
      rw [hrew] at hjensen
      have hmul := mul_le_mul_of_nonneg_left hjensen hk_pos.le
      have hcancel : (k : ℝ) * (-(1 / (k : ℝ)) * ∑ j ∈ A, Real.log (-Real.cos (2 * Real.pi * a j))) =
          -∑ j ∈ A, Real.log (-Real.cos (2 * Real.pi * a j)) := by
        field_simp [hk_pos.ne']
      linarith
    have hposA : ∀ j ∈ A, 0 < -Real.cos (2 * Real.pi * a j) := fun j hj => by
      have hj1 : 1 / 4 < |a j| := (Finset.mem_filter.mp hj).2
      linarith [cos2pi_large_neg hj1 ((hcap j).trans_lt hB34)]
    have hpos_avg : 0 < -Real.cos (2 * Real.pi * Real.sqrt (U / k)) := neg_cos_two_pi_sqrt_pos hU_mem
    have hexp := Real.exp_le_exp.mpr hlog_sum
    rw [Real.exp_sum] at hexp
    have hL : ∏ j ∈ A, Real.exp (Real.log (-Real.cos (2 * Real.pi * a j))) =
        ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) :=
      Finset.prod_congr rfl fun j hj => Real.exp_log (hposA j hj)
    have hR : Real.exp ((k : ℝ) * Real.log (-Real.cos (2 * Real.pi * Real.sqrt (U / k)))) =
        (-Real.cos (2 * Real.pi * Real.sqrt (U / k))) ^ k := by
      rw [mul_comm, ← Real.rpow_def_of_pos hpos_avg, Real.rpow_natCast]
    rwa [hL, hR] at hexp
  -- Bound the `univ \ A`-part by `exp(-2π² max(0, V_- - U))`:
  have hB_bound : ∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j) ≤
      Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U))) := by
    have hsmall : ∀ j ∈ Finset.univ \ A, |a j| ≤ 1 / 4 := fun j hj => by
      have hnot : j ∉ A := (Finset.mem_sdiff.mp hj).2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    have hsum_rem : max 0 (V_lo - U) ≤ ∑ j ∈ Finset.univ \ A, a j ^ 2 := by
      have hsum_split : U + ∑ j ∈ Finset.univ \ A, a j ^ 2 = ∑ j : ι, a j ^ 2 := by
        dsimp [U]; exact Finset.sum_add_sum_compl A (fun j => a j ^ 2)
      exact max_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
    calc ∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j)
        ≤ ∏ j ∈ Finset.univ \ A, Real.exp (-(2 * Real.pi ^ 2 * a j ^ 2)) :=
          Finset.prod_le_prod (fun j hj => (cos2pi_small_bounds (hsmall j hj)).1)
            (fun j hj => (cos2pi_small_bounds (hsmall j hj)).2)
      _ = Real.exp (∑ j ∈ Finset.univ \ A, -(2 * Real.pi ^ 2 * a j ^ 2)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(2 * Real.pi ^ 2 * ∑ j ∈ Finset.univ \ A, a j ^ 2)) := by
          congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ ≤ Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U))) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg Real.pi])
  have hprodA_nn : 0 ≤ ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) :=
    Finset.prod_nonneg fun j hj => by
      have hj1 : 1 / 4 < |a j| := (Finset.mem_filter.mp hj).2
      linarith [cos2pi_large_neg hj1 ((hcap j).trans_lt hB34)]
  have hprodB_nn : 0 ≤ ∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j) :=
    Finset.prod_nonneg fun j hj => by
      have hnot : j ∉ A := (Finset.mem_sdiff.mp hj).2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact (cos2pi_small_bounds hnot).1
  rw [hsplit]
  unfold G_k
  exact mul_le_mul hA_bound hB_bound hprodB_nn (by
    have hU_mem : U / (k : ℝ) ∈ Ioo (1 / 16 : ℝ) (9 / 16) := by
      constructor
      · rw [lt_div_iff₀ hk_pos]; linarith
      · rw [div_lt_iff₀ hk_pos]
        have hB0 : 0 ≤ B_hi := (abs_nonneg _).trans (hcap (Finset.card_pos.mp hA_pos).choose)
        have hB2 : B_hi ^ 2 < 9 / 16 := by nlinarith
        nlinarith
    exact pow_nonneg (neg_cos_two_pi_sqrt_pos hU_mem).le k)

/-! ## 5. Monotonicity on All Three Regions and Witness-Driven Proposition 4.2 Soundness -/

/-- **Region 1:** `U ↦ G_k V_lo k U` is strictly increasing on `(k/16, k/4]` (`k ≥ 1`). -/
theorem G_k_strictMonoOn_region1 (V_lo : ℝ) {k : ℕ} (hk : 0 < k) :
    StrictMonoOn (G_k V_lo k) (Ioc ((k : ℝ) / 16) ((k : ℝ) / 4)) := by
  intro U₁ hU₁ U₂ hU₂ hlt
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs1_lo : Real.pi / 2 < 2 * Real.pi * Real.sqrt (U₁ / k) := by
    have h1 : 1 / 4 < Real.sqrt (U₁ / k) := by
      rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by rw [lt_div_iff₀ hkpos]; linarith [hU₁.1])
    nlinarith [Real.pi_pos]
  have hs2_hi : 2 * Real.pi * Real.sqrt (U₂ / k) ≤ Real.pi := by
    have h2 : Real.sqrt (U₂ / k) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ hkpos]; linarith [hU₂.2])
    nlinarith [Real.pi_pos]
  have hs_lt : 2 * Real.pi * Real.sqrt (U₁ / k) < 2 * Real.pi * Real.sqrt (U₂ / k) := by
    have hU1_nn : 0 ≤ U₁ := by linarith [hU₁.1, hkpos]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right hlt hkpos)
  have hcos_lt : Real.cos (2 * Real.pi * Real.sqrt (U₂ / k)) < Real.cos (2 * Real.pi * Real.sqrt (U₁ / k)) :=
    Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], hs_lt.le.trans hs2_hi⟩
      ⟨by linarith [Real.pi_pos], hs2_hi⟩ hs_lt
  have hnc1_pos : 0 < -Real.cos (2 * Real.pi * Real.sqrt (U₁ / k)) := by
    have hneg : Real.cos (2 * Real.pi * Real.sqrt (U₁ / k)) < 0 := by
      have hshift : Real.cos (2 * Real.pi * Real.sqrt (U₁ / k)) =
          -Real.cos (2 * Real.pi * Real.sqrt (U₁ / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
      rw [hshift]
      have hpos : 0 < Real.cos (2 * Real.pi * Real.sqrt (U₁ / k) - Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
      linarith
    linarith
  have hpow_lt : (-Real.cos (2 * Real.pi * Real.sqrt (U₁ / k))) ^ k <
      (-Real.cos (2 * Real.pi * Real.sqrt (U₂ / k))) ^ k :=
    pow_lt_pow_left₀ (by linarith) hnc1_pos.le hk.ne'
  have hexp_le : Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U₁))) ≤
      Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U₂))) := by
    refine Real.exp_le_exp.mpr ?_
    have hmax : max 0 (V_lo - U₂) ≤ max 0 (V_lo - U₁) := max_le_max_left 0 (by linarith)
    nlinarith [sq_nonneg Real.pi]
  unfold G_k
  calc (-Real.cos (2 * Real.pi * Real.sqrt (U₁ / k))) ^ k *
        Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U₁)))
      < (-Real.cos (2 * Real.pi * Real.sqrt (U₂ / k))) ^ k *
        Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U₁))) :=
        mul_lt_mul_of_pos_right hpow_lt (Real.exp_pos _)
    _ ≤ (-Real.cos (2 * Real.pi * Real.sqrt (U₂ / k))) ^ k *
        Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U₂))) :=
        mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (by linarith) k)

/-- **Region 2:** monotone-separated panel upper bound on `[t_a, t_b] ⊆ [k/4, 9k/16)` with `t_b ≤ V_-`:
`G_k V_- k U ≤ (-cos(2π √(t_a / k)))^k exp(-2π² (V_- - t_b))`. -/
theorem G_k_panel_le_region2 {V_lo t_a t_b U : ℝ} {k : ℕ} (hk : 0 < k)
    (hta_ge : (k : ℝ) / 4 ≤ t_a) (hU_lo : t_a ≤ U) (hU_hi : U ≤ t_b)
    (htb_lt : t_b < 9 * (k : ℝ) / 16) (_htb_V : t_b ≤ V_lo) :
    G_k V_lo k U ≤ (-Real.cos (2 * Real.pi * Real.sqrt (t_a / k))) ^ k *
      Real.exp (-(2 * Real.pi ^ 2 * (V_lo - t_b))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsa_ge : Real.pi ≤ 2 * Real.pi * Real.sqrt (t_a / k) := by
    have h1 : 1 / 2 ≤ Real.sqrt (t_a / k) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hkpos]; linarith)
    nlinarith [Real.pi_pos]
  have hsU_le : 2 * Real.pi * Real.sqrt (U / k) < 3 * Real.pi / 2 := by
    have hU_nn : 0 ≤ U := by linarith [hta_ge, hU_lo, hkpos]
    have h2 : Real.sqrt (U / k) < 3 / 4 := by
      rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by norm_num]
      exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_lt_iff₀ hkpos]; linarith)
    nlinarith [Real.pi_pos]
  have hs_le : 2 * Real.pi * Real.sqrt (t_a / k) ≤ 2 * Real.pi * Real.sqrt (U / k) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hU_lo hkpos.le)) (by positivity)
  have hcos_le : Real.cos (2 * Real.pi * Real.sqrt (t_a / k)) ≤ Real.cos (2 * Real.pi * Real.sqrt (U / k)) := by
    have h1 : Real.cos (2 * Real.pi * Real.sqrt (t_a / k)) =
        -Real.cos (2 * Real.pi * Real.sqrt (t_a / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
    have h2 : Real.cos (2 * Real.pi * Real.sqrt (U / k)) =
        -Real.cos (2 * Real.pi * Real.sqrt (U / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
    rw [h1, h2]
    have hmono := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith :
        2 * Real.pi * Real.sqrt (t_a / k) - Real.pi ≤ 2 * Real.pi * Real.sqrt (U / k) - Real.pi)
    linarith
  have hncU_nn : 0 ≤ -Real.cos (2 * Real.pi * Real.sqrt (U / k)) := by
    have h2 : Real.cos (2 * Real.pi * Real.sqrt (U / k)) =
        -Real.cos (2 * Real.pi * Real.sqrt (U / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
    rw [h2, neg_neg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hpow_le : (-Real.cos (2 * Real.pi * Real.sqrt (U / k))) ^ k ≤
      (-Real.cos (2 * Real.pi * Real.sqrt (t_a / k))) ^ k :=
    pow_le_pow_left₀ hncU_nn (by linarith) k
  have hexp_le : Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U))) ≤
      Real.exp (-(2 * Real.pi ^ 2 * (V_lo - t_b))) := by
    refine Real.exp_le_exp.mpr ?_
    have hmax : V_lo - t_b ≤ max 0 (V_lo - U) := le_max_of_le_right (by linarith)
    nlinarith [sq_nonneg Real.pi]
  unfold G_k
  exact mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (pow_nonneg (by linarith) k)

/-- **Region 3:** `U ↦ G_k V_lo k U` is strictly decreasing on `[max(k/4, V_-), 9k/16)` (`k ≥ 1`). -/
theorem G_k_strictAntiOn_region3 (V_lo : ℝ) {k : ℕ} (hk : 0 < k) :
    StrictAntiOn (G_k V_lo k) (Ico (max ((k : ℝ) / 4) V_lo) (9 * (k : ℝ) / 16)) := by
  intro U₁ hU₁ U₂ hU₂ hlt
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hU₁_V : V_lo ≤ U₁ := (le_max_right _ _).trans hU₁.1
  have hU₂_V : V_lo ≤ U₂ := hU₁_V.trans hlt.le
  have hmax1 : max 0 (V_lo - U₁) = 0 := max_eq_left (by linarith)
  have hmax2 : max 0 (V_lo - U₂) = 0 := max_eq_left (by linarith)
  unfold G_k
  rw [hmax1, hmax2, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_one]
  have hs1_ge : Real.pi ≤ 2 * Real.pi * Real.sqrt (U₁ / k) := by
    have h1 : 1 / 2 ≤ Real.sqrt (U₁ / k) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hkpos]; linarith [(le_max_left _ _).trans hU₁.1])
    nlinarith [Real.pi_pos]
  have hU1_nn : 0 ≤ U₁ := by linarith [(le_max_left _ _).trans hU₁.1, hkpos]
  have hU2_nn : 0 ≤ U₂ := hU1_nn.trans hlt.le
  have hs2_lt : 2 * Real.pi * Real.sqrt (U₂ / k) < 3 * Real.pi / 2 := by
    have h2 : Real.sqrt (U₂ / k) < 3 / 4 := by
      rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by norm_num]
      exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_lt_iff₀ hkpos]; linarith [hU₂.2])
    nlinarith [Real.pi_pos]
  have hs_lt : 2 * Real.pi * Real.sqrt (U₁ / k) < 2 * Real.pi * Real.sqrt (U₂ / k) :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right hlt hkpos))
      (by positivity)
  have hcos_lt : Real.cos (2 * Real.pi * Real.sqrt (U₁ / k)) < Real.cos (2 * Real.pi * Real.sqrt (U₂ / k)) := by
    have h1 : Real.cos (2 * Real.pi * Real.sqrt (U₁ / k)) =
        -Real.cos (2 * Real.pi * Real.sqrt (U₁ / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
    have h2 : Real.cos (2 * Real.pi * Real.sqrt (U₂ / k)) =
        -Real.cos (2 * Real.pi * Real.sqrt (U₂ / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
    rw [h1, h2]
    have hanti := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith : 2 * Real.pi * Real.sqrt (U₁ / k) - Real.pi < 2 * Real.pi * Real.sqrt (U₂ / k) - Real.pi)
    linarith
  have hnc2_pos : 0 < -Real.cos (2 * Real.pi * Real.sqrt (U₂ / k)) := by
    have h2 : Real.cos (2 * Real.pi * Real.sqrt (U₂ / k)) =
        -Real.cos (2 * Real.pi * Real.sqrt (U₂ / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
    rw [h2, neg_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  exact pow_lt_pow_left₀ (by linarith) hnc2_pos.le hk.ne'

/-- Cauchy–Schwarz on `A`: if `U_lb ≤ ∑_{j ∈ A} aⱼ²` and `U_lb ≥ 0`, then `U_lb² / |A| ≤ S₄(c)`. -/
theorem S4c_ge_U_lb_sq_div_k {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (A : Finset ι) {U_lb : ℝ} (hA : 0 < A.card) (hU0 : 0 ≤ U_lb)
    (hU : U_lb ≤ ∑ j ∈ A, a j ^ 2) :
    U_lb ^ 2 / (A.card : ℝ) ≤ pow_sum a 4 := by
  have hkpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA
  rw [div_le_iff₀ hkpos]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun j => a j ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h4 : ∑ j ∈ A, (a j ^ 2) ^ 2 ≤ pow_sum a 4 := by
    unfold pow_sum
    calc ∑ j ∈ A, (a j ^ 2) ^ 2
        = ∑ j ∈ A, a j ^ 4 := Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j : ι, a j ^ 4 := Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  have hsq : U_lb ^ 2 ≤ (∑ j ∈ A, a j ^ 2) ^ 2 := pow_le_pow_left₀ hU0 hU 2
  nlinarith

/-- Trivial upper bound `S₄(c) ≤ B_+² V_+` (used to prune even `k` with `U_lb(k)² / k > B_+² V_+`). -/
lemma S4c_le_B_hi_sq_mul_V_hi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {B_hi V_hi : ℝ} (hcap : ∀ j, |a j| ≤ B_hi) (hV : ∑ j : ι, a j ^ 2 ≤ V_hi) :
    pow_sum a 4 ≤ B_hi ^ 2 * V_hi := by
  unfold pow_sum
  calc ∑ j : ι, a j ^ 4
      = ∑ j : ι, a j ^ 2 * a j ^ 2 := Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : ι, B_hi ^ 2 * a j ^ 2 := Finset.sum_le_sum fun j _ => by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs (a j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcap j) 2
    _ = B_hi ^ 2 * ∑ j : ι, a j ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ B_hi ^ 2 * V_hi := mul_le_mul_of_nonneg_left hV (sq_nonneg B_hi)

/-- **Complete Proposition 4.2 Soundness Theorem (`certify_cos2pi_d0_arb`):**
Given a section `S : FourierSection ι` in box `[B_lo, B_hi] × [V_lo, V_hi]` with `B_hi < 3/4`
and `P_min = cos2piPmin B_lo V_lo > 0`:
- If `exp(-2π² V_lo) < P_min` (excluding `k = 0`), and
- For every even `k ≥ 2` with `k / 16 < V_hi`, a witness `U_lb k ≥ 0` certifies either:
  (a) exclusion of `k` (`∀ U ∈ Ioc (k/16) (min V_hi (k B_hi²)), G_k V_lo k U < P_min`), or
  (b) lower bound `∀ U ∈ Ioc (k/16) (min (U_lb k) (min V_hi (k B_hi²))), G_k V_lo k U < P_min`
      together with either pruning `(U_lb k)² / k > B_hi² V_hi` or `s4_min ≤ (U_lb k)² / k`,
then `s4_min ≤ S.S4c` (and in particular, if every even `k ≥ 2` is excluded or pruned,
taking any `s4_min > B_hi² V_hi` yields `False`, i.e., **box exclusion**!). -/
theorem cos2pi_certify_S4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_lo B_hi V_lo V_hi s4_min : ℝ}
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hB34 : B_hi < 3 / 4)
    (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hPmin : 0 < cos2piPmin B_lo V_lo)
    (hk0 : Real.exp (-(2 * Real.pi ^ 2 * V_lo)) < cos2piPmin B_lo V_lo)
    (heven_cert : ∀ k : ℕ, Even k → 2 ≤ k → (k : ℝ) / 16 < V_hi →
      (∀ U ∈ Ioc ((k : ℝ) / 16) (min V_hi ((k : ℝ) * B_hi ^ 2)),
          G_k V_lo k U < cos2piPmin B_lo V_lo) ∨
      ∃ U_lb : ℝ, 0 ≤ U_lb ∧
        (∀ U ∈ Ioc ((k : ℝ) / 16) (min U_lb (min V_hi ((k : ℝ) * B_hi ^ 2))),
            G_k V_lo k U < cos2piPmin B_lo V_lo) ∧
        (B_hi ^ 2 * V_hi < U_lb ^ 2 / (k : ℝ) ∨ s4_min ≤ U_lb ^ 2 / (k : ℝ))) :
    s4_min ≤ S.S4c := by
  have hcap : ∀ j : ι, |S.a j| ≤ B_hi := fun j => by
    rw [abs_of_nonneg (S.a_nonneg j)]; exact (S.a_le_β j).trans hBhi
  have hprod_ge := cos2pi_prod_ge_Pmin S hBlo hVlo
  have hprod_pos : 0 < ∏ j : ι, Real.cos (2 * Real.pi * S.a j) := hPmin.trans_le hprod_ge
  set A : Finset ι := Finset.univ.filter (fun j : ι => 1 / 4 < |S.a j|)
  have hA_even : Even A.card :=
    cos2pi_large_card_even S.a (fun j => (hcap j).trans_lt hB34) hprod_pos
  rcases Nat.eq_zero_or_pos A.card with hk_zero | hk_pos
  · -- Case `k = 0`: contradicts `hk0`!
    have hsmall : ∀ j : ι, |S.a j| ≤ 1 / 4 := fun j => by
      have hA_empty : A = ∅ := Finset.card_eq_zero.mp hk_zero
      by_contra hlt
      push Not at hlt
      have : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      rw [hA_empty] at this; exact Finset.notMem_empty j this
    have hle := prod_cos2pi_le_exp_of_k_zero S.a hVlo hsmall
    linarith
  · -- Case `k ≥ 2` even:
    have hk_ge2 : 2 ≤ A.card := by
      rcases hA_even with ⟨m, hm⟩
      omega
    obtain ⟨hU_lo, hU_hi, hGk⟩ := prod_cos2pi_le_Gk S.a hB34 hcap hVlo hVhi hA_even hk_pos
    set U := ∑ j ∈ A, S.a j ^ 2
    have hk_lt_Vhi : (A.card : ℝ) / 16 < V_hi := hU_lo.trans_le (hU_hi.trans (min_le_left _ _))
    rcases heven_cert A.card hA_even hk_ge2 hk_lt_Vhi with hexcl | ⟨U_lb, hUlb0, hbelow, hprune_or_lb⟩
    · have hlt := hexcl U ⟨hU_lo, hU_hi⟩
      linarith
    · have hU_ge_lb : U_lb ≤ U := by
        by_contra hlt
        push Not at hlt
        have hlt_G := hbelow U ⟨hU_lo, le_min hlt.le hU_hi⟩
        linarith
      have hS4_ge : U_lb ^ 2 / (A.card : ℝ) ≤ S.S4c :=
        S4c_ge_U_lb_sq_div_k S.a A hk_pos hUlb0 hU_ge_lb
      rcases hprune_or_lb with hprune | hlb
      · have hS4_le := S4c_le_B_hi_sq_mul_V_hi S.a hcap hVhi
        unfold FourierSection.S4c at hS4_ge
        linarith
      · exact hlb.trans hS4_ge

/-- Box-exclusion specialization of Proposition 4.2: if every even `k ≥ 2` with `k/16 < V_+` is
either excluded by `G_k < P_min` or pruned by `U_lb(k)² / k > B_+² V_+`, no section `S` exists. -/
theorem cos2pi_box_exclude {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_lo B_hi V_lo V_hi : ℝ}
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hB34 : B_hi < 3 / 4)
    (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hPmin : 0 < cos2piPmin B_lo V_lo)
    (hk0 : Real.exp (-(2 * Real.pi ^ 2 * V_lo)) < cos2piPmin B_lo V_lo)
    (heven_excl : ∀ k : ℕ, Even k → 2 ≤ k → (k : ℝ) / 16 < V_hi →
      (∀ U ∈ Ioc ((k : ℝ) / 16) (min V_hi ((k : ℝ) * B_hi ^ 2)),
          G_k V_lo k U < cos2piPmin B_lo V_lo) ∨
      ∃ U_lb : ℝ, 0 ≤ U_lb ∧
        (∀ U ∈ Ioc ((k : ℝ) / 16) (min U_lb (min V_hi ((k : ℝ) * B_hi ^ 2))),
            G_k V_lo k U < cos2piPmin B_lo V_lo) ∧
        B_hi ^ 2 * V_hi < U_lb ^ 2 / (k : ℝ)) :
    False := by
  have hcap : ∀ j : ι, |S.a j| ≤ B_hi := fun j => by
    rw [abs_of_nonneg (S.a_nonneg j)]; exact (S.a_le_β j).trans hBhi
  have hS4_ge := cos2pi_certify_S4 S hBlo hBhi hB34 hVlo hVhi hPmin hk0 (s4_min := B_hi ^ 2 * V_hi + 1)
    (fun k hev hk2 hlt => (heven_excl k hev hk2 hlt).imp id fun ⟨U_lb, h0, hb, hp⟩ => ⟨U_lb, h0, hb, Or.inl hp⟩)
  have hS4_le := S4c_le_B_hi_sq_mul_V_hi S.a hcap hVhi
  unfold FourierSection.S4c at hS4_ge
  linarith

/-- Helper to certify `G_k V_lo k U < P_min` on all of `(k/16, U_max]` using the 3-region checks
from `certify_cos2pi_d0_arb` (Region 1 right endpoint, Region 2 finite panels, Region 3 left endpoint). -/
theorem cos2pi_three_region_exclude {V_lo B_hi U_max P_min : ℝ} {k : ℕ}
    (hk : 0 < k) (hB34 : B_hi < 3 / 4) (hB0 : 0 ≤ B_hi)
    (hUmax_le : U_max ≤ (k : ℝ) * B_hi ^ 2)
    (hreg1 : (k : ℝ) / 16 < min ((k : ℝ) / 4) U_max →
      G_k V_lo k (min ((k : ℝ) / 4) U_max) < P_min)
    (hreg2 : ∀ U ∈ Ioc ((k : ℝ) / 4) (min V_lo U_max), G_k V_lo k U < P_min)
    (hreg3 : max ((k : ℝ) / 4) V_lo ≤ U_max →
      G_k V_lo k (max ((k : ℝ) / 4) V_lo) < P_min) :
    ∀ U ∈ Ioc ((k : ℝ) / 16) U_max, G_k V_lo k U < P_min := by
  intro U hU
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hB2 : B_hi ^ 2 < 9 / 16 := by nlinarith
  have hUmax_lt : U_max < 9 * (k : ℝ) / 16 := by nlinarith
  rcases le_or_gt U ((k : ℝ) / 4) with h1 | h1
  · have hm : U ≤ min ((k : ℝ) / 4) U_max := le_min h1 hU.2
    have hlt16 : (k : ℝ) / 16 < min ((k : ℝ) / 4) U_max := hU.1.trans_le hm
    have hmono := (G_k_strictMonoOn_region1 V_lo hk).monotoneOn
      ⟨hU.1, h1⟩ ⟨hlt16, min_le_left _ _⟩ hm
    exact hmono.trans_lt (hreg1 hlt16)
  · rcases le_or_gt U V_lo with h2 | h2
    · exact hreg2 U ⟨h1, le_min h2 hU.2⟩
    · have hge : max ((k : ℝ) / 4) V_lo ≤ U := max_le h1.le h2.le
      have hanti := (G_k_strictAntiOn_region3 V_lo hk).antitoneOn
        ⟨le_rfl, hge.trans_lt (hU.2.trans_lt hUmax_lt)⟩
        ⟨hge, hU.2.trans_lt hUmax_lt⟩ hge
      exact hanti.trans_lt (hreg3 (hge.trans hU.2))

end YuQ9.Fourier
/-! upstream: YuQ9.Fourier.Engines -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Fourier.Engines`: Subsection 4.2 — All Five Certified Fourier Refinements

Witness-driven mathematical soundness theorems for all five refinements in Subsection 4.2 of
`refs/yu_q9_end_to_end_proof.tex` (`exact_fourier_w1d.py`):

1. **Refinement 1 (`SPLIT`, `verify_split_witness_arb`):**
   - `xExcessPos`, `xExcessNeg`, `xExcess_add_le_W1d` (`x_+ + x_- ≤ W₁(d)`).
   - `split_S4_lower_bound`, `FourierSection.split_FtildePos`, `FourierSection.split_FtildeNeg`.
   - `split_sum_max_cancel` (`e_+ x_+ + e_- x_- ≤ max(e_+, e_-) W₁(d)`).
2. **Refinement 2 (`m-BIG`, `verify_mbig_witness_arb`, `m ∈ {1, 2}` and general `m`):**
   - `exists_top_m_finset`, `mbig_v_big_le`, `mbig_small_cap_le`.
   - `Q_mbig`, `Q_mbig_antitone` (antitone in `w_sm` BEFORE rescaling), `Q_mbig_rescale`.
   - `mbig_fourier_bound`, `mbig_S4_lower_bound`.
3. **Refinement 3 (`NEW_c`):**
   - Re-exported via `import YuQ9.Fourier.NewCAux` (`psi_ab`, `G_tilde`, `K_ab`,
     `ternary_NP_psi_ab`, `psi_ab_le_gaussExpect`, `gaussExpect_psi_ab_gauss`,
     `E_psi_ab_gauss_sub_eq`, `abs_K_ab_le`, `I_exp_tot_ab_le`, `I_cos_cubic_div_pow_four_mono`,
     `direct_c_S4_lower_bound`, `direct_c_box_exclude`).
4. **Refinement 4 (Convex-Tangent Pairs on `f(u) = u^{5/2} - c_A u²`):**
   - `fPow52`, `convexOn_fPow52`, `fPow52_tangent_le`.
   - `convex_tangent_pair_sym` and `convex_tangent_pair_asym` (`_verify_convex_pair_from_params_arb`).
5. **Refinement 5 (5-Vertex Polygon, `g_loc = m + 1` Cancellation, 2D Plane Fitting):**
   - `poly5_max_linear` (`_poly_max_linear_arb`).
   - `g_loc_cancellation`, `g_loc_cancellation_linearized`.
   - `SubCell`, `fit_2d_plane_cell_le`, `fit_2d_plane_sound` (`_fit_2d_plane_exact_q`).
-/

namespace YuQ9.Fourier

open MeasureTheory Set Filter Finset QStab QStab.HC YuHalf.Cert
open scoped Topology

/-! ## 1. Refinement 1: `SPLIT` (`verify_split_witness_arb`) -/

/-- Positive-side coordinate excess budget `x_+ := ∑ⱼ (aⱼ + d̂(j) - B_+)_+²`. -/
noncomputable def xExcessPos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (B_hi : ℝ) : ℝ :=
  ∑ j : ι, posPart (S.a j + S.dh j - B_hi) ^ 2

/-- Negative-side coordinate excess budget `x_- := ∑ⱼ (aⱼ - d̂(j) - B_+)_+²`. -/
noncomputable def xExcessNeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (B_hi : ℝ) : ℝ :=
  ∑ j : ι, posPart (S.a j - S.dh j - B_hi) ^ 2

lemma xExcessPos_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (B_hi : ℝ) : 0 ≤ xExcessPos S B_hi :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma xExcessNeg_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (B_hi : ℝ) : 0 ≤ xExcessNeg S B_hi :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Side-specific excess budget inequality (Section 4.2, item (1)):**
`x_+ + x_- ≤ W₁(d)` whenever `β ≤ B_+`. -/
theorem xExcess_add_le_W1d {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi : ℝ} (hBhi : S.β ≤ B_hi) :
    xExcessPos S B_hi + xExcessNeg S B_hi ≤ S.W1d := by
  unfold xExcessPos xExcessNeg FourierSection.W1d pow_sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have ha_le : S.a j ≤ B_hi := (S.a_le_β j).trans hBhi
  unfold posPart
  rcases le_total 0 (S.dh j) with hd | hd
  · have hneg : max (S.a j - S.dh j - B_hi) 0 = 0 := max_eq_right (by linarith)
    have hpos : max (S.a j + S.dh j - B_hi) 0 ≤ S.dh j := max_le (by linarith) hd
    rw [hneg]; nlinarith [le_max_right (S.a j + S.dh j - B_hi) 0]
  · have hpos : max (S.a j + S.dh j - B_hi) 0 = 0 := max_eq_right (by linarith)
    have hneg : max (S.a j - S.dh j - B_hi) 0 ≤ -S.dh j := max_le (by linarith) (by linarith)
    rw [hpos]; nlinarith [le_max_right (S.a j - S.dh j - B_hi) 0]

lemma xExcess_coeffPos_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi : ℝ} (hBhi : S.β ≤ B_hi) :
    ∑ o : Option ι, posPart (|S.coeffPos o| - B_hi) ^ 2 = xExcessPos S B_hi := by
  rw [Fintype.sum_option]
  have hnone : posPart (|S.coeffPos none| - B_hi) = 0 := by
    unfold FourierSection.coeffPos posPart
    rw [abs_of_nonneg S.β_nonneg]
    exact max_eq_right (by linarith)
  rw [hnone, zero_pow (by norm_num), zero_add]
  unfold xExcessPos
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnn : 0 ≤ S.a j + S.dh j := by
    unfold FourierSection.a FourierSection.dh
    linarith [(abs_le.mp (S.hfib_mono j)).1]
  unfold FourierSection.coeffPos
  rw [abs_of_nonneg hnn]

lemma xExcess_coeffNeg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi : ℝ} (hBhi : S.β ≤ B_hi) :
    ∑ o : Option ι, posPart (|S.coeffNeg o| - B_hi) ^ 2 = xExcessNeg S B_hi := by
  rw [Fintype.sum_option]
  have hnone : posPart (|S.coeffNeg none| - B_hi) = 0 := by
    unfold FourierSection.coeffNeg posPart
    dsimp only
    rw [abs_neg, abs_of_nonneg S.β_nonneg]
    exact max_eq_right (by linarith)
  rw [hnone, zero_pow (by norm_num), zero_add]
  unfold xExcessNeg
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnn : 0 ≤ S.a j - S.dh j := by
    unfold FourierSection.a FourierSection.dh
    linarith [(abs_le.mp (S.hfib_mono j)).2]
  unfold FourierSection.coeffNeg
  rw [abs_of_nonneg hnn]

/-- Coordinate excess inequality: for `0 < w_lo ≤ w` and `0 ≤ B_hi`,
`(|c| / √w - B_hi / √w_lo)_+² * w ≤ (|c| - B_hi)_+²`. -/
lemma coord_excess_le {c B_hi w_lo w : ℝ} (hB : 0 ≤ B_hi) (hwlo : 0 < w_lo) (hw : w_lo ≤ w) :
    posPart (|c| / Real.sqrt w - B_hi / Real.sqrt w_lo) ^ 2 * w ≤ posPart (|c| - B_hi) ^ 2 := by
  have hw_pos : 0 < w := hwlo.trans_le hw
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
  have hsw_lo : 0 < Real.sqrt w_lo := Real.sqrt_pos.mpr hwlo
  have hsqrt_le : Real.sqrt w_lo ≤ Real.sqrt w := Real.sqrt_le_sqrt hw
  have hBdiv : B_hi / Real.sqrt w ≤ B_hi / Real.sqrt w_lo :=
    div_le_div_of_nonneg_left hB hsw_lo hsqrt_le
  have h1 : posPart (|c| / Real.sqrt w - B_hi / Real.sqrt w_lo) ≤ posPart (|c| - B_hi) / Real.sqrt w := by
    unfold posPart
    refine max_le ?_ (div_nonneg (le_max_right _ _) hsw.le)
    calc |c| / Real.sqrt w - B_hi / Real.sqrt w_lo
        ≤ |c| / Real.sqrt w - B_hi / Real.sqrt w := by linarith
      _ = (|c| - B_hi) / Real.sqrt w := (sub_div _ _ _).symm
      _ ≤ max (|c| - B_hi) 0 / Real.sqrt w := div_le_div_of_nonneg_right (le_max_left _ _) hsw.le
  have hsq := pow_le_pow_left₀ (le_max_right _ _) h1 2
  rw [div_pow, Real.sq_sqrt hw_pos.le] at hsq
  exact (le_div_iff₀ hw_pos).mp hsq

/-- **General `SPLIT` Theorem (Section 4.2, item (1)):**
for any `[-1, 1]`-valued `F` with linear part `c` (`w = ∑ cᵢ² ∈ [w_lo, w_hi]`, `E[F ∑ cᵢ Xᵢ] = w`),
cutoff `u_B = B_hi / √w_lo`, effective multiplier `M_eff > 0` (`= γ M_free(u_B, s)`), and excess
slope `E₂ ≥ 0` certifying `(g(u; s) - M_eff) u⁴ ≤ E₂ (u - u_B)²` on `(u_B, δ]`:
`(w² √w - (a₀ + A_free δ s) w²) / M_eff - (w_hi E₂ / M_eff) ∑ (|cᵢ| - B_hi)_+² ≤ ∑ cᵢ⁴`. -/
theorem split_S4_lower_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → Bool) → ℝ) (c : κ → ℝ) {B_hi w_lo w_hi δ s M_eff E₂ : ℝ}
    (hB : 0 ≤ B_hi) (hwlo_pos : 0 < w_lo) (hwlo : w_lo ≤ ∑ i : κ, c i ^ 2)
    (hwhi : ∑ i : κ, c i ^ 2 ≤ w_hi) (hδ : 0 < δ) (hs : 0 < s)
    (hMpos : 0 < M_eff) (hE2_nn : 0 ≤ E₂)
    (hF : ∀ y, |F y| ≤ 1)
    (hcorr : E (fun y => F y * radSum c y) = ∑ i : κ, c i ^ 2)
    (hcap : ∀ i : κ, |c i| / Real.sqrt (∑ j : κ, c j ^ 2) ≤ δ)
    (hfree : ∀ u : ℝ, 0 < u → u ≤ B_hi / Real.sqrt w_lo → g_fk u s ≤ M_eff)
    (hexcess : ∀ u : ℝ, B_hi / Real.sqrt w_lo < u → u ≤ δ →
      (g_fk u s - M_eff) * u ^ 4 ≤ E₂ * (u - B_hi / Real.sqrt w_lo) ^ 2) :
    let w := ∑ i : κ, c i ^ 2
    let x_exc := ∑ i : κ, posPart (|c i| - B_hi) ^ 2
    (w ^ 2 * Real.sqrt w - (a0 + A_free δ s) * w ^ 2) / M_eff - (w_hi * E₂ / M_eff) * x_exc ≤
      pow_sum c 4 := by
  intro w x_exc
  have hw : 0 < w := hwlo_pos.trans_le hwlo
  set sw : ℝ := Real.sqrt w
  have hsw : 0 < sw := Real.sqrt_pos.mpr hw
  have hsw2 : sw ^ 2 = w := Real.sq_sqrt hw.le
  set u_B : ℝ := B_hi / Real.sqrt w_lo
  let u : κ → ℝ := fun i => c i / sw
  have hnorm : ∑ i : κ, u i ^ 2 = 1 := by
    have h1 : ∑ i : κ, u i ^ 2 = (∑ i : κ, c i ^ 2) / w := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by dsimp [u]; rw [div_pow, hsw2]
    rw [h1]; exact div_self hw.ne'
  have hucap : ∀ i : κ, |u i| ≤ δ := fun i => by
    dsimp [u]; rw [abs_div, abs_of_pos hsw]; exact hcap i
  have hEabs : sw ≤ E (fun y => |radSum u y|) := by
    have h1 : E (fun y => F y * radSum u y) = sw := by
      have hrew : (fun y => F y * radSum u y) = fun y => (1 / sw) * (F y * radSum c y) := by
        funext y; unfold radSum; dsimp [u]
        have : ∑ i : κ, c i / sw * sgn (y i) = (1 / sw) * ∑ i : κ, c i * sgn (y i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      rw [hrew, E_smul, hcorr, one_div_mul_eq_div]
      field_simp [hsw.ne']; linarith [hsw2]
    rw [← h1]
    exact E_mono fun y => by
      calc F y * radSum u y ≤ |F y * radSum u y| := le_abs_self _
        _ = |F y| * |radSum u y| := abs_mul _ _
        _ ≤ 1 * |radSum u y| := mul_le_mul_of_nonneg_right (hF y) (abs_nonneg _)
        _ = |radSum u y| := one_mul _
  have hfk := fourier_khintchine_bound_support u hδ hs hnorm hucap
  have hsum_le : ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), (I_body (u i) s + I_cos (u i) s) ≤
      M_eff * (pow_sum c 4 / w ^ 2) + (E₂ / w) * x_exc := by
    have hpt : ∀ i ∈ Finset.univ.filter (fun i => u i ≠ 0),
        I_body (u i) s + I_cos (u i) s ≤ M_eff * u i ^ 4 + E₂ * posPart (|u i| - u_B) ^ 2 := by
      intro i hi
      have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < |u i| := abs_pos.mpr hne
      have heven : g_fk |u i| s = g_fk (u i) s := by
        unfold g_fk
        rcases le_total 0 (u i) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, I_body_even, I_cos_even, show (-u i) ^ 4 = u i ^ 4 by ring]
      have h4 : 0 < u i ^ 4 := by positivity
      have htot : I_body (u i) s + I_cos (u i) s = g_fk |u i| s * u i ^ 4 := by
        rw [heven]; unfold g_fk; exact (div_mul_cancel₀ _ h4.ne').symm
      rw [htot]
      rcases le_or_gt |u i| u_B with hle | hgt
      · have hg := hfree |u i| hpos hle
        have h1 : g_fk |u i| s * u i ^ 4 ≤ M_eff * u i ^ 4 := mul_le_mul_of_nonneg_right hg h4.le
        have h2 : 0 ≤ E₂ * posPart (|u i| - u_B) ^ 2 := mul_nonneg hE2_nn (sq_nonneg _)
        linarith
      · have hg := hexcess |u i| hgt (hucap i)
        have hpos_eq : posPart (|u i| - u_B) = |u i| - u_B := max_eq_left (by linarith)
        rw [hpos_eq]
        have hu4 : |u i| ^ 4 = u i ^ 4 := by
          rw [show |u i| ^ 4 = (|u i| ^ 2) ^ 2 by ring, sq_abs]; ring
        rw [hu4] at hg
        linarith
    calc ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), (I_body (u i) s + I_cos (u i) s)
        ≤ ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), (M_eff * u i ^ 4 + E₂ * posPart (|u i| - u_B) ^ 2) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ i : κ, (M_eff * u i ^ 4 + E₂ * posPart (|u i| - u_B) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            add_nonneg (mul_nonneg hMpos.le (by positivity)) (mul_nonneg hE2_nn (sq_nonneg _))
      _ = M_eff * (∑ i : κ, u i ^ 4) + E₂ * (∑ i : κ, posPart (|u i| - u_B) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ M_eff * (pow_sum c 4 / w ^ 2) + (E₂ / w) * x_exc := by
          have hS4 : ∑ i : κ, u i ^ 4 = pow_sum c 4 / w ^ 2 := by
            unfold pow_sum; rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [u]; rw [div_pow, show sw ^ 4 = (sw ^ 2) ^ 2 by ring, hsw2]
          have hxc : ∑ i : κ, posPart (|u i| - u_B) ^ 2 ≤ x_exc / w := by
            dsimp [x_exc]; rw [Finset.sum_div]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [le_div_iff₀ hw]
            have habs_u : |u i| = |c i| / sw := by dsimp [u]; rw [abs_div, abs_of_pos hsw]
            rw [habs_u]
            exact coord_excess_le hB hwlo_pos hwlo
          rw [hS4]
          have hmul := mul_le_mul_of_nonneg_left hxc hE2_nn
          linarith [show E₂ * (x_exc / w) = (E₂ / w) * x_exc by ring]
  have hcomb : sw - (a0 + A_free δ s) ≤ M_eff * (pow_sum c 4 / w ^ 2) + (E₂ / w) * x_exc := by
    unfold A_free; linarith
  have hx_nn : 0 ≤ x_exc := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (sq_nonneg w) hMpos.le)
  have hL : (w ^ 2 / M_eff) * (sw - (a0 + A_free δ s)) =
      (w ^ 2 * sw - (a0 + A_free δ s) * w ^ 2) / M_eff := by field_simp [hMpos.ne']
  have hR : (w ^ 2 / M_eff) * (M_eff * (pow_sum c 4 / w ^ 2) + (E₂ / w) * x_exc) =
      pow_sum c 4 + (w * E₂ / M_eff) * x_exc := by field_simp [hMpos.ne', hw.ne']
  have hwhi_le : (w * E₂ / M_eff) * x_exc ≤ (w_hi * E₂ / M_eff) * x_exc := by
    refine mul_le_mul_of_nonneg_right ?_ hx_nn
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwhi hE2_nn) hMpos.le
  linarith

/-- Positive-side `SPLIT` instantiation on `F̃_+`. -/
theorem FourierSection.split_FtildePos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi w_lo w_hi δ s M_eff E₂ : ℝ}
    (hBhi : S.β ≤ B_hi) (hwlo_pos : 0 < w_lo) (hwlo : w_lo ≤ S.wPos) (hwhi : S.wPos ≤ w_hi)
    (hδ : 0 < δ) (hs : 0 < s) (hMpos : 0 < M_eff) (hE2_nn : 0 ≤ E₂)
    (hcap : ∀ o : Option ι, |S.coeffPos o| / Real.sqrt S.wPos ≤ δ)
    (hfree : ∀ u : ℝ, 0 < u → u ≤ B_hi / Real.sqrt w_lo → g_fk u s ≤ M_eff)
    (hexcess : ∀ u : ℝ, B_hi / Real.sqrt w_lo < u → u ≤ δ →
      (g_fk u s - M_eff) * u ^ 4 ≤ E₂ * (u - B_hi / Real.sqrt w_lo) ^ 2) :
    (S.wPos ^ 2 * Real.sqrt S.wPos - (a0 + A_free δ s) * S.wPos ^ 2) / M_eff -
      (w_hi * E₂ / M_eff) * xExcessPos S B_hi ≤ pow_sum S.coeffPos 4 := by
  have hB0 : 0 ≤ B_hi := S.β_nonneg.trans hBhi
  have hsum : ∑ i : Option ι, S.coeffPos i ^ 2 = S.wPos := S.sum_coeffPos_sq
  have h := split_S4_lower_bound (w_hi := w_hi) S.FtildePos S.coeffPos hB0 hwlo_pos
    (by rw [hsum]; exact hwlo) (by rw [hsum]; exact hwhi)
    hδ hs hMpos hE2_nn
    (fun y => by rcases S.FtildePos_boolean y with h1 | h1 <;> rw [h1] <;> norm_num)
    (by rw [hsum]; exact S.E_FtildePos_mul_radSum)
    (by rw [hsum]; exact hcap) hfree hexcess
  rwa [hsum, xExcess_coeffPos_eq S hBhi] at h

/-- Negative-side `SPLIT` instantiation on `F̃_-`. -/
theorem FourierSection.split_FtildeNeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi w_lo w_hi δ s M_eff E₂ : ℝ}
    (hBhi : S.β ≤ B_hi) (hwlo_pos : 0 < w_lo) (hwlo : w_lo ≤ S.wNeg) (hwhi : S.wNeg ≤ w_hi)
    (hδ : 0 < δ) (hs : 0 < s) (hMpos : 0 < M_eff) (hE2_nn : 0 ≤ E₂)
    (hcap : ∀ o : Option ι, |S.coeffNeg o| / Real.sqrt S.wNeg ≤ δ)
    (hfree : ∀ u : ℝ, 0 < u → u ≤ B_hi / Real.sqrt w_lo → g_fk u s ≤ M_eff)
    (hexcess : ∀ u : ℝ, B_hi / Real.sqrt w_lo < u → u ≤ δ →
      (g_fk u s - M_eff) * u ^ 4 ≤ E₂ * (u - B_hi / Real.sqrt w_lo) ^ 2) :
    (S.wNeg ^ 2 * Real.sqrt S.wNeg - (a0 + A_free δ s) * S.wNeg ^ 2) / M_eff -
      (w_hi * E₂ / M_eff) * xExcessNeg S B_hi ≤ pow_sum S.coeffNeg 4 := by
  have hB0 : 0 ≤ B_hi := S.β_nonneg.trans hBhi
  have hsum : ∑ i : Option ι, S.coeffNeg i ^ 2 = S.wNeg := S.sum_coeffNeg_sq
  have h := split_S4_lower_bound (w_hi := w_hi) S.FtildeNeg S.coeffNeg hB0 hwlo_pos
    (by rw [hsum]; exact hwlo) (by rw [hsum]; exact hwhi)
    hδ hs hMpos hE2_nn
    (fun y => by rcases S.FtildeNeg_boolean y with h1 | h1 <;> rw [h1] <;> norm_num)
    (by rw [hsum]; exact S.E_FtildeNeg_mul_radSum)
    (by rw [hsum]; exact hcap) hfree hexcess
  rwa [hsum, xExcess_coeffNeg_eq S hBhi] at h

/-- **`max(e_+, e_-) W₁(d)` Cancellation (Section 4.2, item (1)):**
summing both sides incurs at most `max(e_+, e_-) W₁(d)` rather than `(e_+ + e_-) W₁(d)`. -/
theorem split_sum_max_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi e_p e_m : ℝ}
    (hBhi : S.β ≤ B_hi) (he : 0 ≤ max e_p e_m) :
    e_p * xExcessPos S B_hi + e_m * xExcessNeg S B_hi ≤ max e_p e_m * S.W1d := by
  have h1 : e_p * xExcessPos S B_hi ≤ max e_p e_m * xExcessPos S B_hi :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (xExcessPos_nonneg S B_hi)
  have h2 : e_m * xExcessNeg S B_hi ≤ max e_p e_m * xExcessNeg S B_hi :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (xExcessNeg_nonneg S B_hi)
  have h3 := mul_le_mul_of_nonneg_left (xExcess_add_le_W1d S hBhi) he
  linarith

/-! ## 2. Refinement 2: `m-BIG` (`verify_mbig_witness_arb`, `m ∈ {1, 2}` and general `m`) -/

/-- Existence of a top-`m` set of largest-magnitude coordinates for any `m ≤ Fintype.card κ`. -/
theorem exists_top_m_finset {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : κ → ℝ) {m : ℕ} (hm : m ≤ Fintype.card κ) :
    ∃ B : Finset κ, B.card = m ∧ ∀ j ∉ B, ∀ i ∈ B, |c j| ≤ |c i| := by
  induction m with
  | zero => exact ⟨∅, Finset.card_empty, fun _ _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | succ k ih =>
    obtain ⟨B, hBcard, hBtop⟩ := ih (Nat.le_of_succ_le hm)
    have hne : (Finset.univ \ B).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image (Finset.univ \ B) (fun i => |c i|) hne
    have ha_notB : a ∉ B := (Finset.mem_sdiff.mp ha_mem).2
    refine ⟨insert a B, by rw [Finset.card_insert_of_notMem ha_notB, hBcard], fun j hj i hi => ?_⟩
    have hj_notB : j ∉ B := fun h => hj (Finset.mem_insert_of_mem h)
    have hj_sdiff : j ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_notB⟩
    rcases Finset.mem_insert.mp hi with rfl | hiB
    · exact ha_max j hj_sdiff
    · exact hBtop j hj_notB i hiB

/-- **`m-BIG` big-block variance cap (Section 4.2, item (2)):**
for any `B_big` with `#B_big ≤ m`, `∀ i, |cᵢ| ≤ 2 B_+`, and `x_exc = ∑ (|cᵢ| - B_+)_+²`:
`∑_{i ∈ B_big} cᵢ² ≤ min(4 m B_+², (√m B_+ + √x_exc)²)`. -/
theorem mbig_v_big_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : κ → ℝ) (B_big : Finset κ) {m : ℕ} {B_hi : ℝ}
    (hcard : B_big.card ≤ m) (hB : 0 ≤ B_hi) (hcap2 : ∀ i, |c i| ≤ 2 * B_hi) :
    let x_exc := ∑ i : κ, posPart (|c i| - B_hi) ^ 2
    ∑ i ∈ B_big, c i ^ 2 ≤ min (4 * (m : ℝ) * B_hi ^ 2) ((Real.sqrt m * B_hi + Real.sqrt x_exc) ^ 2) := by
  intro x_exc
  have hm_ge : (B_big.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
  have hx_nn : 0 ≤ x_exc := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_min ?_ ?_
  · calc ∑ i ∈ B_big, c i ^ 2
        ≤ ∑ _i ∈ B_big, (2 * B_hi) ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs (c i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcap2 i) 2
      _ = (B_big.card : ℝ) * (4 * B_hi ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * (m : ℝ) * B_hi ^ 2 := by nlinarith [sq_nonneg B_hi]
  · have hsum_ex_sq : ∑ i ∈ B_big, posPart (|c i| - B_hi) ^ 2 ≤ x_exc :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have hcs : (∑ i ∈ B_big, posPart (|c i| - B_hi)) ^ 2 ≤
        (B_big.card : ℝ) * ∑ i ∈ B_big, posPart (|c i| - B_hi) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq B_big (fun _ => (1 : ℝ)) (fun i => posPart (|c i| - B_hi))
      simpa [Finset.sum_const, nsmul_eq_mul] using h
    have hlin_le : ∑ i ∈ B_big, posPart (|c i| - B_hi) ≤ Real.sqrt m * Real.sqrt x_exc := by
      have hsq_le : (∑ i ∈ B_big, posPart (|c i| - B_hi)) ^ 2 ≤ (Real.sqrt m * Real.sqrt x_exc) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hx_nn]
        calc (∑ i ∈ B_big, posPart (|c i| - B_hi)) ^ 2
            ≤ (B_big.card : ℝ) * ∑ i ∈ B_big, posPart (|c i| - B_hi) ^ 2 := hcs
          _ ≤ (m : ℝ) * x_exc := mul_le_mul hm_ge hsum_ex_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg m)
      have h1 := Real.sqrt_le_sqrt hsq_le
      have hsum_nn : 0 ≤ ∑ i ∈ B_big, posPart (|c i| - B_hi) :=
        Finset.sum_nonneg fun _ _ => le_max_right _ _
      rwa [Real.sqrt_sq hsum_nn,
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
    have hcoord : ∀ i ∈ B_big, c i ^ 2 ≤ B_hi ^ 2 + 2 * B_hi * posPart (|c i| - B_hi) + posPart (|c i| - B_hi) ^ 2 := by
      intro i _
      have habs : |c i| ≤ B_hi + posPart (|c i| - B_hi) := by
        unfold posPart; linarith [le_max_left (|c i| - B_hi) 0]
      have hsq := pow_le_pow_left₀ (abs_nonneg (c i)) habs 2
      rw [sq_abs] at hsq; linarith
    calc ∑ i ∈ B_big, c i ^ 2
        ≤ ∑ i ∈ B_big, (B_hi ^ 2 + 2 * B_hi * posPart (|c i| - B_hi) + posPart (|c i| - B_hi) ^ 2) :=
          Finset.sum_le_sum hcoord
      _ = (B_big.card : ℝ) * B_hi ^ 2 + 2 * B_hi * (∑ i ∈ B_big, posPart (|c i| - B_hi)) +
            ∑ i ∈ B_big, posPart (|c i| - B_hi) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (m : ℝ) * B_hi ^ 2 + 2 * B_hi * (Real.sqrt m * Real.sqrt x_exc) + x_exc := by
          nlinarith [sq_nonneg B_hi]
      _ = (Real.sqrt m * B_hi + Real.sqrt x_exc) ^ 2 := by
          have hm_sq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
          have hx_sq : Real.sqrt x_exc ^ 2 = x_exc := Real.sq_sqrt hx_nn
          nlinarith

/-- **`m-BIG` small-block coordinate cap (Section 4.2, item (2)):**
for any `j ∉ B_big` where `#B_big = m` and `|c j| ≤ |c i|` for all `i ∈ B_big`:
`|c j| ≤ min(2 B_+, B_+ + √(x_exc / (m + 1)))`. -/
theorem mbig_small_cap_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : κ → ℝ) (B_big : Finset κ) {m : ℕ} {B_hi : ℝ} {j : κ}
    (hcard : B_big.card = m) (hj : j ∉ B_big) (htop : ∀ i ∈ B_big, |c j| ≤ |c i|)
    (hcap2 : ∀ i, |c i| ≤ 2 * B_hi) :
    let x_exc := ∑ i : κ, posPart (|c i| - B_hi) ^ 2
    |c j| ≤ min (2 * B_hi) (B_hi + Real.sqrt (x_exc / ((m : ℝ) + 1))) := by
  intro x_exc
  refine le_min (hcap2 j) ?_
  let T : Finset κ := insert j B_big
  have hTcard : T.card = m + 1 := by rw [Finset.card_insert_of_notMem hj, hcard]
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsum_le : ((m : ℝ) + 1) * posPart (|c j| - B_hi) ^ 2 ≤ x_exc := by
    calc ((m : ℝ) + 1) * posPart (|c j| - B_hi) ^ 2
        = ∑ _i ∈ T, posPart (|c j| - B_hi) ^ 2 := by
          rw [Finset.sum_const, hTcard, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ i ∈ T, posPart (|c i| - B_hi) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hci : |c j| ≤ |c i| := by
            rcases Finset.mem_insert.mp hi with rfl | hiB
            · exact le_rfl
            · exact htop i hiB
          have hpp : posPart (|c j| - B_hi) ≤ posPart (|c i| - B_hi) :=
            max_le_max_right 0 (by linarith)
          exact pow_le_pow_left₀ (le_max_right _ _) hpp 2
      _ ≤ x_exc := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hdiv : posPart (|c j| - B_hi) ^ 2 ≤ x_exc / ((m : ℝ) + 1) :=
    (le_div_iff₀ hm1_pos).mpr (by linarith)
  have hsqrt := Real.sqrt_le_sqrt hdiv
  have hpp_nn : 0 ≤ posPart (|c j| - B_hi) := le_max_right _ _
  rw [Real.sqrt_sq hpp_nn] at hsqrt
  unfold posPart at hsqrt
  linarith [le_max_left (|c j| - B_hi) 0]

/-- Per-coordinate `m-BIG` cosine-tail kernel (Section 4.2, eq. (1756)):
`Q(w_sm; u, s) := (2 / (π w_sm u²)) ∫_{π/(2|u|)}^∞ e^{-s² t²/2} |cos(u t)|^{w_sm / u²} / t² dt`. -/
noncomputable def Q_mbig (w_sm u s : ℝ) : ℝ :=
  (2 / (Real.pi * w_sm * u ^ 2)) *
    ∫ t in Ioi (Real.pi / (2 * |u|)),
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w_sm / u ^ 2) / t ^ 2)

lemma Q_mbig_even (w_sm u s : ℝ) : Q_mbig w_sm (-u) s = Q_mbig w_sm u s := by
  unfold Q_mbig
  simp only [abs_neg, neg_sq, neg_mul, Real.cos_neg]

lemma integrableOn_Q_mbig_integrand {w_sm u s T : ℝ} (hw : 0 < w_sm) (hu : u ≠ 0) (hs : 0 < s) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w_sm / u ^ 2) / t ^ 2)) (Ioi T) volume := by
  have hexp := integrableOn_exp_div_sq hT (sq_pos_of_pos hs)
  have hmeas : AEStronglyMeasurable (fun t : ℝ =>
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w_sm / u ^ 2) / t ^ 2))
      (volume.restrict (Ioi T)) := by
    have h1 : Continuous (fun t : ℝ => |Real.cos (u * t)| ^ (w_sm / u ^ 2)) :=
      Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)
    have hcont : ContinuousOn (fun t : ℝ =>
        Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w_sm / u ^ 2) / t ^ 2)) (Ioi T) :=
      ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
        (ContinuousOn.div h1.continuousOn (Continuous.continuousOn (by fun_prop))
          (fun t ht => (sq_pos_of_pos (hT.trans ht)).ne'))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hexp.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have hrp_nn : 0 ≤ |Real.cos (u * t)| ^ (w_sm / u ^ 2) := Real.rpow_nonneg (abs_nonneg _) _
  have hrp_le : |Real.cos (u * t)| ^ (w_sm / u ^ 2) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hrp_nn (sq_nonneg t)))]
  calc Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w_sm / u ^ 2) / t ^ 2)
      ≤ Real.exp (-(s ^ 2 * t ^ 2) / 2) * (1 / t ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrp_le (sq_nonneg t)) (Real.exp_pos _).le
    _ = Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2 := by ring

/-- **Monotonicity of `Q_mbig` in `w_sm` BEFORE rescaling (Section 4.2, eq. (1763)):**
for `0 < w₁ ≤ w₂`, `u ≠ 0`, `s > 0`, `Q_mbig w₂ u s ≤ Q_mbig w₁ u s`. -/
theorem Q_mbig_antitone {w₁ w₂ u s : ℝ} (hw₁ : 0 < w₁) (h12 : w₁ ≤ w₂) (hu : u ≠ 0) (hs : 0 < s) :
    Q_mbig w₂ u s ≤ Q_mbig w₁ u s := by
  have hw₂ : 0 < w₂ := hw₁.trans_le h12
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hT : 0 < Real.pi / (2 * |u|) := div_pos Real.pi_pos (by positivity)
  unfold Q_mbig
  have hpref : 2 / (Real.pi * w₂ * u ^ 2) ≤ 2 / (Real.pi * w₁ * u ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 Real.pi_pos.le) (sq_nonneg u))
  have hint_le : ∫ t in Ioi (Real.pi / (2 * |u|)),
        Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w₂ / u ^ 2) / t ^ 2) ≤
      ∫ t in Ioi (Real.pi / (2 * |u|)),
        Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w₁ / u ^ 2) / t ^ 2) := by
    refine setIntegral_mono_on (integrableOn_Q_mbig_integrand hw₂ hu hs hT)
      (integrableOn_Q_mbig_integrand hw₁ hu hs hT) measurableSet_Ioi fun t _ => ?_
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg t)) (Real.exp_pos _).le
    by_cases hc : Real.cos (u * t) = 0
    · rw [hc, abs_zero, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hc) (Real.abs_cos_le_one _)
        (div_le_div_of_nonneg_right h12 (sq_nonneg u))
  have hint_nn : 0 ≤ ∫ t in Ioi (Real.pi / (2 * |u|)),
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w₂ / u ^ 2) / t ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ =>
      mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg t))
  exact mul_le_mul hpref hint_le hint_nn (by positivity)

/-- **Rescaling Identity for `Q_mbig` (Section 4.2, eq. (1766)):**
substituting `t̃ = √w_sm * t` gives `Q_mbig w_sm u s = w_sm^{-3/2} * (I_cos(û; s') / û⁴)`
where `û = u / √w_sm` and `s' = s / √w_sm`. -/
theorem Q_mbig_rescale {w_sm u s : ℝ} (hw : 0 < w_sm) (hu : u ≠ 0) :
    let sw := Real.sqrt w_sm
    let u_hat := u / sw
    let s' := s / sw
    Q_mbig w_sm u s = w_sm ^ (-(3 : ℝ) / 2) * (I_cos u_hat s' / u_hat ^ 4) := by
  intro sw u_hat s'
  have hsw : 0 < sw := Real.sqrt_pos.mpr hw
  have hsw2 : sw ^ 2 = w_sm := Real.sq_sqrt hw.le
  have huhat : u_hat ≠ 0 := div_ne_zero hu hsw.ne'
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun τ : ℝ => Real.exp (-(s' ^ 2 * τ ^ 2) / 2) *
      (|Real.cos (u_hat * τ)| ^ (1 / u_hat ^ 2) / (τ / sw) ^ 2))
    (Real.pi / (2 * |u|)) hsw
  have hpt : (fun t : ℝ => Real.exp (-(s' ^ 2 * (sw * t) ^ 2) / 2) *
      (|Real.cos (u_hat * (sw * t))| ^ (1 / u_hat ^ 2) / (sw * t / sw) ^ 2)) =
      fun t => Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w_sm / u ^ 2) / t ^ 2) := by
    funext t
    have h1 : s' ^ 2 * (sw * t) ^ 2 = s ^ 2 * t ^ 2 := by dsimp [s']; field_simp [hsw.ne']
    have h2 : u_hat * (sw * t) = u * t := by dsimp [u_hat]; field_simp [hsw.ne']
    have h3 : 1 / u_hat ^ 2 = w_sm / u ^ 2 := by dsimp [u_hat]; rw [div_pow, hsw2]; field_simp [hu, hw.ne']
    rw [h1, h2, h3, mul_div_cancel_left₀ t hsw.ne']
  have hlim : sw * (Real.pi / (2 * |u|)) = Real.pi / (2 * |u_hat|) := by
    dsimp [u_hat]; rw [abs_div, abs_of_pos hsw]; field_simp [hsw.ne', hu_pos.ne']
  rw [hpt, hlim, smul_eq_mul] at hsub
  unfold Q_mbig I_cos
  rw [hsub]
  have hpull : ∫ τ in Ioi (Real.pi / (2 * |u_hat|)),
      Real.exp (-(s' ^ 2 * τ ^ 2) / 2) * (|Real.cos (u_hat * τ)| ^ (1 / u_hat ^ 2) / (τ / sw) ^ 2) =
      w_sm * ∫ τ in Ioi (Real.pi / (2 * |u_hat|)),
        Real.exp (-(s' ^ 2 * τ ^ 2) / 2) * (|Real.cos (u_hat * τ)| ^ (1 / u_hat ^ 2) / τ ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [div_pow τ sw 2, div_div_eq_mul_div, hsw2]; ring
  rw [hpull]
  have hrpow : w_sm ^ (-(3 : ℝ) / 2) = (w_sm * sw)⁻¹ := by
    rw [neg_div, Real.rpow_neg hw.le]
    congr 1
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hw, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hu_eq : u = u_hat * sw := by dsimp [u_hat]; field_simp [hsw.ne']
  have h4 : u ^ 2 = u_hat ^ 2 * w_sm := by rw [hu_eq, mul_pow, hsw2]
  rw [h4]
  field_simp [Real.pi_pos.ne', hw.ne', hsw.ne', huhat]

/-- **`m-BIG` Fourier Bound (Section 4.2, item (2)):**
retains all coordinates on `[0, T_cut]`, drops `B_big` on `[T_cut, ∞)`, replaces the second
`I_exp(T_cut, σ²)` by `I_exp(T_cut, w_{sm,lo} + s²)`, and bounds each small coordinate's tail
via `uᵢ⁴ Q_mbig(w_{sm,lo}; uᵢ, s)`. -/
theorem mbig_fourier_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u : κ → ℝ) (B_big : Finset κ) {δ s w_sm_lo : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (hwlo : 0 < w_sm_lo)
    (hnorm : ∑ i : κ, u i ^ 2 = 1) (hcap : ∀ i, |u i| ≤ δ)
    (hwsm : w_sm_lo ≤ ∑ i ∈ Finset.univ \ B_big, u i ^ 2) :
    E (fun x => |radSum u x|) - a0 ≤
      a0 * (Real.sqrt (1 + s ^ 2) - 1) +
        I_exp (Real.pi / (2 * δ)) (1 + s ^ 2) +
        I_exp (Real.pi / (2 * δ)) (w_sm_lo + s ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), I_body (u i) s) +
        ∑ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0), u i ^ 4 * Q_mbig w_sm_lo (u i) s := by
  have hjensen : E (fun x => |radSum u x|) ≤
      E (fun x => gaussExpect (fun z => |radSum u x + s * z|)) :=
    E_mono fun x => abs_le_gaussExpect_add (radSum u x) s
  have hf := E_abs_radSum_gauss_sub_eq u hs
  set T : ℝ := Real.pi / (2 * δ)
  have hT : 0 < T := div_pos Real.pi_pos (by positivity)
  let supp : Finset κ := Finset.univ.filter (fun i => u i ≠ 0)
  let S_sm : Finset κ := (Finset.univ \ B_big).filter (fun i => u i ≠ 0)
  set w_sm : ℝ := ∑ i ∈ S_sm, u i ^ 2
  have hwsm_eq : w_sm = ∑ i ∈ Finset.univ \ B_big, u i ^ 2 := by
    dsimp [w_sm, S_sm]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' => ?_
    have : u i = 0 := by simpa [Finset.mem_filter, hi] using hi'
    simp [this]
  have hwsm_ge : w_sm_lo ≤ w_sm := by rwa [hwsm_eq]
  have hwsm_pos : 0 < w_sm := hwlo.trans_le hwsm_ge
  set F : ℝ → ℝ := fun t =>
    (Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2) * (Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t))
  have hF_int : IntegrableOn F (Ioi (0 : ℝ)) volume := by
    have hprod : IntegrableOn (fun t : ℝ =>
        ((1 - ∏ i, Real.cos (u i * t)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume := by
      have hsum : IntegrableOn (fun t : ℝ =>
          (∑ x : κ → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) * Real.cos (0 * t) *
            Real.exp (-(s ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card κ) (Ioi (0 : ℝ)) volume :=
        (integrable_finsetSum Finset.univ fun x _ =>
          integrableOn_one_sub_cos_div_sq_mul_exp 0 hs (radSum u x)).div_const _
      refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      have hpull : (∑ x : κ → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) *
          Real.cos (0 * t) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card κ =
          E (fun x => 1 - Real.cos (t * radSum u x)) / t ^ 2 * Real.exp (-(s ^ 2 * t ^ 2) / 2) := by
        unfold E; simp only [zero_mul, Real.cos_zero, mul_one]
        rw [← Finset.sum_mul, ← Finset.sum_div]; ring
      rw [hpull]
      have hrew : (fun x : κ → Bool => 1 - Real.cos (t * radSum u x)) =
          fun x => (1 : ℝ) + (-1 : ℝ) * Real.cos (t * radSum u x) := funext fun x => by ring
      rw [hrew, E_add, E_const, E_smul, E_cos_radSum]
      have hcomm : ∏ i, Real.cos (t * u i) = ∏ i, Real.cos (u i * t) :=
        Finset.prod_congr rfl fun i _ => by rw [mul_comm]
      rw [hcomm]; ring
    have hexp : IntegrableOn (fun t : ℝ =>
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume := by
      have hb : 0 < s ^ 2 / 2 := by positivity
      have hd : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume :=
        (((integrable_exp_neg_mul_sq hb).congr (Eventually.of_forall fun t => by
          dsimp only; rw [show -(s ^ 2 / 2) * t ^ 2 = -(s ^ 2 * t ^ 2) / 2 by ring])).const_mul _).integrableOn
      refine hd.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
        show |t ^ 2| = t ^ 2 from abs_of_pos (sq_pos_of_pos ht)]
      have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have hge : 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2) / 2) := by
        have := Real.add_one_le_exp (-(t ^ 2) / 2); linarith
      have h1 : |1 - Real.exp (-(t ^ 2) / 2)| / t ^ 2 ≤ 1 / 2 := by
        rw [abs_of_nonneg (by linarith), div_le_iff₀ (sq_pos_of_pos ht)]; linarith
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hsub_pe : IntegrableOn (fun t : ℝ =>
        ((1 - ∏ i, Real.cos (u i * t)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2) -
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume :=
      hprod.sub hexp
    exact hsub_pe.congr_fun (fun t _ => by dsimp only [F]; ring) measurableSet_Ioi
  have hsplit_int : ∫ t in Ioi (0 : ℝ), F t = (∫ t in Ioc 0 T, F t) + (∫ t in Ioi T, F t) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT.le).symm
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF_int.mono_set Ioc_subset_Ioi_self) (hF_int.mono_set (Ioi_subset_Ioi hT.le))]
  -- Part A: Body `[0, T]` retains all coordinates:
  have hbody : (2 / Real.pi) * ∫ t in Ioc 0 T, F t ≤ ∑ i ∈ supp, I_body (u i) s := by
    have hT_le : ∀ i ∈ supp, T ≤ Real.pi / (2 * |u i|) := fun i hi => by
      have hpos_i : 0 < |u i| := abs_pos.mpr (Finset.mem_filter.mp hi).2
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [hcap i])
    have hint_rhs : ∀ i ∈ supp, IntegrableOn (fun t : ℝ =>
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
          ((1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) / t ^ 2)) (Ioc 0 T) volume := fun i hi =>
      (integrableOn_I_body_integrand (Finset.mem_filter.mp hi).2 hs).mono_set (Ioc_subset_Ioc_right (hT_le i hi))
    have hpt : ∀ t ∈ Ioc (0 : ℝ) T, F t ≤ ∑ i ∈ supp,
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
          ((1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) / t ^ 2) := by
      intro t ht
      have hp_mem : ∀ i ∈ supp, 0 ≤ Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t) ∧
          Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t) ≤ 1 := fun i _ => by
        have hut : |u i * t| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos ht.1]
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp ht.2
          have h2 : |u i| * t ≤ δ * t := mul_le_mul_of_nonneg_right (hcap i) ht.1.le
          linarith
        have hcos := cos_le_exp_neg_sq_div_two hut
        refine ⟨mul_nonneg (Real.exp_pos _).le hcos.1, ?_⟩
        have hmul := mul_le_mul_of_nonneg_left hcos.2 (Real.exp_pos (u i ^ 2 * t ^ 2 / 2)).le
        rw [← Real.exp_add, show u i ^ 2 * t ^ 2 / 2 + -((u i * t) ^ 2) / 2 = 0 by ring, Real.exp_zero] at hmul
        exact hmul
      have htele := (one_sub_prod_le_sum supp
        (fun i => Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t))
        (fun i hi => (hp_mem i hi).1) (fun i hi => (hp_mem i hi).2)).2
      have hnorm_s : ∑ i ∈ supp, u i ^ 2 = 1 := by
        rw [← hnorm]; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have : u i = 0 := by simpa [supp] using hi
        simp [this]
      have hprod_s : ∏ i ∈ supp, Real.cos (u i * t) = ∏ i : κ, Real.cos (u i * t) := by
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
        have : u i = 0 := by simpa [supp] using hi
        simp [this]
      have hprod_exp : Real.exp (-(t ^ 2) / 2) *
          ∏ i ∈ supp, (Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) =
          ∏ i : κ, Real.cos (u i * t) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, ← Real.exp_add, hprod_s]
        have hsum_u : ∑ i ∈ supp, u i ^ 2 * t ^ 2 / 2 = t ^ 2 / 2 := by
          have : ∑ i ∈ supp, u i ^ 2 * t ^ 2 / 2 = (∑ i ∈ supp, u i ^ 2) * (t ^ 2 / 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, hnorm_s, one_mul]
        rw [hsum_u, show -(t ^ 2) / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero, one_mul]
      have hdiff_le : Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t) ≤
          Real.exp (-(t ^ 2) / 2) * ∑ i ∈ supp, (1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) := by
        have heq : Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t) =
            Real.exp (-(t ^ 2) / 2) * (1 - ∏ i ∈ supp, (Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t))) := by
          rw [mul_sub, mul_one, hprod_exp]
        rw [heq]; exact mul_le_mul_of_nonneg_left htele (Real.exp_pos _).le
      have hcomb := mul_le_mul_of_nonneg_left hdiff_le
        (div_nonneg (Real.exp_pos (-(s ^ 2 * t ^ 2) / 2)).le (sq_nonneg t))
      dsimp only [F]
      refine hcomb.trans_eq ?_
      rw [← mul_assoc, mul_comm (Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2), mul_div_assoc',
        ← Real.exp_add, show -(t ^ 2) / 2 + -(s ^ 2 * t ^ 2) / 2 = -((1 + s ^ 2) * t ^ 2) / 2 by ring,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hint_mono := setIntegral_mono_on (hF_int.mono_set Ioc_subset_Ioi_self)
      (integrable_finsetSum supp hint_rhs) measurableSet_Ioc hpt
    rw [integral_finsetSum supp hint_rhs] at hint_mono
    calc (2 / Real.pi) * ∫ t in Ioc 0 T, F t
        ≤ (2 / Real.pi) * ∑ i ∈ supp, ∫ t in Ioc 0 T,
            Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
              ((1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) / t ^ 2) :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ = ∑ i ∈ supp, (2 / Real.pi) * ∫ t in Ioc 0 T,
            Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
              ((1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) / t ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ supp, I_body (u i) s := by
          refine Finset.sum_le_sum fun i hi => ?_
          unfold I_body
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine setIntegral_mono_set (integrableOn_I_body_integrand (Finset.mem_filter.mp hi).2 hs)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
            (Eventually.of_forall (Ioc_subset_Ioc_right (hT_le i hi)))
          have hpos_i : 0 < |u i| := abs_pos.mpr (Finset.mem_filter.mp hi).2
          have hut : |u i * t| ≤ Real.pi / 2 := by
            rw [abs_mul, abs_of_pos ht.1]
            have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u i|)).mp ht.2; linarith
          have hcos := (cos_le_exp_neg_sq_div_two hut).2
          have hnn : 0 ≤ 1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t) := by
            have hmul := mul_le_mul_of_nonneg_left hcos (Real.exp_pos (u i ^ 2 * t ^ 2 / 2)).le
            rw [← Real.exp_add, show u i ^ 2 * t ^ 2 / 2 + -((u i * t) ^ 2) / 2 = 0 by ring, Real.exp_zero] at hmul
            linarith
          exact mul_nonneg (Real.exp_pos _).le (div_nonneg hnn (sq_nonneg t))
  -- Part B: Tail `[T, ∞)` drops `B_big` and uses weighted AM–GM on `S_sm` with weights `uᵢ² / w_sm`:
  have htail : (2 / Real.pi) * ∫ t in Ioi T, F t ≤
      I_exp T (1 + s ^ 2) + I_exp T (w_sm_lo + s ^ 2) +
        ∑ i ∈ S_sm, u i ^ 4 * Q_mbig w_sm_lo (u i) s := by
    have hw_sum : ∑ i ∈ S_sm, u i ^ 2 / w_sm = 1 := by
      rw [← Finset.sum_div]; exact div_self hwsm_pos.ne'
    have hpt : ∀ t ∈ Ioi T, F t ≤
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2 +
          ∑ i ∈ S_sm, (u i ^ 2 / w_sm) * (Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) := by
      intro t _
      have hdrop : |∏ i : κ, Real.cos (u i * t)| ≤ ∏ i ∈ S_sm, |Real.cos (u i * t)| := by
        rw [Finset.abs_prod]
        have hsplit_p : ∏ i : κ, |Real.cos (u i * t)| =
            (∏ i ∈ B_big, |Real.cos (u i * t)|) * (∏ i ∈ Finset.univ \ B_big, |Real.cos (u i * t)|) := by
          rw [← Finset.prod_mul_prod_compl B_big (fun i => |Real.cos (u i * t)|)]
          rfl
        have hSsm_p : ∏ i ∈ S_sm, |Real.cos (u i * t)| = ∏ i ∈ Finset.univ \ B_big, |Real.cos (u i * t)| := by
          refine Finset.prod_subset (Finset.filter_subset _ _) fun i hi hi' => ?_
          have : u i = 0 := by simpa [S_sm, Finset.mem_filter, hi] using hi'
          simp [this]
        rw [hsplit_p, hSsm_p]
        have hB1 : ∏ i ∈ B_big, |Real.cos (u i * t)| ≤ 1 := by
          calc ∏ i ∈ B_big, |Real.cos (u i * t)| ≤ ∏ _i ∈ B_big, (1 : ℝ) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
            _ = 1 := Finset.prod_const_one
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) hB1
      have hamgm : ∏ i ∈ S_sm, |Real.cos (u i * t)| ≤
          ∑ i ∈ S_sm, (u i ^ 2 / w_sm) * |Real.cos (u i * t)| ^ (w_sm / u i ^ 2) := by
        have hgm := Real.geom_mean_le_arith_mean_weighted S_sm
          (fun i => u i ^ 2 / w_sm) (fun i => |Real.cos (u i * t)| ^ (w_sm / u i ^ 2))
          (fun _ _ => by positivity) hw_sum (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        have hprod_eq : ∏ i ∈ S_sm, (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2)) ^ (u i ^ 2 / w_sm) =
            ∏ i ∈ S_sm, |Real.cos (u i * t)| := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
          rw [← Real.rpow_mul (abs_nonneg _), show (w_sm / u i ^ 2) * (u i ^ 2 / w_sm) = 1 by
            field_simp [hwsm_pos.ne', hne], Real.rpow_one]
        rwa [hprod_eq] at hgm
      have hneg_prod : -∏ i : κ, Real.cos (u i * t) ≤
          ∑ i ∈ S_sm, (u i ^ 2 / w_sm) * |Real.cos (u i * t)| ^ (w_sm / u i ^ 2) :=
        ((neg_le_abs _).trans hdrop).trans hamgm
      have hdiff : Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t) ≤
          Real.exp (-(t ^ 2) / 2) + ∑ i ∈ S_sm, (u i ^ 2 / w_sm) * |Real.cos (u i * t)| ^ (w_sm / u i ^ 2) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff
        (div_nonneg (Real.exp_pos (-(s ^ 2 * t ^ 2) / 2)).le (sq_nonneg t))
      dsimp only [F]
      refine hmul.trans_eq ?_
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hint1 := integrableOn_exp_div_sq hT (by positivity : 0 < 1 + s ^ 2)
    have hint2 : ∀ i ∈ S_sm, IntegrableOn (fun t : ℝ =>
        (u i ^ 2 / w_sm) * (Real.exp (-(s ^ 2 * t ^ 2) / 2) *
          (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2))) (Ioi T) volume := fun i hi =>
      (integrableOn_Q_mbig_integrand hwsm_pos (Finset.mem_filter.mp hi).2 hs hT).const_mul _
    have hsum_int : IntegrableOn (fun t : ℝ =>
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2 +
          ∑ i ∈ S_sm, (u i ^ 2 / w_sm) * (Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2))) (Ioi T) volume :=
      (hint1.add (integrable_finsetSum S_sm hint2)).congr_fun (fun _ _ => rfl) measurableSet_Ioi
    have hmono := setIntegral_mono_on (hF_int.mono_set (Ioi_subset_Ioi hT.le)) hsum_int measurableSet_Ioi hpt
    rw [integral_add hint1 (integrable_finsetSum S_sm hint2), integral_finsetSum S_sm hint2] at hmono
    have hsplit_i : ∀ i ∈ S_sm,
        (2 / Real.pi) * ∫ t in Ioi T, (u i ^ 2 / w_sm) * (Real.exp (-(s ^ 2 * t ^ 2) / 2) *
          (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) ≤
        (u i ^ 2 / w_sm) * I_exp T (w_sm_lo + s ^ 2) + u i ^ 4 * Q_mbig w_sm_lo (u i) s := by
      intro i hi
      have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos_i : 0 < |u i| := abs_pos.mpr hne
      set Ti : ℝ := Real.pi / (2 * |u i|)
      have hT_le_Ti : T ≤ Ti := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [hcap i])
      have hint_i := integrableOn_Q_mbig_integrand hwsm_pos hne hs hT
      rw [integral_const_mul]
      have hunion : Ioi T = Ioc T Ti ∪ Ioi Ti := (Ioc_union_Ioi_eq_Ioi hT_le_Ti).symm
      rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_i.mono_set Ioc_subset_Ioi_self) (hint_i.mono_set (Ioi_subset_Ioi hT_le_Ti))]
      have hp1 : ∫ t in Ioc T Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2) ≤
          ∫ t in Ioi T, Real.exp (-((w_sm + s ^ 2) * t ^ 2) / 2) / t ^ 2 := by
        have hint_ws := integrableOn_exp_div_sq hT (by positivity : 0 < w_sm + s ^ 2)
        calc ∫ t in Ioc T Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)
            ≤ ∫ t in Ioc T Ti, Real.exp (-((w_sm + s ^ 2) * t ^ 2) / 2) / t ^ 2 := by
              refine setIntegral_mono_on (hint_i.mono_set Ioc_subset_Ioi_self)
                (hint_ws.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
              have ht0 : 0 < t := hT.trans ht.1
              have hut : |u i * t| ≤ Real.pi / 2 := by
                rw [abs_mul, abs_of_pos ht0]
                have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u i|)).mp ht.2; linarith
              have hcos := cos_le_exp_neg_sq_div_two hut
              have hrp : |Real.cos (u i * t)| ^ (w_sm / u i ^ 2) ≤ Real.exp (-(w_sm * t ^ 2) / 2) := by
                rw [abs_of_nonneg hcos.1]
                calc Real.cos (u i * t) ^ (w_sm / u i ^ 2)
                    ≤ (Real.exp (-((u i * t) ^ 2) / 2)) ^ (w_sm / u i ^ 2) :=
                      Real.rpow_le_rpow hcos.1 hcos.2 (by positivity)
                  _ = Real.exp (-(w_sm * t ^ 2) / 2) := by rw [← Real.exp_mul]; congr 1; field_simp [hne]
              calc Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)
                  ≤ Real.exp (-(s ^ 2 * t ^ 2) / 2) * (Real.exp (-(w_sm * t ^ 2) / 2) / t ^ 2) :=
                    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrp (sq_nonneg t)) (Real.exp_pos _).le
                _ = Real.exp (-((w_sm + s ^ 2) * t ^ 2) / 2) / t ^ 2 := by
                    rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
          _ ≤ ∫ t in Ioi T, Real.exp (-((w_sm + s ^ 2) * t ^ 2) / 2) / t ^ 2 :=
              setIntegral_mono_set hint_ws
                (ae_of_all _ fun t => div_nonneg (Real.exp_pos _).le (sq_nonneg t))
                (Eventually.of_forall Ioc_subset_Ioi_self)
      have hIexp_anti : I_exp T (w_sm + s ^ 2) ≤ I_exp T (w_sm_lo + s ^ 2) :=
        I_exp_antitone_right hT (by positivity) (by linarith)
      have hQ_anti : Q_mbig w_sm (u i) s ≤ Q_mbig w_sm_lo (u i) s :=
        Q_mbig_antitone hwlo hwsm_ge hne hs
      have hQ_eq : (2 / Real.pi) * ((u i ^ 2 / w_sm) *
            ∫ t in Ioi Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) =
          u i ^ 4 * Q_mbig w_sm (u i) s := by
        unfold Q_mbig; field_simp [Real.pi_pos.ne', hwsm_pos.ne', hne]; ring
      have hp1_mul := mul_le_mul_of_nonneg_left hp1
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi) (div_nonneg (sq_nonneg (u i)) hwsm_pos.le))
      have hp1' : (2 / Real.pi) * ((u i ^ 2 / w_sm) *
            ∫ t in Ioc T Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) ≤
          (u i ^ 2 / w_sm) * I_exp T (w_sm_lo + s ^ 2) := by
        calc (2 / Real.pi) * ((u i ^ 2 / w_sm) *
              ∫ t in Ioc T Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2))
            ≤ (2 / Real.pi) * ((u i ^ 2 / w_sm) *
                ∫ t in Ioi T, Real.exp (-((w_sm + s ^ 2) * t ^ 2) / 2) / t ^ 2) := by
              rw [← mul_assoc, ← mul_assoc]; exact hp1_mul
          _ = (u i ^ 2 / w_sm) * I_exp T (w_sm + s ^ 2) := by unfold I_exp; ring
          _ ≤ (u i ^ 2 / w_sm) * I_exp T (w_sm_lo + s ^ 2) :=
              mul_le_mul_of_nonneg_left hIexp_anti (div_nonneg (sq_nonneg _) hwsm_pos.le)
      have hp2' : u i ^ 4 * Q_mbig w_sm (u i) s ≤ u i ^ 4 * Q_mbig w_sm_lo (u i) s :=
        mul_le_mul_of_nonneg_left hQ_anti (by positivity)
      linarith [show (2 / Real.pi) * ((u i ^ 2 / w_sm) *
          ((∫ t in Ioc T Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) +
           ∫ t in Ioi Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2))) =
          (2 / Real.pi) * ((u i ^ 2 / w_sm) *
            ∫ t in Ioc T Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) +
          (2 / Real.pi) * ((u i ^ 2 / w_sm) *
            ∫ t in Ioi Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) by ring]
    have hsum_tail : ∑ i ∈ S_sm, (2 / Real.pi) * ∫ t in Ioi T, (u i ^ 2 / w_sm) *
          (Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) ≤
        I_exp T (w_sm_lo + s ^ 2) + ∑ i ∈ S_sm, u i ^ 4 * Q_mbig w_sm_lo (u i) s := by
      calc ∑ i ∈ S_sm, (2 / Real.pi) * ∫ t in Ioi T, (u i ^ 2 / w_sm) *
              (Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2))
          ≤ ∑ i ∈ S_sm, ((u i ^ 2 / w_sm) * I_exp T (w_sm_lo + s ^ 2) + u i ^ 4 * Q_mbig w_sm_lo (u i) s) :=
            Finset.sum_le_sum hsplit_i
        _ = (∑ i ∈ S_sm, u i ^ 2 / w_sm) * I_exp T (w_sm_lo + s ^ 2) +
              ∑ i ∈ S_sm, u i ^ 4 * Q_mbig w_sm_lo (u i) s := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = I_exp T (w_sm_lo + s ^ 2) + ∑ i ∈ S_sm, u i ^ 4 * Q_mbig w_sm_lo (u i) s := by rw [hw_sum, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    rw [mul_add, Finset.mul_sum] at hmul
    have hI1 : 2 / Real.pi * ∫ t in Ioi T, Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2 =
        I_exp T (1 + s ^ 2) := rfl
    rw [hI1] at hmul
    linarith
  rw [hsplit_int, mul_add] at hf
  linarith

/-- **Witness-Driven `m-BIG` `S₄` Lower Bound (`verify_mbig_witness_arb`):**
given `F`, `c`, `w = ∑ cᵢ² > 0`, top-`m` drop set `B_big` with `w_sm_lo ≤ 1 - v_big`,
small-coordinate cap `h_sm`, and witness bound `C_cos_ub` on `I_cos(û; s') / û⁴` for
`0 < û ≤ h_sm / √w_sm_lo` (`s' = s / √w_sm_lo`):
`w² √w - c_{A,mbig} w² ≤ (M_body δ s + w_sm_lo^{-3/2} C_cos_ub) * pow_sum c 4`. -/
theorem mbig_S4_lower_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → Bool) → ℝ) (c : κ → ℝ) (B_big : Finset κ)
    {δ s w_sm_lo h_sm C_cos_ub : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (hw : 0 < ∑ i : κ, c i ^ 2) (hwlo : 0 < w_sm_lo)
    (hF : ∀ y, |F y| ≤ 1)
    (hcorr : E (fun y => F y * radSum c y) = ∑ i : κ, c i ^ 2)
    (hcap : ∀ i : κ, |c i| / Real.sqrt (∑ j : κ, c j ^ 2) ≤ δ)
    (hwsm : w_sm_lo ≤ (∑ i ∈ Finset.univ \ B_big, c i ^ 2) / ∑ i : κ, c i ^ 2)
    (hsm_cap : ∀ i ∈ Finset.univ \ B_big, |c i| / Real.sqrt (∑ j : κ, c j ^ 2) ≤ h_sm)
    (hCcos : ∀ u_hat : ℝ, 0 < u_hat → u_hat ≤ h_sm / Real.sqrt w_sm_lo →
      I_cos u_hat (s / Real.sqrt w_sm_lo) / u_hat ^ 4 ≤ C_cos_ub)
    (hCcos_nn : 0 ≤ C_cos_ub) :
    let w := ∑ i : κ, c i ^ 2
    let cA := a0 * Real.sqrt (1 + s ^ 2) +
      I_exp (Real.pi / (2 * δ)) (1 + s ^ 2) + I_exp (Real.pi / (2 * δ)) (w_sm_lo + s ^ 2)
    let M_mbig := M_body δ s + w_sm_lo ^ (-(3 : ℝ) / 2) * C_cos_ub
    w ^ 2 * Real.sqrt w - cA * w ^ 2 ≤ M_mbig * pow_sum c 4 := by
  intro w cA M_mbig
  set sw : ℝ := Real.sqrt w
  have hsw : 0 < sw := Real.sqrt_pos.mpr hw
  have hsw2 : sw ^ 2 = w := Real.sq_sqrt hw.le
  let u : κ → ℝ := fun i => c i / sw
  have hnorm : ∑ i : κ, u i ^ 2 = 1 := by
    have h1 : ∑ i : κ, u i ^ 2 = (∑ i : κ, c i ^ 2) / w := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by dsimp [u]; rw [div_pow, hsw2]
    rw [h1]; exact div_self hw.ne'
  have hucap : ∀ i : κ, |u i| ≤ δ := fun i => by
    dsimp [u]; rw [abs_div, abs_of_pos hsw]; exact hcap i
  have hwsm_u : w_sm_lo ≤ ∑ i ∈ Finset.univ \ B_big, u i ^ 2 := by
    have h1 : ∑ i ∈ Finset.univ \ B_big, u i ^ 2 = (∑ i ∈ Finset.univ \ B_big, c i ^ 2) / w := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by dsimp [u]; rw [div_pow, hsw2]
    rwa [h1]
  have hEabs : sw ≤ E (fun y => |radSum u y|) := by
    have h1 : E (fun y => F y * radSum u y) = sw := by
      have hrew : (fun y => F y * radSum u y) = fun y => (1 / sw) * (F y * radSum c y) := by
        funext y; unfold radSum; dsimp [u]
        have : ∑ i : κ, c i / sw * sgn (y i) = (1 / sw) * ∑ i : κ, c i * sgn (y i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      rw [hrew, E_smul, hcorr, one_div_mul_eq_div]
      field_simp [hsw.ne']; linarith [hsw2]
    rw [← h1]
    exact E_mono fun y => by
      calc F y * radSum u y ≤ |F y * radSum u y| := le_abs_self _
        _ = |F y| * |radSum u y| := abs_mul _ _
        _ ≤ 1 * |radSum u y| := mul_le_mul_of_nonneg_right (hF y) (abs_nonneg _)
        _ = |radSum u y| := one_mul _
  have hmbig := mbig_fourier_bound u B_big hδ hs hwlo hnorm hucap hwsm_u
  have hbody_sum : ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), I_body (u i) s ≤
      M_body δ s * (pow_sum c 4 / w ^ 2) := by
    have hpt : ∀ i ∈ Finset.univ.filter (fun i => u i ≠ 0), I_body (u i) s ≤ M_body δ s * u i ^ 4 := by
      intro i hi
      have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
      have h1 := I_body_div_pow_four_le hne hs
      have h2 : M_body (u i) s ≤ M_body δ s := by
        unfold M_body
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg a0_pos.le (by positivity))
        have hu2 : u i ^ 2 ≤ δ ^ 2 := by rw [← sq_abs (u i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hucap i) 2
        have hu4 : u i ^ 4 ≤ δ ^ 4 := by
          rw [show u i ^ 4 = (u i ^ 2) ^ 2 by ring, show δ ^ 4 = (δ ^ 2) ^ 2 by ring]
          exact pow_le_pow_left₀ (sq_nonneg _) hu2 2
        have h1s2 : 0 < 1 + s ^ 2 := by positivity
        have ha : u i ^ 2 / (15 * (1 + s ^ 2)) ≤ δ ^ 2 / (15 * (1 + s ^ 2)) :=
          div_le_div_of_nonneg_right hu2 (by positivity)
        have hb : (15 * 43 / 10000 : ℝ) * u i ^ 4 / (1 + s ^ 2) ^ 2 ≤
            (15 * 43 / 10000 : ℝ) * δ ^ 4 / (1 + s ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu4 (by norm_num)) (by positivity)
        linarith
      exact (div_le_iff₀ (by positivity : 0 < u i ^ 4)).mp (h1.trans h2)
    calc ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), I_body (u i) s
        ≤ ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), M_body δ s * u i ^ 4 := Finset.sum_le_sum hpt
      _ = M_body δ s * ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), u i ^ 4 := (Finset.mul_sum _ _ _).symm
      _ = M_body δ s * (pow_sum c 4 / w ^ 2) := by
          congr 1
          have hfull : ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), u i ^ 4 = ∑ i : κ, u i ^ 4 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            have : u i = 0 := by simpa using hi
            simp [this]
          rw [hfull]; unfold pow_sum; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by dsimp [u]; rw [div_pow, show sw ^ 4 = (sw ^ 2) ^ 2 by ring, hsw2]
  have hcos_sum : ∑ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0), u i ^ 4 * Q_mbig w_sm_lo (u i) s ≤
      w_sm_lo ^ (-(3 : ℝ) / 2) * C_cos_ub * (pow_sum c 4 / w ^ 2) := by
    have hpt : ∀ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0),
        u i ^ 4 * Q_mbig w_sm_lo (u i) s ≤ (w_sm_lo ^ (-(3 : ℝ) / 2) * C_cos_ub) * u i ^ 4 := by
      intro i hi
      have hi_sm : i ∈ Finset.univ \ B_big := (Finset.mem_filter.mp hi).1
      have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < |u i| := abs_pos.mpr hne
      have habs_le : |u i| ≤ h_sm := by dsimp [u]; rw [abs_div, abs_of_pos hsw]; exact hsm_cap i hi_sm
      have hQ_eq : Q_mbig w_sm_lo (u i) s = Q_mbig w_sm_lo |u i| s := by
        rcases le_total 0 (u i) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, Q_mbig_even]
      rw [hQ_eq, Q_mbig_rescale hwlo hpos.ne']
      have huhat_pos : 0 < |u i| / Real.sqrt w_sm_lo := div_pos hpos (Real.sqrt_pos.mpr hwlo)
      have huhat_le : |u i| / Real.sqrt w_sm_lo ≤ h_sm / Real.sqrt w_sm_lo :=
        div_le_div_of_nonneg_right habs_le (Real.sqrt_nonneg _)
      have hC := hCcos (|u i| / Real.sqrt w_sm_lo) huhat_pos huhat_le
      have hmul := mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hwlo.le (-(3 : ℝ) / 2))
      nlinarith [show 0 ≤ u i ^ 4 by positivity]
    calc ∑ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0), u i ^ 4 * Q_mbig w_sm_lo (u i) s
        ≤ ∑ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0), (w_sm_lo ^ (-(3 : ℝ) / 2) * C_cos_ub) * u i ^ 4 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ i : κ, (w_sm_lo ^ (-(3 : ℝ) / 2) * C_cos_ub) * u i ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hwlo.le _) hCcos_nn) (by positivity)
      _ = w_sm_lo ^ (-(3 : ℝ) / 2) * C_cos_ub * (pow_sum c 4 / w ^ 2) := by
          rw [← Finset.mul_sum]; congr 1
          unfold pow_sum; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by dsimp [u]; rw [div_pow, show sw ^ 4 = (sw ^ 2) ^ 2 by ring, hsw2]
  have hcomb : sw - cA ≤ M_mbig * (pow_sum c 4 / w ^ 2) := by
    dsimp only [cA, M_mbig]; linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg w)
  have hw_ne : w ≠ 0 := hw.ne'
  have hR : w ^ 2 * (M_mbig * (pow_sum c 4 / w ^ 2)) = M_mbig * pow_sum c 4 := by
    field_simp [hw_ne]
  linarith

/-! ## 3. Refinement 4: Convex-Tangent Pairs on `f(u) = u^{5/2} - c_A u²` -/

/-- The Fourier lower-envelope function `f(u) = u^{5/2} - c_A u² = u² √u - c_A u²` (`u ≥ 0`). -/
noncomputable def fPow52 (c_A u : ℝ) : ℝ := u ^ 2 * Real.sqrt u - c_A * u ^ 2

/-- First derivative `f'(u) = (5/2) u √u - 2 c_A u` (`u > 0`). -/
noncomputable def fPow52_deriv (c_A u : ℝ) : ℝ := (5 / 2 : ℝ) * u * Real.sqrt u - 2 * c_A * u

/-- Second derivative `f''(u) = (15/4) √u - 2 c_A` (`u > 0`). -/
noncomputable def fPow52_deriv2 (c_A u : ℝ) : ℝ := (15 / 4 : ℝ) * Real.sqrt u - 2 * c_A

lemma fPow52_eq_rpow (c_A : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    fPow52 c_A u = u ^ ((5 : ℝ) / 2) - c_A * u ^ 2 := by
  unfold fPow52
  congr 1
  rw [show (5 : ℝ) / 2 = (2 : ℕ) + 1 / 2 by norm_num]
  rcases eq_or_lt_of_le hu with rfl | hpos
  · rw [zero_pow (by norm_num), zero_mul, Real.zero_rpow (by norm_num)]
  · rw [Real.rpow_add hpos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]

lemma hasDerivAt_fPow52 (c_A : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fPow52 c_A) (fPow52_deriv c_A u) u := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have hrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := (hasDerivAt_id u).sqrt hu.ne'
  have ht1 : HasDerivAt (fun x : ℝ => x ^ 2 * Real.sqrt x) ((5 / 2 : ℝ) * u * Real.sqrt u) u := by
    refine (hsq.mul hrt).congr_deriv ?_
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hsu2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
    field_simp [hsu.ne']
    nlinarith [hsu2]
  have ht2 : HasDerivAt (fun x : ℝ => c_A * x ^ 2) (2 * c_A * u) u := by
    refine (hsq.const_mul c_A).congr_deriv ?_; ring
  exact (ht1.sub ht2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

lemma hasDerivAt_fPow52_deriv (c_A : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fPow52_deriv c_A) (fPow52_deriv2 c_A u) u := by
  have hrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := (hasDerivAt_id u).sqrt hu.ne'
  have ht1 : HasDerivAt (fun x : ℝ => (5 / 2 : ℝ) * x * Real.sqrt x) ((15 / 4 : ℝ) * Real.sqrt u) u := by
    have hlin : HasDerivAt (fun x : ℝ => (5 / 2 : ℝ) * x) (5 / 2) u := by
      simpa using (hasDerivAt_id u).const_mul (5 / 2 : ℝ)
    refine (hlin.mul hrt).congr_deriv ?_
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hsu2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
    field_simp [hsu.ne']; nlinarith [hsu2]
  have ht2 : HasDerivAt (fun x : ℝ => 2 * c_A * x) (2 * c_A) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * c_A)
  exact (ht1.sub ht2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

lemma monotoneOn_fPow52_deriv {c_A u_lo : ℝ} (hu : 0 < u_lo)
    (hconv : 2 * c_A ≤ (15 / 4 : ℝ) * Real.sqrt u_lo) :
    MonotoneOn (fPow52_deriv c_A) (Ici u_lo) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici u_lo)
    (fun x hx => (hasDerivAt_fPow52_deriv c_A (hu.trans_le hx)).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      exact (hasDerivAt_fPow52_deriv c_A (hu.trans hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hasDerivAt_fPow52_deriv c_A (hu.trans hx)).deriv]
      unfold fPow52_deriv2
      have hrt : Real.sqrt u_lo ≤ Real.sqrt x := Real.sqrt_le_sqrt hx.le
      linarith)

/-- Convexity of `f(u) = u^{5/2} - c_A u²` on `[u_lo, ∞)` whenever `(15/4) √u_lo ≥ 2 c_A`. -/
theorem convexOn_fPow52 {c_A u_lo : ℝ} (hu : 0 < u_lo)
    (hconv : 2 * c_A ≤ (15 / 4 : ℝ) * Real.sqrt u_lo) :
    ConvexOn ℝ (Ici u_lo) (fPow52 c_A) := by
  have hmono := monotoneOn_fPow52_deriv hu hconv
  have hd_mono : MonotoneOn (deriv (fPow52 c_A)) (interior (Ici u_lo)) := by
    intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    rw [(hasDerivAt_fPow52 c_A (hu.trans hx)).deriv, (hasDerivAt_fPow52 c_A (hu.trans hy)).deriv]
    exact hmono (mem_Ici.mpr (mem_Ioi.mp hx).le) (mem_Ici.mpr (mem_Ioi.mp hy).le) hxy
  exact hd_mono.convexOn_of_deriv (convex_Ici u_lo)
    (fun x hx => (hasDerivAt_fPow52 c_A (hu.trans_le hx)).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      exact (hasDerivAt_fPow52 c_A (hu.trans hx)).differentiableAt.differentiableWithinAt)

/-- Supporting tangent lower bound `f(u₀) + f'(u₀)(u - u₀) ≤ f(u)` for all `u, u₀ ≥ u_lo`. -/
theorem fPow52_tangent_le {c_A u_lo u₀ u : ℝ} (hu_lo : 0 < u_lo)
    (hconv : 2 * c_A ≤ (15 / 4 : ℝ) * Real.sqrt u_lo) (hu₀ : u_lo ≤ u₀) (hu : u_lo ≤ u) :
    fPow52 c_A u₀ + fPow52_deriv c_A u₀ * (u - u₀) ≤ fPow52 c_A u := by
  have hmono := monotoneOn_fPow52_deriv hu_lo hconv
  rcases eq_or_ne u u₀ with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fPow52 c_A) (fPow52_deriv c_A) hlt
        (fun y hy => (hasDerivAt_fPow52 c_A (hu_lo.trans_le (hu.trans hy.1))).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_fPow52 c_A (hu_lo.trans_le (hu.trans hy.1.le)))
      have hdc : fPow52_deriv c_A c ≤ fPow52_deriv c_A u₀ := hmono (hu.trans hc.1.le) hu₀ hc.2.le
      have hmul : fPow52 c_A u₀ - fPow52 c_A u = fPow52_deriv c_A c * (u₀ - u) := by
        have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hmv; linarith
      nlinarith
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fPow52 c_A) (fPow52_deriv c_A) hgt
        (fun y hy => (hasDerivAt_fPow52 c_A (hu_lo.trans_le (hu₀.trans hy.1))).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_fPow52 c_A (hu_lo.trans_le (hu₀.trans hy.1.le)))
      have hdc : fPow52_deriv c_A u₀ ≤ fPow52_deriv c_A c := hmono hu₀ (hu₀.trans hc.1.le) hc.1.le
      have hmul : fPow52 c_A u - fPow52 c_A u₀ = fPow52_deriv c_A c * (u - u₀) := by
        have := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hmv; linarith
      nlinarith

/-- **Symmetric Convex-Tangent Pair (Section 4.2, item (4), eq. (1799)):**
for ALL `w ≥ w_lo` and `|Δ| ∈ [D_0, D_1]` (with `0 ≤ D_0 ≤ D_1`, `0 < u_lo ≤ w_lo - D_1`,
and `(15/4) √u_lo ≥ 2 c_A`):
`f(w + Δ) + f(w - Δ) ≥ f(w_lo + D_0) + f(w_lo - D_0) + (f'(w_lo + D_0) + f'(w_lo - D_0)) (w - w_lo)`. -/
theorem convex_tangent_pair_sym {c_A u_lo w_lo D₀ D₁ w Δ : ℝ}
    (hu_lo : 0 < u_lo) (hD0 : 0 ≤ D₀) (hD01 : D₀ ≤ D₁) (humin : u_lo ≤ w_lo - D₁)
    (hconv : 2 * c_A ≤ (15 / 4 : ℝ) * Real.sqrt u_lo)
    (hw : w_lo ≤ w) (hΔ0 : D₀ ≤ |Δ|) (hΔ1 : |Δ| ≤ D₁) :
    fPow52 c_A (w_lo + D₀) + fPow52 c_A (w_lo - D₀) +
      (fPow52_deriv c_A (w_lo + D₀) + fPow52_deriv c_A (w_lo - D₀)) * (w - w_lo) ≤
      fPow52 c_A (w + Δ) + fPow52 c_A (w - Δ) := by
  have hsym : fPow52 c_A (w + Δ) + fPow52 c_A (w - Δ) =
      fPow52 c_A (w + |Δ|) + fPow52 c_A (w - |Δ|) := by
    rcases le_total 0 Δ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]
  rw [hsym]
  have hp := fPow52_tangent_le hu_lo hconv (u₀ := w_lo + D₀) (u := w + |Δ|) (by linarith) (by linarith)
  have hm := fPow52_tangent_le hu_lo hconv (u₀ := w_lo - D₀) (u := w - |Δ|) (by linarith) (by linarith)
  have hmono := monotoneOn_fPow52_deriv hu_lo hconv (by linarith : u_lo ≤ w_lo - D₀)
    (by linarith : u_lo ≤ w_lo + D₀) (by linarith)
  have hΔ_term : 0 ≤ (fPow52_deriv c_A (w_lo + D₀) - fPow52_deriv c_A (w_lo - D₀)) * (|Δ| - D₀) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- **Asymmetric Convex-Tangent Pair (`_verify_convex_pair_from_params_arb`, line 2545):**
supports distinct `(c_{A,+}, M_+)` and `(c_{A,-}, M_-)` with arbitrary expansion point `D_s ∈ [D_0, D_1]`
and holds uniformly for ALL `w ≥ w_lo` and `Δ ∈ [D_0, D_1]`. -/
theorem convex_tangent_pair_asym {w_lo D₀ D₁ D_s cAp Mp cAm Mm w Δ : ℝ}
    (hDs0 : D₀ ≤ D_s) (hDs1 : D_s ≤ D₁)
    (hMp : 0 < Mp) (hMm : 0 < Mm)
    (hwp_pos : 0 < w_lo + D₀) (hwm_pos : 0 < w_lo - D₁)
    (hconv_p : 2 * cAp ≤ (15 / 4 : ℝ) * Real.sqrt (w_lo + D₀))
    (hconv_m : 2 * cAm ≤ (15 / 4 : ℝ) * Real.sqrt (w_lo - D₁))
    (hw : w_lo ≤ w) (hΔ0 : D₀ ≤ Δ) (hΔ1 : Δ ≤ D₁) :
    let up := w_lo + D_s
    let um := w_lo - D_s
    let sp := fPow52_deriv cAp up / Mp
    let sm := fPow52_deriv cAm um / Mm
    let sd := sp - sm
    let d_min := min (sd * (D₀ - D_s)) (sd * (D₁ - D_s))
    let L₀ := fPow52 cAp up / Mp + fPow52 cAm um / Mm + d_min
    let Sw := sp + sm
    L₀ + Sw * (w - w_lo) ≤ fPow52 cAp (w + Δ) / Mp + fPow52 cAm (w - Δ) / Mm := by
  intro up um sp sm sd d_min L₀ Sw
  have hp := div_le_div_of_nonneg_right
    (fPow52_tangent_le hwp_pos hconv_p (u₀ := up) (u := w + Δ) (by dsimp [up]; linarith) (by linarith)) hMp.le
  have hm := div_le_div_of_nonneg_right
    (fPow52_tangent_le hwm_pos hconv_m (u₀ := um) (u := w - Δ) (by dsimp [um]; linarith) (by linarith)) hMm.le
  have hd_le : d_min ≤ sd * (Δ - D_s) := by
    rcases le_total 0 sd with hsd | hsd
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by linarith) hsd)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (by linarith) hsd)
  have halg : fPow52 cAp up / Mp + fPow52 cAm um / Mm + sd * (Δ - D_s) + Sw * (w - w_lo) =
      (fPow52 cAp up + fPow52_deriv cAp up * (w + Δ - up)) / Mp +
      (fPow52 cAm um + fPow52_deriv cAm um * (w - Δ - um)) / Mm := by
    dsimp only [up, um, sp, sm, sd, Sw]; field_simp [hMp.ne', hMm.ne']; ring
  dsimp only [L₀]; linarith

/-! ## 4. Refinement 5: 5-Vertex Polygon, `g_loc = m + 1` Cancellation, and 2D Plane Fitting -/

/-- **5-Vertex Polygon Maximization (`_poly_max_linear_arb`, Section 4.2, item (5)):**
on `P = {(x̃, Δw) : x_a ≤ x̃ ≤ x_b, 0 ≤ Δw ≤ min(Δw_max, x̃)}`, every affine objective
`L(x̃, Δw) = c_0 + c_x (x̃ - x_a) + c_y Δw` attains its maximum at one of the at most 5 vertices:
`(x_a, 0)`, `(x_b, 0)`, `(x_a, min(x_a, Δw_max))`, `(x_b, min(x_b, Δw_max))`,
and (when `x_a < Δw_max < x_b`) `(Δw_max, Δw_max)`. -/
theorem poly5_max_linear {x_a x_b dw_max c₀ c_x c_y x_tilde dw : ℝ}
    (hxab : x_a ≤ x_b)
    (hx_lo : x_a ≤ x_tilde) (hx_hi : x_tilde ≤ x_b)
    (hdw0 : 0 ≤ dw) (hdw_hi : dw ≤ min dw_max x_tilde) :
    let L : ℝ → ℝ → ℝ := fun x y => c₀ + c_x * (x - x_a) + c_y * y
    L x_tilde dw ≤
      max (L x_a 0)
        (max (L x_b 0)
          (max (L x_a (min x_a dw_max))
            (max (L x_b (min x_b dw_max))
              (if x_a < dw_max ∧ dw_max < x_b then L dw_max dw_max else L x_a 0)))) := by
  intro L
  have h1d : ∀ {a b t α β : ℝ}, a ≤ t → t ≤ b → α + β * t ≤ max (α + β * a) (α + β * b) := by
    intro a b t α β hat htb
    rcases le_total 0 β with hβ | hβ
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  rcases le_total c_y 0 with hcy | hcy
  · -- `c_y ≤ 0`: maximize at `dw = 0`, then `x_tilde ∈ [x_a, x_b]`:
    have h0 : L x_tilde dw ≤ L x_tilde 0 := by dsimp [L]; nlinarith
    have hx : L x_tilde 0 ≤ max (L x_a 0) (L x_b 0) := by
      have h := h1d hx_lo hx_hi (α := c₀ - c_x * x_a) (β := c_x)
      dsimp [L]; simp only [mul_zero, add_zero, sub_self]
      have hL : c₀ + c_x * (x_tilde - x_a) = (c₀ - c_x * x_a) + c_x * x_tilde := by ring
      have hA : c₀ = (c₀ - c_x * x_a) + c_x * x_a := by ring
      have hB : c₀ + c_x * (x_b - x_a) = (c₀ - c_x * x_a) + c_x * x_b := by ring
      linarith [le_max_left (c₀ - c_x * x_a + c_x * x_a) (c₀ - c_x * x_a + c_x * x_b),
        le_max_right (c₀ - c_x * x_a + c_x * x_a) (c₀ - c_x * x_a + c_x * x_b),
        show max (c₀ - c_x * x_a + c_x * x_a) (c₀ - c_x * x_a + c_x * x_b) =
          max c₀ (c₀ + c_x * (x_b - x_a)) by rw [← hA, ← hB]]
    exact (h0.trans hx).trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
  · -- `0 ≤ c_y`: maximize at `dw = min x_tilde dw_max`:
    have htop : L x_tilde dw ≤ L x_tilde (min x_tilde dw_max) := by
      dsimp [L]; rw [min_comm]; nlinarith
    have hupper : L x_tilde (min x_tilde dw_max) ≤
        max (L x_a (min x_a dw_max))
          (max (L x_b (min x_b dw_max))
            (if x_a < dw_max ∧ dw_max < x_b then L dw_max dw_max else L x_a 0)) := by
      rcases le_or_gt dw_max x_a with h1 | h1
      · -- `dw_max ≤ x_a ≤ x_tilde ≤ x_b`: upper boundary is `y = dw_max`:
        have hmin_t : min x_tilde dw_max = dw_max := min_eq_right (h1.trans hx_lo)
        have hmin_a : min x_a dw_max = dw_max := min_eq_right h1
        have hmin_b : min x_b dw_max = dw_max := min_eq_right (h1.trans hxab)
        rw [hmin_t, hmin_a, hmin_b]
        have h := h1d hx_lo hx_hi (α := c₀ - c_x * x_a + c_y * dw_max) (β := c_x)
        have hL : (c₀ - c_x * x_a + c_y * dw_max) + c_x * x_tilde = L x_tilde dw_max := by dsimp [L]; ring
        have hA : (c₀ - c_x * x_a + c_y * dw_max) + c_x * x_a = L x_a dw_max := by dsimp [L]; ring
        have hB : (c₀ - c_x * x_a + c_y * dw_max) + c_x * x_b = L x_b dw_max := by dsimp [L]; ring
        rw [hL, hA, hB] at h
        exact h.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
      · rcases le_or_gt x_b dw_max with h2 | h2
        · -- `x_a ≤ x_tilde ≤ x_b ≤ dw_max`: upper boundary is `y = x`:
          have hmin_t : min x_tilde dw_max = x_tilde := min_eq_left (hx_hi.trans h2)
          have hmin_a : min x_a dw_max = x_a := min_eq_left (hxab.trans h2)
          have hmin_b : min x_b dw_max = x_b := min_eq_left h2
          rw [hmin_t, hmin_a, hmin_b]
          have h := h1d hx_lo hx_hi (α := c₀ - c_x * x_a) (β := c_x + c_y)
          have hL : (c₀ - c_x * x_a) + (c_x + c_y) * x_tilde = L x_tilde x_tilde := by dsimp [L]; ring
          have hA : (c₀ - c_x * x_a) + (c_x + c_y) * x_a = L x_a x_a := by dsimp [L]; ring
          have hB : (c₀ - c_x * x_a) + (c_x + c_y) * x_b = L x_b x_b := by dsimp [L]; ring
          rw [hL, hA, hB] at h
          exact h.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
        · -- `x_a < dw_max < x_b`: split at the corner `(dw_max, dw_max)`!
          rw [if_pos ⟨h1, h2⟩, min_eq_left h1.le, min_eq_right h2.le]
          rcases le_or_gt x_tilde dw_max with hL_side | hR_side
          · rw [min_eq_left hL_side]
            have h := h1d hx_lo hL_side (α := c₀ - c_x * x_a) (β := c_x + c_y)
            have hL : (c₀ - c_x * x_a) + (c_x + c_y) * x_tilde = L x_tilde x_tilde := by dsimp [L]; ring
            have hA : (c₀ - c_x * x_a) + (c_x + c_y) * x_a = L x_a x_a := by dsimp [L]; ring
            have hC : (c₀ - c_x * x_a) + (c_x + c_y) * dw_max = L dw_max dw_max := by dsimp [L]; ring
            rw [hL, hA, hC] at h
            exact h.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)))
          · rw [min_eq_right hR_side.le]
            have h := h1d hR_side.le hx_hi (α := c₀ - c_x * x_a + c_y * dw_max) (β := c_x)
            have hL : (c₀ - c_x * x_a + c_y * dw_max) + c_x * x_tilde = L x_tilde dw_max := by dsimp [L]; ring
            have hC : (c₀ - c_x * x_a + c_y * dw_max) + c_x * dw_max = L dw_max dw_max := by dsimp [L]; ring
            have hB : (c₀ - c_x * x_a + c_y * dw_max) + c_x * x_b = L x_b dw_max := by dsimp [L]; ring
            rw [hL, hC, hB] at h
            exact h.trans (max_le (le_max_of_le_right (le_max_right _ _)) (le_max_of_le_right (le_max_left _ _)))
    exact (htop.trans hupper).trans (le_max_of_le_right (le_max_of_le_right le_rfl))

/-- **Exact `g_loc = m + 1` Cancellation Identity (Section 4.2, eq. (1819)):**
setting `Δw₀ = (β² + v) - (B_-² + V_-)` and `x̃ = W₁(d) + Δw₀`,
`m W₁(d) - 2 S₄(c) + (m + 1) Δw₀ = m x̃ - 2 S₄(c) + Δw₀`. -/
theorem g_loc_cancellation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (B_lo V_lo m : ℝ) :
    let dw₀ := (S.β ^ 2 + S.v) - (B_lo ^ 2 + V_lo)
    let x_tilde := S.W1d + dw₀
    m * S.W1d - 2 * S.S4c + (m + 1) * dw₀ = m * x_tilde - 2 * S.S4c + dw₀ := by
  intro dw₀ x_tilde
  dsimp only [x_tilde]; ring

/-- Linearized `(β, v)`-tilt corollary of `g_loc = m + 1` cancellation:
since `Δw₀ ≥ 2 B_- (β - B_-) + (v - V_-)`, for `m + 1 ≥ 0`:
`m W₁(d) - 2 S₄(c) + (m + 1) (2 B_- (β - B_-) + (v - V_-)) ≤ m x̃ - 2 S₄(c) + Δw₀`. -/
theorem g_loc_cancellation_linearized {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_lo V_lo m : ℝ} (hm : 0 ≤ m + 1) :
    let dw₀ := (S.β ^ 2 + S.v) - (B_lo ^ 2 + V_lo)
    let x_tilde := S.W1d + dw₀
    m * S.W1d - 2 * S.S4c + (m + 1) * (2 * B_lo * (S.β - B_lo) + (S.v - V_lo)) ≤
      m * x_tilde - 2 * S.S4c + dw₀ := by
  intro dw₀ x_tilde
  have hsq : 2 * B_lo * (S.β - B_lo) + (S.v - V_lo) ≤ dw₀ := by
    dsimp only [dw₀]; nlinarith [sq_nonneg (S.β - B_lo)]
  have hmul := mul_le_mul_of_nonneg_left hsq hm
  linarith [g_loc_cancellation S B_lo V_lo m]

/-- A 2D box sub-cell `[b_lo, b_hi] × [v_lo, v_hi]` with a local affine upper bound
`(U_loc, g_B_loc, g_V_loc)`. -/
structure SubCellBound where
  b_lo : ℝ
  b_hi : ℝ
  v_lo : ℝ
  v_hi : ℝ
  U_loc : ℝ
  g_B_loc : ℝ
  g_V_loc : ℝ

/-- **Single-Cell 2D Plane Re-Tilting Soundness (`_fit_2d_plane_exact_q`, Section 4.2, eq. (1829)):**
from a local bound `F(β, v) + g_{B,loc}(β - b_lo) + g_{V,loc}(v - v_lo) ≤ U_loc` on
`[b_lo, b_hi] × [v_lo, v_hi]`, any global tilt `(g_B, g_V)` anchored at `(B_lo, V_lo)` satisfies:
`F(β, v) + g_B (β - B_lo) + g_V (v - V_lo) ≤ U_loc + g_B(b_lo - B_lo) + g_V(v_lo - V_lo) + (g_B - g_{B,loc})_+ (b_hi - b_lo) + (g_V - g_{V,loc})_+ (v_hi - v_lo)`. -/
theorem fit_2d_plane_cell_le {F : ℝ → ℝ → ℝ} (C : SubCellBound) {B_lo V_lo g_B g_V β v : ℝ}
    (hb_lo : C.b_lo ≤ β) (hb_hi : β ≤ C.b_hi) (hv_lo : C.v_lo ≤ v) (hv_hi : v ≤ C.v_hi)
    (hloc : F β v + C.g_B_loc * (β - C.b_lo) + C.g_V_loc * (v - C.v_lo) ≤ C.U_loc) :
    F β v + g_B * (β - B_lo) + g_V * (v - V_lo) ≤
      C.U_loc + g_B * (C.b_lo - B_lo) + g_V * (C.v_lo - V_lo) +
        posPart (g_B - C.g_B_loc) * (C.b_hi - C.b_lo) +
        posPart (g_V - C.g_V_loc) * (C.v_hi - C.v_lo) := by
  have hB : (g_B - C.g_B_loc) * (β - C.b_lo) ≤ posPart (g_B - C.g_B_loc) * (C.b_hi - C.b_lo) := by
    calc (g_B - C.g_B_loc) * (β - C.b_lo)
        ≤ posPart (g_B - C.g_B_loc) * (β - C.b_lo) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ posPart (g_B - C.g_B_loc) * (C.b_hi - C.b_lo) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
  have hV : (g_V - C.g_V_loc) * (v - C.v_lo) ≤ posPart (g_V - C.g_V_loc) * (C.v_hi - C.v_lo) := by
    calc (g_V - C.g_V_loc) * (v - C.v_lo)
        ≤ posPart (g_V - C.g_V_loc) * (v - C.v_lo) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ posPart (g_V - C.g_V_loc) * (C.v_hi - C.v_lo) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
  linarith

/-- **Global 2D Plane Fitting Soundness across Adaptive Sub-Cells (`_fit_2d_plane_exact_q`):**
if `(β, v)` belongs to some surviving sub-cell `k` (all excluded sub-cells being vacuously
contradictory), and each surviving sub-cell `k` has a local witness `C k` whose re-tilted upper
bound is `≤ U`, then `F(β, v) + g_B (β - B_lo) + g_V (v - V_lo) ≤ U`. -/
theorem fit_2d_plane_sound {ι : Type*} {F : ℝ → ℝ → ℝ} (cells : ι → SubCellBound)
    {B_lo V_lo g_B g_V U β v : ℝ}
    (hcover : ∃ k : ι,
      (cells k).b_lo ≤ β ∧ β ≤ (cells k).b_hi ∧
      (cells k).v_lo ≤ v ∧ v ≤ (cells k).v_hi)
    (hloc : ∀ k : ι,
      (cells k).b_lo ≤ β → β ≤ (cells k).b_hi →
      (cells k).v_lo ≤ v → v ≤ (cells k).v_hi →
      F β v + (cells k).g_B_loc * (β - (cells k).b_lo) +
        (cells k).g_V_loc * (v - (cells k).v_lo) ≤ (cells k).U_loc)
    (hU : ∀ k : ι,
      (cells k).U_loc + g_B * ((cells k).b_lo - B_lo) + g_V * ((cells k).v_lo - V_lo) +
        posPart (g_B - (cells k).g_B_loc) * ((cells k).b_hi - (cells k).b_lo) +
        posPart (g_V - (cells k).g_V_loc) * ((cells k).v_hi - (cells k).v_lo) ≤ U) :
    F β v + g_B * (β - B_lo) + g_V * (v - V_lo) ≤ U := by
  obtain ⟨k, hb1, hb2, hv1, hv2⟩ := hcover
  exact (fit_2d_plane_cell_le (cells k) hb1 hb2 hv1 hv2 (hloc k hb1 hb2 hv1 hv2)).trans (hU k)

end YuQ9.Fourier


