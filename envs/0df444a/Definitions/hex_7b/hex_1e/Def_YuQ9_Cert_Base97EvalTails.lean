-- Prove2me | Definitions.hex_7b.hex_1e.Def_YuQ9_Cert_Base97EvalTails
-- name    : YuQ9_Cert_Base97EvalTails
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:14:52.527482+00:00
-- url     : https://prove2.me/theorems/7b1e9194-415f-5b3f-9aad-ffec7396b27a
-- title:
--   YuQ9.Cert.Base97EvalTails: verbatim lift of upstream YuQ9/Cert/Base97EvalTails.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Base97EvalTails.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 39 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 553-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_2d.hex_e9.Def_YuHalf_Cert_Ball96
import Definitions.hex_8e.hex_66.Def_YuQ9_Cert_Ball96Ext
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Base97EvalTails`: Pure-`Init` Tail RHS Evaluators (`EP3`, `Weven`, `exp_y`, `erf_lin`)

Pure Lean 4 core (`Init` + `YuHalf.Cert.Ball96` + `YuQ9.Cert.Ball96Ext` only — **ZERO Mathlib
imports**) providing exact rational pair arithmetic and 96-bit outward-rounded `Ball96Ext`
evaluators for all four analytic tail families used in the `q = 9` section certificate:

1. Exact `Int × Nat` rational pair helpers (`qValid`, `qLe`, `qLt`, `qEq`, `qAdd`, `qSub`,
   `qMul`, `qNeg`, `qToB`) and safe `[0, 1]` real power `rpow01Ball`.
2. **Cubic Eaton–Pinelis (`ep3RhsBall`)** matching `YuQ9.Tails.ep3Rhs`.
3. **Even-Degree Spectral Cap (`wevenCapBall`, `wevenRhsBall`, `wevenRow{1,2,3}RhsBall`)**
   matching `YuQ9.Tails.{weven_cap, weven_spectral_row1, weven_spectral_row2, weven_spectral_row3}`.
4. **Low-`β` Exponential Bounds (`expYUpperBall`, `expYLowerBall`)** matching
   `YuQ9.Tails.{exp_y_upper, exp_y_lower_u0, exp_y_zero_alpha}`.
5. **Low-`β` Self-Adjoint `erf` Regression Error (`erfLinErrBall`)** matching
   `YuQ9.Tails.{erf_lin_bound, erf_lin_bound_zero_alpha}` (Frullani shift + panel cover + tail).

Real-number soundness proofs live in `YuQ9/Cert/Base97SoundTails.lean`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.Base97Eval

open YuHalf.Cert

/-! ## 1. Exact `Int × Nat` Rational Pair Primitives -/

/-- Exact rational pair `(num, den)` representing `num / den` (valid when `0 < den`). -/
abbrev RatPair := Int × Nat

/-- Exact `a ≤ b` on `Int` using only kernel `Nat.ble`. -/
def intBle (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

/-- Exact `a < b` on `Int` using only kernel `Nat.blt`. -/
def intBlt (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.blt m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.blt n m

/-- Exact `a = b` on `Int` using only kernel `Nat.beq`. -/
def intBeq (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

/-- Positivity of denominator `0 < q.2`. -/
def qValid (q : RatPair) : Bool := Nat.blt 0 q.2

/-- Exact `x ≤ y` on `RatPair` (requires both denominators positive). -/
def qLe (x y : RatPair) : Bool :=
  band (qValid x) (band (qValid y)
    (intBle (Int.mul x.1 (Int.ofNat y.2)) (Int.mul y.1 (Int.ofNat x.2))))

/-- Exact `x < y` on `RatPair` (requires both denominators positive). -/
def qLt (x y : RatPair) : Bool :=
  band (qValid x) (band (qValid y)
    (intBlt (Int.mul x.1 (Int.ofNat y.2)) (Int.mul y.1 (Int.ofNat x.2))))

/-- Exact `x = y` on `RatPair` (requires both denominators positive). -/
def qEq (x y : RatPair) : Bool :=
  band (qValid x) (band (qValid y)
    (intBeq (Int.mul x.1 (Int.ofNat y.2)) (Int.mul y.1 (Int.ofNat x.2))))

/-- Exact rational sum `x + y`. -/
def qAdd (x y : RatPair) : RatPair :=
  (Int.add (Int.mul x.1 (Int.ofNat y.2)) (Int.mul y.1 (Int.ofNat x.2)), Nat.mul x.2 y.2)

/-- Exact rational difference `x - y`. -/
def qSub (x y : RatPair) : RatPair :=
  (Int.sub (Int.mul x.1 (Int.ofNat y.2)) (Int.mul y.1 (Int.ofNat x.2)), Nat.mul x.2 y.2)

/-- Exact rational product `x * y`. -/
def qMul (x y : RatPair) : RatPair :=
  (Int.mul x.1 y.1, Nat.mul x.2 y.2)

/-- Exact rational negation `-x`. -/
def qNeg (x : RatPair) : RatPair :=
  (Int.neg x.1, x.2)

/-- Convert a valid `RatPair` to a `Ball96` enclosure (`ok = false` if `den = 0`). -/
def qToB (q : RatPair) : B :=
  bsel (qValid q) (B.ofRat q.1 q.2) ⟨0, 0, false⟩

/-! ## 2. Shared Ball96Ext Helpers -/

/-- Gate a ball `a` by an extra validity flag `cond`. -/
def gateB (cond : Bool) (a : B) : B :=
  bsel cond a ⟨0, 0, false⟩

/-- Exact Stein–Khintchine rational constant `κ = 399 / 500` (`YuQ9.Base97.Stein.kappa`). -/
def kappaB : B := B.ofRat 399 500

/-- Safe `μ ^ e` on `[0, 1]` with `e > 0` (handles boundary endpoints `μ = 0` and `μ = 1`). -/
def rpow01Ball (muB eB : B) : B :=
  bsel (B.exactEq muB B.zero)
    (bsel (B.pos eB) ⟨B.cO, 0, band muB.ok eB.ok⟩ ⟨0, 0, false⟩)
    (bsel (B.exactEq muB B.one)
      ⟨Nat.add B.cO B.cS, 0, band muB.ok eB.ok⟩
      (B.rpow muB eB))

/-- Enclosure of `√(2 π) = √2 · √π`. -/
def sqrt2PiBall : B := B.mul B.sqrt2Ball B.sqrtPiBall

/-- Enclosure of standard normal density `φ(u) = exp(-u² / 2) / √(2 π)`. -/
def stdNormalPdfBall (uB : B) : B :=
  B.div (B.exp (B.scalePow2 (B.neg (B.sq uB)) (-1))) sqrt2PiBall

/-! ## 3. Cubic Eaton–Pinelis RHS Evaluator (`YuQ9.Tails.EP3`) -/

/-- Pure-`Init` `Ball96Ext` evaluator for the symmetric cubic Eaton–Pinelis RHS
`ep3Rhs t V_hi = 2 V_hi √V_hi ((u² + 2) φ(u) - u (u² + 3) Φ(-u))` (`u = t / √V_hi`),
matching `YuQ9.Tails.ep3Rhs` verbatim (with exact `V_hi = 0` branch). -/
def ep3RhsBall (tB vHiB : B) : B :=
  bsel (B.nonneg tB)
    (bsel (B.exactEq vHiB B.zero)
      ⟨B.cO, 0, band tB.ok vHiB.ok⟩
      (bsel (B.pos vHiB)
        (B.withStrict (B.sqrt vHiB) fun sv =>
         B.withStrict (B.div tB sv) fun u =>
         B.withStrict (B.sq u) fun u2 =>
         let phiU := stdNormalPdfBall u
         let tailU := B.PhiNeg u
         let inner := B.sub (B.mul (B.add u2 B.two) phiU)
                            (B.mul (B.mul u (B.add u2 B.three)) tailU)
         B.mul (B.scalePow2 (B.mul vHiB sv) 1) inner)
        ⟨0, 0, false⟩))
    ⟨0, 0, false⟩

/-! ## 4. Even-Degree Spectral Cap Evaluator (`YuQ9.Tails.Weven`) -/

/-- Canonical Peano–Stein–Fejér Khintchine ratio upper bound `α ≥ E[|Y|] / √v`
for `∀ i, |a_i| ≤ B_hi` and `V_lo ≤ v`, clamped to `≤ 1`. -/
def peanoSteinAlphaBall (bHiB vLoB : B) : B :=
  bsel (band (B.nonneg bHiB) (B.pos vLoB))
    (B.withStrict (B.div (B.sq bHiB) vLoB) fun d2 =>
      bsel (B.lt d2 B.one)
        (B.withStrict (B.sqrt (B.sub B.one d2)) fun sq =>
          let coeff := B.sub (B.inv (B.scalePow2 sq 1)) (B.ofRat 1 8)
          let rhs := B.mul B.sqrt2DivPiBall (B.add B.one (B.mul coeff d2))
          B.min B.one rhs)
        ⟨Nat.add B.cO B.cS, 0, band bHiB.ok vLoB.ok⟩)
    ⟨Nat.add B.cO B.cS, 0, band bHiB.ok vLoB.ok⟩

/-- Parametric `W_even(c)` upper-bound evaluator (Theorem 5.5, `YuQ9.Tails.weven_cap`),
taking any valid `σ > 0` and Khintchine ratio upper bound `α ≥ E[|Y|] / √v` (`0 ≤ α`).
Combines the Parseval cap `max 0 (1 - B_lo - V_lo)` with Theorem 5.5 via `B.min`. -/
def wevenCapBall (bLoB bHiB vLoB vHiB sigmaB alphaB : B) : B :=
  let okTriv := band (B.nonneg bLoB) (band (B.le bLoB bHiB) (band (B.nonneg vLoB) (B.le vLoB vHiB)))
  let triv := B.max B.zero (B.sub (B.sub B.one bLoB) vLoB)
  bsel okTriv
    (bsel (band (B.pos bHiB) (band (B.pos sigmaB) (band (B.nonneg alphaB) (B.pos vLoB))))
      (B.withStrict (B.scalePow2 (B.sq alphaB) (-2)) fun vStar =>
       let gMax :=
         bsel (B.le vStar vLoB)
           (B.sub (B.mul alphaB (B.sqrtNonneg vLoB)) vLoB)
           (bsel (B.le vHiB vStar)
             (B.sub (B.mul alphaB (B.sqrtNonneg vHiB)) vHiB)
             vStar)
       let t1 := B.div gMax (B.scalePow2 sigmaB 1)
       let t2 := B.div sigmaB (B.sqrt (B.add (B.sq sigmaB) vLoB))
       let t3 := B.scalePow2 (B.PhiNeg (B.div (B.mul B.halfPiBall sigmaB) bHiB)) 1
       B.min triv (B.add (B.add t1 t2) t3))
      ⟨triv.M, triv.R, band triv.ok (band bHiB.ok (band vHiB.ok (band sigmaB.ok alphaB.ok)))⟩)
    ⟨0, 0, false⟩

/-- Default box-uniform `W_even(c)` upper bound evaluator using `σ = max (1/4) (√V_lo)` and
Peano–Stein–Fejér `α` (`rHiB` validated in `[0, 1]` for downstream spectral rows). -/
def wevenRhsBall (bLoB bHiB vLoB vHiB rHiB : B) : B :=
  let okR := band (B.nonneg rHiB) (B.le rHiB B.one)
  let sigmaB := B.max (B.ofRat 1 4) (B.sqrtNonneg vLoB)
  let alphaB := peanoSteinAlphaBall bHiB vLoB
  gateB okR (wevenCapBall bLoB bHiB vLoB vHiB sigmaB alphaB)

/-- Weven Spectral Row 1 RHS: `r₀⁶ + (r₀⁴ - r₀⁶) W_ev` (`YuQ9.Tails.weven_spectral_row1`). -/
def wevenRow1RhsBall (r0B wevB : B) : B :=
  B.withStrict (B.powNat r0B 4) fun r4 =>
  B.withStrict (B.powNat r0B 6) fun r6 =>
  B.add r6 (B.mul (B.sub r4 r6) wevB)

/-- Weven Spectral Row 2 RHS: `r₀³ + (r₀² - r₀³) W_ev` (`YuQ9.Tails.weven_spectral_row2`). -/
def wevenRow2RhsBall (r0B wevB : B) : B :=
  B.withStrict (B.sq r0B) fun r2 =>
  B.withStrict (B.powNat r0B 3) fun r3 =>
  B.add r3 (B.mul (B.sub r2 r3) wevB)

/-- Weven Spectral Row 3 RHS: `(r₀⁴ - r₀⁵) W_ev` (`YuQ9.Tails.weven_spectral_row3`). -/
def wevenRow3RhsBall (r0B wevB : B) : B :=
  B.withStrict (B.powNat r0B 4) fun r4 =>
  B.withStrict (B.powNat r0B 5) fun r5 =>
  B.mul (B.sub r4 r5) wevB

/-! ## 5. Low-`β` Exponential Bounds (`YuQ9.Tails.LowBeta`, Part 1) -/

/-- Upper bound on `E[exp(-g Y²)]` matching `YuQ9.Tails.exp_y_upper` and `exp_y_zero_alpha`:
`min 1 (1 / √(1 + 2 g V_lo) + erfc(π / (4 α √g)))` (and exact `α = 0` branch). -/
def expYUpperBall (gB alphaB vLoB : B) : B :=
  let okDom := band (B.pos gB) (B.nonneg vLoB)
  bsel okDom
    (B.withStrict (B.inv (B.sqrt (B.add B.one (B.scalePow2 (B.mul gB vLoB) 1)))) fun main =>
      bsel (B.exactEq alphaB B.zero)
        (B.min B.one ⟨main.M, main.R, band main.ok alphaB.ok⟩)
        (bsel (B.pos alphaB)
          (let tail := B.erfc (B.div B.piBall (B.scalePow2 (B.mul alphaB (B.sqrt gB)) 2))
           B.min B.one (B.add main tail))
          ⟨0, 0, false⟩))
    ⟨0, 0, false⟩

/-- Canonical constant `c₀(5/4) = (-ln(cos(5/4)) - (5/4)² / 2) / (5/4)⁴` for `exp_y_lower_u0`. -/
def expYC0Ball : B :=
  let u0 := B.ofRat 5 4
  B.div (B.sub (B.neg (B.log (B.cos u0))) (B.scalePow2 (B.sq u0) (-1))) (B.powNat u0 4)

/-- Lower bound on `E[exp(-g Y²)]` matching `YuQ9.Tails.exp_y_lower_u0` and `exp_y_zero_alpha`:
`max 0 (1 / √(1 + 2 g V_hi) - 3 c₀ α² (2 g)² h_max - 2 erfc((5/4) / (2 α √g)))`. -/
def expYLowerBall (gB alphaB vLoB vHiB : B) : B :=
  let okDom := band (B.pos gB) (band (B.nonneg vLoB) (B.le vLoB vHiB))
  bsel okDom
    (B.withStrict (B.inv (B.sqrt (B.add B.one (B.scalePow2 (B.mul gB vHiB) 1)))) fun main =>
      bsel (B.exactEq alphaB B.zero)
        (B.max B.zero ⟨main.M, main.R, band main.ok (band alphaB.ok vLoB.ok)⟩)
        (bsel (B.pos alphaB)
          (B.withStrict (B.min vHiB (B.max vLoB (B.inv (B.mul B.three gB)))) fun vPk =>
           B.withStrict (B.add B.one (B.scalePow2 (B.mul gB vPk) 1)) fun dPk =>
           let hMax := B.div vPk (B.mul (B.sq dPk) (B.sqrt dPk))
           let corr := B.mul (B.mul (B.mul B.three expYC0Ball) (B.sq alphaB))
                             (B.mul (B.sq (B.scalePow2 gB 1)) hMax)
           let tail := B.scalePow2
             (B.erfc (B.div (B.ofRat 5 4) (B.scalePow2 (B.mul alphaB (B.sqrt gB)) 1))) 1
           B.max B.zero (B.sub (B.sub main corr) tail))
          ⟨0, 0, false⟩))
    ⟨0, 0, false⟩

/-! ## 6. Low-`β` Self-Adjoint `erf` Regression Error (`YuQ9.Tails.LowBeta`, Part 2) -/

/-- Matched Gaussian scale squared `γ²(β₀, r, v) = β₀² r² / (1 + 2 β₀² (1 - r²) v)`. -/
def gammaSqBall (beta0B rB vB : B) : B :=
  B.withStrict (B.sq beta0B) fun b2 =>
  B.withStrict (B.sq rB) fun r2 =>
  B.div (B.mul b2 r2) (B.add B.one (B.scalePow2 (B.mul (B.mul b2 (B.sub B.one r2)) vB) 1))

/-- Geometric-mean matched `erf` scale `β_* = (γ_min² γ_max²)^{1/4}`. -/
def betaStarBall (beta0B rLoB rHiB vLoB vHiB : B) : B :=
  B.sqrt (B.sqrt (B.mul (gammaSqBall beta0B rLoB vHiB) (gammaSqBall beta0B rHiB vLoB)))

/-- Plain Frullani shift error `ln(γ_max² / γ_min²) / (2 π)`. -/
def erfShiftPlainBall (beta0B rLoB rHiB vLoB vHiB : B) : B :=
  let gMin2 := gammaSqBall beta0B rLoB vHiB
  let gMax2 := gammaSqBall beta0B rHiB vLoB
  B.div (B.log (B.div gMax2 gMin2)) B.twoPiBall

/-- Refined Frullani shift error using `‖sin(w Y)‖₂ ≤ 1 / √2` on `w ≤ π / (4 α)`. -/
def erfShiftRefinedBall (beta0B rLoB rHiB vLoB vHiB alphaB : B) : B :=
  B.withStrict (gammaSqBall beta0B rLoB vHiB) fun gMin2 =>
  B.withStrict (gammaSqBall beta0B rHiB vLoB) fun gMax2 =>
  B.withStrict (B.div B.piBall (B.scalePow2 alphaB 2)) fun omS =>
  B.withStrict (B.div (B.sq omS) (B.scalePow2 gMax2 2)) fun a0Om2 =>
  B.withStrict (B.inv B.sqrt2Ball) fun invS2 =>
  let t1 := B.div (B.log (B.div gMax2 gMin2)) (B.mul (B.scalePow2 B.sqrt2Ball 1) B.piBall)
  let t2 := B.mul (B.sub B.one invS2) (B.div (B.exp (B.neg a0Om2)) (B.mul B.piBall a0Om2))
  B.add t1 t2

/-- Combined Frullani shift error `min(erfShiftPlain, erfShiftRefined)`. -/
def erfShiftBall (beta0B rLoB rHiB vLoB vHiB alphaB : B) : B :=
  B.min (erfShiftPlainBall beta0B rLoB rHiB vLoB vHiB)
        (erfShiftRefinedBall beta0B rLoB rHiB vLoB vHiB alphaB)

/-- Single panel upper bound matching `YuQ9.Tails.erfPanelTerm` on `[wa, wb]`.
When `isPosWa = true` (`0 < wa`) and `2 x₄ + E_A ≥ 25`, directly uses the trivial cap `2 / wa`
to avoid `exp` overflow while remaining an exact upper bound on `min(2 / wa, √rad)`. -/
def erfPanelTermBall (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB : B)
    (isPosWa : Bool) : B :=
  B.withStrict (B.sq beta0B) fun b2 =>
  B.withStrict (B.sq alphaB) fun a2 =>
  B.withStrict (B.sq a2) fun a4 =>
  B.withStrict (B.sq wbB) fun wb2 =>
  B.withStrict (B.mul (B.mul vHiB a2) (B.mul wb2 wbB)) fun s4w =>
  B.withStrict (B.mul (B.scalePow2 (B.mul cA4MaxB s4w) (-1)) wbB) fun x4 =>
  B.withStrict (B.mul (B.mul (B.mul kaB vHiB) a4) (B.powNat wb2 3)) fun ea =>
  B.withStrict (B.exp (B.neg (B.div (B.sq waB) (B.scalePow2 b2 2)))) fun gw =>
  B.withStrict (B.sub wbB waB) fun dw =>
  let ratio :=
    bsel (band isPosWa (B.le (B.ofInt 25) (B.add (B.scalePow2 x4 1) ea)))
      (B.div B.two waB)
      (B.withStrict (B.exp x4) fun ex4 =>
       B.withStrict (B.mul (B.mul vHiB a4) (B.sq wb2)) fun va4w4 =>
       let t1 := B.sq (B.mul (B.scalePow2 (B.mul cA4MaxB s4w) (-1)) ex4)
       let t2 := B.mul (B.exp (B.add (B.scalePow2 x4 1) ea)) (B.mul kaB va4w4)
       let t3 := B.mul (B.scalePow2 ex4 1) (B.mul kbB va4w4)
       let e0 := B.exp (B.neg (B.mul (B.mul omMinB vLoB) (B.sq waB)))
       let sqRad := B.sqrtNonneg (B.mul e0 (B.add (B.add t1 t2) t3))
       bsel isPosWa (B.min (B.div B.two waB) sqRad) sqRad)
  B.mul (B.mul gw dw) ratio

/-- Accumulate `erfPanelTermBall` over `k = 0 .. rem - 1` of the uniform `n`-panel partition
of `[0, W₁]` (`wa_k = (k / n) W₁`, `wb_k = ((k + 1) / n) W₁`). -/
def erfDiscUniformAux (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB : B) :
    Nat → B → B
  | 0, acc => acc
  | Nat.succ k, acc =>
    let waB := B.mul (B.ofInt (Int.ofNat k)) stepB
    let wbB := B.mul (B.ofInt (Int.ofNat (Nat.add k 1))) stepB
    let isPosWa := Nat.blt 0 k
    B.withStrict (erfPanelTermBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB isPosWa)
      fun term =>
      B.withStrict (B.add acc term) fun acc' =>
      erfDiscUniformAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB k acc'

/-- Total uniform `n`-panel discretization error `(2 / π) ∑_{k=0}^{n-1} erfPanelTerm`. -/
def erfDiscUniformBall (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B : B)
    (nPanels : Nat) : B :=
  bsel (Nat.blt 0 nPanels)
    (B.withStrict (B.div w1B (B.ofInt (Int.ofNat nPanels))) fun stepB =>
     let sumB := erfDiscUniformAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB nPanels B.zero
     B.mul (B.div B.two B.piBall) sumB)
    ⟨0, 0, false⟩

/-- High-frequency tail error `(8 β₀² / (π Ω_cut²)) exp(-Ω_cut² / (4 β₀²))`
matching `YuQ9.Tails.erfTailBound`. -/
def erfTailBall (beta0B omCutB : B) : B :=
  B.withStrict (B.sq beta0B) fun b2 =>
  B.withStrict (B.sq omCutB) fun w2 =>
  B.mul (B.div (B.scalePow2 b2 3) (B.mul B.piBall w2))
        (B.exp (B.neg (B.div w2 (B.scalePow2 b2 2))))

/-- Uniform `r ∈ [r_lo, r_hi]` remainder constants `(cA4Max, KA, KB)` and validity flag
matching all hypotheses of `YuQ9.Tails.erf_lin_bound`. -/
def erfLinUniformConsts (rLoB rHiB u1B : B) : Bool × B × B × B :=
  let rIv := B.hull rLoB rHiB
  let r2Iv := B.sq rIv
  let omIv := B.sub B.one r2Iv
  let u12 := B.sq u1B
  let okU1 := band (B.pos u1B) (B.pos (B.sub B.one (B.div u12 B.three)))
  let poly6 := B.add B.one (B.add (B.mul (B.ofInt 10) r2Iv) (B.mul B.five (B.sq r2Iv)))
  let okA46 := B.le (B.mul poly6 u12) (B.mul (B.ofInt 30) (B.add B.one (B.mul B.three r2Iv)))
  let a2Iv := B.scalePow2 omIv (-1)
  let yIv := B.mul a2Iv u12
  let okY := B.lt yIv B.one
  let cA4Iv := B.div (B.mul omIv (B.sub (B.mul B.three r2Iv) B.one)) B.six
  let cA4MaxB := cA4Iv.absMax
  let kaIv := B.sub
    (B.add (B.mul omIv (B.sub (B.div u12 (B.ofInt 315)) (B.ofRat 2 45)))
           (B.div (B.sq omIv) B.three))
    (B.mul (B.div (B.powNat omIv 3) B.three) (B.powNat (B.sub B.one (B.div u12 B.three)) 3))
  let kaMaxB := B.max B.zero kaIv.upperBall
  let a4Iv := B.div (B.mul omIv (B.add B.one (B.mul B.three r2Iv))) (B.ofInt 24)
  let a6Iv := B.div (B.mul omIv poly6) (B.ofInt 720)
  let kbIv := B.add
    (B.add
      (B.add (B.sub a6Iv (B.mul a2Iv a4Iv))
             (B.mul (B.scalePow2 (B.add (B.sq a4Iv) (B.scalePow2 (B.mul a2Iv a6Iv) 1)) (-1)) u12))
      (B.mul (B.scalePow2 (B.sq a6Iv) (-1)) (B.powNat u12 3)))
    (B.div (B.powNat a2Iv 3) (B.mul B.three (B.sub B.one yIv)))
  let kbMaxB := B.max B.zero kbIv.upperBall
  let okAll := band okU1 (band okA46 (band okY (band cA4MaxB.ok (band kaMaxB.ok kbMaxB.ok))))
  (okAll, cA4MaxB, kaMaxB, kbMaxB)

/-- Full certified `Ball96Ext` upper bound for `|E[T_r c · erf(β₀ Y) - c · erf(β_* Y)]|`
matching `YuQ9.Tails.erf_lin_bound` and `erf_lin_bound_zero_alpha` verbatim
(Frullani shift + uniform `nPanels`-panel discretization + high-frequency tail). -/
def erfLinErrBall (beta0B rLoB rHiB bLoB alphaB vLoB vHiB : B)
    (u1B : B := B.ofRat 11 10) (nPanels : Nat := 32) : B :=
  let okBase := band (B.pos beta0B)
    (band (B.pos rLoB)
      (band (B.le rLoB rHiB)
        (band (B.lt rHiB B.one)
          (band (B.le bLoB B.one)
            (band (B.nonneg vLoB) (B.le vLoB vHiB))))))
  bsel okBase
    (B.withStrict (B.sqrtNonneg (B.sub B.one bLoB)) fun cNorm =>
      bsel (B.exactEq alphaB B.zero)
        (B.mul cNorm (B.mul (B.inv B.sqrt2Ball) (erfShiftPlainBall beta0B rLoB rHiB vLoB vHiB)))
        (bsel (B.pos alphaB)
          (match erfLinUniformConsts rLoB rHiB u1B with
           | (okC, cA4MaxB, kaB, kbB) =>
             bsel okC
               (B.withStrict (B.div u1B alphaB) fun w1B =>
                B.withStrict (B.sub B.one (B.sq rHiB)) fun omMinB =>
                B.withStrict (erfShiftBall beta0B rLoB rHiB vLoB vHiB alphaB) fun eShift =>
                B.withStrict (erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels) fun eDisc =>
                B.withStrict (erfTailBall beta0B w1B) fun eTail =>
                B.mul cNorm (B.add (B.add eShift eDisc) eTail))
               ⟨0, 0, false⟩)
          ⟨0, 0, false⟩))
    ⟨0, 0, false⟩

end YuQ9.Cert.Base97Eval


