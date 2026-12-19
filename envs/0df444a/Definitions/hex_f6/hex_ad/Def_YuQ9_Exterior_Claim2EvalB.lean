-- Prove2me | Definitions.hex_f6.hex_ad.Def_YuQ9_Exterior_Claim2EvalB
-- name    : YuQ9_Exterior_Claim2EvalB
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T15:26:38.362231+00:00
-- url     : https://prove2.me/theorems/f6ad5019-898b-5498-8583-8d2466a2b0ba
-- title:
--   Upstream lift: YuQ9.Exterior.Claim2Eval
-- statement:
--   Verbatim lift of the upstream file YuQ9.Exterior.Claim2Eval from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Evaluate a polynomial `c_0 + c_1 x + ...` given coefficients from highest degree down. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Mathlib
import Definitions.hex_26.hex_ff.Def_QStab_Stage2_Cont_Cert_Checker
import Definitions.hex_37.hex_4e.Def_QStab_Stage2_Cont_Defs
import Definitions.hex_9d.hex_f6.Def_YuQ9_Base97_Equalities
import Definitions.hex_c4.hex_94.Def_YuQ9_Exterior_Claim1Eval


/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim2Eval`: Pure-Kernel Ball96Ext Checks for Claim 2 (Proposition 2.2)

Pure `Init` + `YuQ9.Cert.Ball96Ext` + `YuQ9.Exterior.Claim1Eval` (ZERO Mathlib imports) so all
interval checks run via `decide +kernel` at GMP speed:
* Uniform upper bounds `K_4 ≤ 6`, `K_6 ≤ 37`, `K_8 ≤ 205` on `(E[L^m]_ub - 1) / e` and
  `M_4 ≤ 8`, `M_6 ≤ 51`, `M_8 ≤ 430` on `M_m(β, v) / √e`, certified over:
  - Region 1 (`β ∈ [1/2, 1]`, nonsingular `(η, t) ∈ [0, 1/2] × [0, 1]` via `8 × 8 = 64` boxes),
  - Region 2 (`β ∈ [0, 1/2]`, `10` Table-2 intervals `[k/20, (k+1)/20]`, one box each).
* Final weighted combination check at `ρ = 3/20`:
  `126 * contrib_4 + 84 * contrib_6 + 9 * contrib_8 < 36`.
-/

namespace YuQ9.Exterior.Claim2Eval

open YuHalf.Cert
open YuQ9.Exterior.Claim1Eval

/-! ## Certified Rational Caps `K_m`, `M_m` -/

def K4Cap : Nat := 6
def K6Cap : Nat := 37
def K8Cap : Nat := 205

def M4Cap : Nat := 8
def M6Cap : Nat := 51
def M8Cap : Nat := 430

/-! ## Square-Root Constants for Odd Double Factorials -/

def sqrt2B : B := B.sqrt B.two
def sqrt15B : B := B.sqrt (B.ofInt 15)
def sqrt105B : B := B.sqrt (B.ofInt 105)
def sqrt945B : B := B.sqrt (B.ofInt 945)
def sqrt10395B : B := B.sqrt (B.ofInt 10395)
def sqrt135135B : B := B.sqrt (B.ofInt 135135)

/-! ## Helper: Horner Evaluation in `t` and `η` -/

/-- Evaluate a polynomial `c_0 + c_1 x + ...` given coefficients from highest degree down. -/
def hornerInt (x : B) (cs : List Int) : B :=
  cs.foldl (fun acc c => B.add (B.mul acc x) (B.ofInt c)) B.zero

/-- Evaluate a polynomial `p_0 + p_1 x + ...` given ball coefficients from highest degree down. -/
def hornerB (x : B) (cs : List B) : B :=
  cs.foldl (fun acc c => B.add (B.mul acc x) c) B.zero

/-! ## Region 1 (`β ∈ [1/2, 1]`, `η = 1 - β ∈ [0, 1/2]`, `v = t η`, `t ∈ [0, 1]`) -/

/-- Exact quotient polynomial `((1 - η)^4 + 6 (1 - η)^2 (t η) + 3 (t η)^2 - 1) / η`. -/
def quotPoly4B (eta t : B) : B :=
  hornerB eta [
    B.one,
    hornerInt t [6, -4],
    hornerInt t [3, -12, 6],
    hornerInt t [6, -4]
  ]

/-- Exact quotient polynomial `((1 - η)^6 + 15 (1 - η)^4 (t η) + 45 (1 - η)^2 (t η)^2 + 15 (t η)^3 - 1) / η`. -/
def quotPoly6B (eta t : B) : B :=
  hornerB eta [
    B.one,
    hornerInt t [15, -6],
    hornerInt t [45, -60, 15],
    hornerInt t [15, -90, 90, -20],
    hornerInt t [45, -60, 15],
    hornerInt t [15, -6]
  ]

/-- Exact quotient polynomial `(E[L^8]_ub - 1) / η` at `b = 1 - η`, `v = t η`. -/
def quotPoly8B (eta t : B) : B :=
  hornerB eta [
    B.one,
    hornerInt t [28, -8],
    hornerInt t [210, -168, 28],
    hornerInt t [420, -840, 420, -56],
    hornerInt t [105, -840, 1260, -560, 70],
    hornerInt t [420, -840, 420, -56],
    hornerInt t [210, -168, 28],
    hornerInt t [28, -8]
  ]

/-- Cross-term numerator `M_4 / √e` on Region 1:
`(3 (1 - η) √2 · t √η + √15 · t √t · η) / √(2 - t - η)`. -/
def M4Reg1B (eta t : B) : B :=
  let b := B.sub B.one eta
  let se := B.sqrtNonneg eta
  let st := B.sqrtNonneg t
  let sd := B.sqrt (B.sub (B.sub B.two t) eta)
  let t2 := B.mul (B.mul (B.mul B.three b) sqrt2B) (B.mul t se)
  let t3 := B.mul sqrt15B (B.mul (B.mul t st) eta)
  B.div (B.add t2 t3) sd

/-- Cross-term numerator `M_6 / √e` on Region 1. -/
def M6Reg1B (eta t : B) : B :=
  let b := B.sub B.one eta
  let b2 := B.sq b
  let b3 := B.mul b2 b
  let se := B.sqrtNonneg eta
  let st := B.sqrtNonneg t
  let t2 := B.sq t
  let e2 := B.sq eta
  let sd := B.sqrt (B.sub (B.sub B.two t) eta)
  let s2 := B.mul (B.mul (B.mul (B.ofInt 10) b3) sqrt2B) (B.mul t se)
  let s3 := B.mul (B.mul (B.mul (B.ofInt 10) b2) sqrt15B) (B.mul (B.mul t st) eta)
  let s4 := B.mul (B.mul (B.mul B.five b) sqrt105B) (B.mul t2 (B.mul eta se))
  let s5 := B.mul sqrt945B (B.mul (B.mul t2 st) e2)
  B.div (B.add (B.add (B.add s2 s3) s4) s5) sd

/-- Cross-term numerator `M_8 / √e` on Region 1. -/
def M8Reg1B (eta t : B) : B :=
  let b := B.sub B.one eta
  let b2 := B.sq b
  let b3 := B.mul b2 b
  let b4 := B.sq b2
  let b5 := B.mul b4 b
  let se := B.sqrtNonneg eta
  let st := B.sqrtNonneg t
  let t2 := B.sq t
  let t3 := B.mul t2 t
  let e2 := B.sq eta
  let e3 := B.mul e2 eta
  let sd := B.sqrt (B.sub (B.sub B.two t) eta)
  let s2 := B.mul (B.mul (B.mul (B.ofInt 21) b5) sqrt2B) (B.mul t se)
  let s3 := B.mul (B.mul (B.mul (B.ofInt 35) b4) sqrt15B) (B.mul (B.mul t st) eta)
  let s4 := B.mul (B.mul (B.mul (B.ofInt 35) b3) sqrt105B) (B.mul t2 (B.mul eta se))
  let s5 := B.mul (B.mul (B.mul (B.ofInt 21) b2) sqrt945B) (B.mul (B.mul t2 st) e2)
  let s6 := B.mul (B.mul (B.mul (B.ofInt 7) b) sqrt10395B) (B.mul t3 (B.mul e2 se))
  let s7 := B.mul sqrt135135B (B.mul (B.mul t3 st) e3)
  B.div (B.add (B.add (B.add (B.add (B.add s2 s3) s4) s5) s6) s7) sd

/-- Check one Region-1 box `(ie, it) ∈ Fin 8 × Fin 8` covering
`η ∈ [ie/16, (ie+1)/16]` and `t ∈ [it/8, (it+1)/8]`. -/
def checkReg1Box (ie it : Fin 8) : Bool :=
  let eta := B.hull (B.ofRat (Int.ofNat ie.val) 16) (B.ofRat (Int.ofNat (ie.val + 1)) 16)
  let t := B.hull (B.ofRat (Int.ofNat it.val) 8) (B.ofRat (Int.ofNat (it.val + 1)) 8)
  let denom := B.sub (B.sub B.two t) eta
  let k4 := B.le (B.div (quotPoly4B eta t) denom) (B.ofInt (Int.ofNat K4Cap))
  let k6 := B.le (B.div (quotPoly6B eta t) denom) (B.ofInt (Int.ofNat K6Cap))
  let k8 := B.le (B.div (quotPoly8B eta t) denom) (B.ofInt (Int.ofNat K8Cap))
  let m4 := B.le (M4Reg1B eta t) (B.ofInt (Int.ofNat M4Cap))
  let m6 := B.le (M6Reg1B eta t) (B.ofInt (Int.ofNat M6Cap))
  let m8 := B.le (M8Reg1B eta t) (B.ofInt (Int.ofNat M8Cap))
  band k4 (band k6 (band k8 (band m4 (band m6 m8))))

theorem checkReg1_ok : ∀ ie it : Fin 8, checkReg1Box ie it = true := by
  decide +kernel

/-! ## Region 2 (`β ∈ [0, 1/2]`, 10 Table-2 Pieces `[k/20, (k+1)/20]`) -/

/-- Exact rational numerator `vMaxNum k` (over `400`) bounding `v ≤ min(1 - k/20, wCap - (k/20)²)`. -/
def vMaxNum (k : Fin 10) : Nat :=
  Nat.min (400 - 20 * k.val) (2 * table2CapNum k - k.val * k.val)

/-- `E[L^4]_ub(b, v) = b^4 + 6 b^2 v + 3 v^2`. -/
def ub4B (b v : B) : B :=
  let b2 := B.sq b
  B.add (B.add (B.sq b2) (B.mul (B.mul B.six b2) v)) (B.mul B.three (B.sq v))

/-- `E[L^6]_ub(b, v) = b^6 + 15 b^4 v + 45 b^2 v^2 + 15 v^3`. -/
def ub6B (b v : B) : B :=
  let b2 := B.sq b
  let b4 := B.sq b2
  let b6 := B.mul b4 b2
  let v2 := B.sq v
  let v3 := B.mul v2 v
  B.add (B.add (B.add b6 (B.mul (B.mul (B.ofInt 15) b4) v))
               (B.mul (B.mul (B.ofInt 45) b2) v2))
        (B.mul (B.ofInt 15) v3)

/-- `E[L^8]_ub(b, v) = b^8 + 28 b^6 v + 210 b^4 v^2 + 420 b^2 v^3 + 105 v^4`. -/
def ub8B (b v : B) : B :=
  let b2 := B.sq b
  let b4 := B.sq b2
  let b6 := B.mul b4 b2
  let b8 := B.sq b4
  let v2 := B.sq v
  let v3 := B.mul v2 v
  let v4 := B.sq v2
  B.add (B.add (B.add (B.add b8 (B.mul (B.mul (B.ofInt 28) b6) v))
                      (B.mul (B.mul (B.ofInt 210) b4) v2))
               (B.mul (B.mul (B.ofInt 420) b2) v3))
        (B.mul (B.ofInt 105) v4)

/-- Cross-term numerator `M_4(b, v)` on Region 2. -/
def M4NumB (b v : B) : B :=
  let sv := B.sqrtNonneg v
  B.add (B.mul (B.mul (B.mul B.three b) sqrt2B) v)
        (B.mul sqrt15B (B.mul v sv))

/-- Cross-term numerator `M_6(b, v)` on Region 2. -/
def M6NumB (b v : B) : B :=
  let b2 := B.sq b
  let b3 := B.mul b2 b
  let sv := B.sqrtNonneg v
  let v2 := B.sq v
  let s2 := B.mul (B.mul (B.mul (B.ofInt 10) b3) sqrt2B) v
  let s3 := B.mul (B.mul (B.mul (B.ofInt 10) b2) sqrt15B) (B.mul v sv)
  let s4 := B.mul (B.mul (B.mul B.five b) sqrt105B) v2
  let s5 := B.mul sqrt945B (B.mul v2 sv)
  B.add (B.add (B.add s2 s3) s4) s5

/-- Cross-term numerator `M_8(b, v)` on Region 2. -/
def M8NumB (b v : B) : B :=
  let b2 := B.sq b
  let b3 := B.mul b2 b
  let b4 := B.sq b2
  let b5 := B.mul b4 b
  let sv := B.sqrtNonneg v
  let v2 := B.sq v
  let v3 := B.mul v2 v
  let s2 := B.mul (B.mul (B.mul (B.ofInt 21) b5) sqrt2B) v
  let s3 := B.mul (B.mul (B.mul (B.ofInt 35) b4) sqrt15B) (B.mul v sv)
  let s4 := B.mul (B.mul (B.mul (B.ofInt 35) b3) sqrt105B) v2
  let s5 := B.mul (B.mul (B.mul (B.ofInt 21) b2) sqrt945B) (B.mul v2 sv)
  let s6 := B.mul (B.mul (B.mul (B.ofInt 7) b) sqrt10395B) v3
  let s7 := B.mul sqrt135135B (B.mul v3 sv)
  B.add (B.add (B.add (B.add (B.add s2 s3) s4) s5) s6) s7

/-- Check one Region-2 Table-2 piece `k : Fin 10`, covering `b ∈ [k/20, (k+1)/20]`,
`v ∈ [0, vMaxNum k / 400]`, and `e ∈ [(200 - table2CapNum k) / 200, 1]`. -/
def checkReg2Piece (k : Fin 10) : Bool :=
  let b := B.hull (B.ofRat (Int.ofNat k.val) 20) (B.ofRat (Int.ofNat (k.val + 1)) 20)
  let v := B.hull B.zero (B.ofRat (Int.ofNat (vMaxNum k)) 400)
  let epsLo := B.ofRat (Int.ofNat (200 - table2CapNum k)) 200
  let eps := B.hull epsLo B.one
  let se := B.sqrt epsLo
  let k4 := B.le (B.div (B.sub (ub4B b v) B.one) eps) (B.ofInt (Int.ofNat K4Cap))
  let k6 := B.le (B.div (B.sub (ub6B b v) B.one) eps) (B.ofInt (Int.ofNat K6Cap))
  let k8 := B.le (B.div (B.sub (ub8B b v) B.one) eps) (B.ofInt (Int.ofNat K8Cap))
  let m4 := B.le (B.div (M4NumB b v) se) (B.ofInt (Int.ofNat M4Cap))
  let m6 := B.le (B.div (M6NumB b v) se) (B.ofInt (Int.ofNat M6Cap))
  let m8 := B.le (B.div (M8NumB b v) se) (B.ofInt (Int.ofNat M8Cap))
  band k4 (band k6 (band k8 (band m4 (band m6 m8))))

theorem checkReg2_ok : ∀ k : Fin 10, checkReg2Piece k = true := by
  decide +kernel

/-! ## Step B: Final Combination Check at `r = 3/20` (`total < 36`) -/

def A4B : B := B.rpow B.three (B.ofRat 1 4)
def A6B : B := B.rpow (B.ofInt 15) (B.ofRat 1 6)
def A8B : B := B.rpow (B.ofInt 105) (B.ofRat 1 8)

def t3TermB (binom : Nat) (A : B) (m j : Nat) (r : B) : B :=
  B.mul (B.mul (B.ofInt (Int.ofNat binom)) (B.powNat A (m - j)))
        (B.mul (B.powNat (B.ofInt (Int.ofNat (m - 1))) j) (B.powNat r (m + j - 2)))

def contrib4B (r : B) : B :=
  let t1 := B.mul (B.ofInt (Int.ofNat K4Cap)) (B.powNat r 2)
  let t2 := B.mul (B.mul B.four (B.ofInt (Int.ofNat M4Cap))) (B.powNat r 4)
  let t3 := B.add (B.add (t3TermB 6 A4B 4 2 r) (t3TermB 4 A4B 4 3 r)) (t3TermB 1 A4B 4 4 r)
  B.div (B.add (B.add t1 t2) t3) (B.sub B.one (B.sq r))

def contrib6B (r : B) : B :=
  let t1 := B.mul (B.ofInt (Int.ofNat K6Cap)) (B.powNat r 4)
  let t2 := B.mul (B.mul B.six (B.ofInt (Int.ofNat M6Cap))) (B.powNat r 6)
  let t3 := B.add (B.add (B.add (B.add (t3TermB 15 A6B 6 2 r) (t3TermB 20 A6B 6 3 r))
                                (t3TermB 15 A6B 6 4 r))
                         (t3TermB 6 A6B 6 5 r))
                  (t3TermB 1 A6B 6 6 r)
  B.div (B.add (B.add t1 t2) t3) (B.sub B.one (B.sq r))

def contrib8B (r : B) : B :=
  let t1 := B.mul (B.ofInt (Int.ofNat K8Cap)) (B.powNat r 6)
  let t2 := B.mul (B.mul B.eight (B.ofInt (Int.ofNat M8Cap))) (B.powNat r 8)
  let t3 := B.add (B.add (B.add (B.add (B.add (B.add (t3TermB 28 A8B 8 2 r) (t3TermB 56 A8B 8 3 r))
                                              (t3TermB 70 A8B 8 4 r))
                                       (t3TermB 56 A8B 8 5 r))
                                (t3TermB 28 A8B 8 6 r))
                         (t3TermB 8 A8B 8 7 r))
                  (t3TermB 1 A8B 8 8 r)
  B.div (B.add (B.add t1 t2) t3) (B.sub B.one (B.sq r))

def checkTotalLt36 : Bool :=
  let r := B.ofRat 3 20
  let tot := B.add (B.add (B.mul (B.ofInt 126) (contrib4B r))
                          (B.mul (B.ofInt 84) (contrib6B r)))
                   (B.mul B.nine (contrib8B r))
  B.lt tot (B.ofInt 36)

theorem checkTotalLt36_ok : checkTotalLt36 = true := by
  decide +kernel

end YuQ9.Exterior.Claim2Eval


