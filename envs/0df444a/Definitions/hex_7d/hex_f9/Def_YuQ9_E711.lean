-- Prove2me | Definitions.hex_7d.hex_f9.Def_YuQ9_E711
-- name    : YuQ9_E711
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T01:39:42.016932+00:00
-- url     : https://prove2.me/theorems/7df9dc99-d767-5857-9adb-81817196a3e7

import Definitions.hex_61.hex_ed.Def_YuQ9_E700
import Definitions.hex_d9.hex_84.Def_YuQ9_E702
import Definitions.hex_23.hex_fd.Def_YuHalf_C2009
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim1Eval`: Pure-Kernel Ball96Ext Checks for Claim 1 (Proposition 2.1)

Pure `Init` + `YuQ9.Cert.Ball96Ext` (ZERO Mathlib imports) so all numerical checks run
via `decide +kernel` at GMP speed:
* High-`β` Hölder endpoint checks `ψ(1/2) < 29/32` and `ψ(15/16) < 29/32`.
* Low-`β` Peano–Stein–Fejér cap on `[0, 1/2]` (`W_1 < 29/32`).
* All 10 Table-2 low-`β` rational envelope caps on `[k/20, (k+1)/20]` (`k = 0..9`).
-/

namespace YuQ9.Exterior.Claim1Eval

open YuHalf.Cert

/-- High-`β` Hölder upper bound `ψ(b) = b² + √(3 (1 - b)³)`. -/
def psiBall (b : B) : B :=
  let omb := B.sub B.one b
  B.add (B.sq b) (B.sqrt (B.mul B.three (B.powNat omb 3)))

/-- Certifies `ψ(1/2) < 29/32` and `ψ(15/16) < 29/32`. -/
def checkHighBeta : Bool :=
  let target := B.ofRat 29 32
  band (B.lt (psiBall B.half) target)
       (B.lt (psiBall (B.ofRat 15 16)) target)

theorem checkHighBeta_ok : checkHighBeta = true := by decide +kernel

/-- Certifies that for `bHi = bNum / bDen` and `wCap = wNum / wDen`:
1. `0 < 1 - bHi² / wCap`, and
2. `√(2/π) · (1 + (1 / (2 √(1 - d²)) - 1/8) · d²) < √wCap`, where `d² = bHi² / wCap`. -/
def checkW1Cap (bNum bDen wNum wDen : Nat) : Bool :=
  let bh := B.ofRat (Int.ofNat bNum) bDen
  let wc := B.ofRat (Int.ofNat wNum) wDen
  let d2 := B.div (B.sq bh) wc
  let oneMinusD2 := B.sub B.one d2
  let coeff := B.sub (B.inv (B.scalePow2 (B.sqrt oneMinusD2) 1)) (B.ofRat 1 8)
  let rhs := B.mul B.sqrt2DivPiBall (B.add B.one (B.mul coeff d2))
  let lhs := B.sqrt wc
  band (B.pos oneMinusD2) (B.lt rhs lhs)

/-- Numerators of the 10 Table-2 caps `W_{1,max}(β) = table2CapNum k / 200` on `[k/20, (k+1)/20]`. -/
def table2CapNum : Fin 10 → Nat
  | ⟨0, _⟩ => 129
  | ⟨1, _⟩ => 131
  | ⟨2, _⟩ => 133
  | ⟨3, _⟩ => 136
  | ⟨4, _⟩ => 139
  | ⟨5, _⟩ => 143
  | ⟨6, _⟩ => 148
  | ⟨7, _⟩ => 154
  | ⟨8, _⟩ => 161
  | ⟨9, _⟩ => 170

/-- Overall low-`β` check on `[0, 1/2]` at `wCap = 29/32`. -/
theorem checkLowBeta2932_ok : checkW1Cap 1 2 29 32 = true := by decide +kernel

/-- All 10 Table-2 low-`β` envelope checks on `[k/20, (k+1)/20]` (`k = 0..9`). -/
theorem checkTable2_ok :
    ∀ k : Fin 10, checkW1Cap (k.val + 1) 20 (table2CapNum k) 200 = true := by
  decide +kernel

end YuQ9.Exterior.Claim1Eval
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
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim2Sound`: `p = 8` Hypercontractivity, Hölder, and `Claim2Eval` Soundness

Helper module for `YuQ9.Exterior.Claim2`:
1. Classical Bonami–Beckner `(2 → 8)` hypercontractivity (`hypercontractive_eight` and
   `hypercontractive_eight_level`) extending `QStab.hypercontractive_{four,six}`.
2. Self-contained Hölder inequality `abs_E_mul_pow_le` for even exponents and uniform interval
   partition lemma `exists_fin_interval`.
3. Real soundness (`reg1_bounds`, `reg2_bounds`, `total_lt_36_of_Ioc`) of the pure-kernel
   `Ball96Ext` checks in `YuQ9.Exterior.Claim2Eval`.
-/

namespace YuQ9.Exterior

open Finset
open YuHalf.Cert
open YuQ9.Exterior.Claim1Eval
open YuQ9.Exterior.Claim2Eval

/-! ## 1. Bonami–Beckner `(2 → 8)` Hypercontractivity -/

section HC8

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Elementary `L^4` cross-moment bound `E[u^3 w] ≤ P^3 Q` for `u, w ≥ 0` via AM–GM
`3 X^4 + Y^4 - 4 X^3 Y = (X - Y)^2 (3 X^2 + 2 X Y + Y^2) ≥ 0`. -/
private lemma E_cube_mul_le {u w : (α → Bool) → ℝ}
    (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : QStab.E (fun x => u x ^ 4) ≤ P ^ 4)
    (hw : QStab.E (fun x => w x ^ 4) ≤ Q ^ 4) :
    QStab.E (fun x => u x ^ 3 * w x) ≤ P ^ 3 * Q := by
  rcases hP.eq_or_lt with rfl | hPpos
  · have hz : ∀ x, u x = 0 := fun x => by
      have h4 := QStab.HC.eq_zero_of_E_nonpos (f := fun x => u x ^ 4)
        (fun y => pow_nonneg (hu0 y) 4) (by simpa using hu) x
      simpa using h4
    simp [hz, QStab.E_const]
  rcases hQ.eq_or_lt with rfl | hQpos
  · have hz : ∀ x, w x = 0 := fun x => by
      have h4 := QStab.HC.eq_zero_of_E_nonpos (f := fun x => w x ^ 4)
        (fun y => pow_nonneg (hw0 y) 4) (by simpa using hw) x
      simpa using h4
    simp [hz, QStab.E_const]
  have key : ∀ x,
      4 * P * Q ^ 3 * (u x ^ 3 * w x) ≤ 3 * Q ^ 4 * u x ^ 4 + P ^ 4 * w x ^ 4 := by
    intro x
    set X := Q * u x
    set Y := P * w x
    have hX : 0 ≤ X := mul_nonneg hQ (hu0 x)
    have hY : 0 ≤ Y := mul_nonneg hP (hw0 x)
    have hfac : 0 ≤ (X - Y) ^ 2 * (3 * X ^ 2 + 2 * X * Y + Y ^ 2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    have hid : 3 * Q ^ 4 * u x ^ 4 + P ^ 4 * w x ^ 4 - 4 * P * Q ^ 3 * (u x ^ 3 * w x) =
        (X - Y) ^ 2 * (3 * X ^ 2 + 2 * X * Y + Y ^ 2) := by
      simp only [X, Y]; ring
    linarith
  have h1 := QStab.E_mono key
  rw [QStab.E_smul, QStab.E_add, QStab.E_smul, QStab.E_smul] at h1
  have h2 : 4 * P * Q ^ 3 * QStab.E (fun x => u x ^ 3 * w x) ≤ 4 * P * Q ^ 3 * (P ^ 3 * Q) := by
    have h3 := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 3 * Q ^ 4)
    have h4 := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ P ^ 4)
    nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- `E[u^2 w^2] ≤ P^2 Q^2` via Cauchy–Schwarz (`QStab.HC.E_mul_sq_le`). -/
private lemma E_sq_mul_sq_le {u w : (α → Bool) → ℝ}
    {P Q : ℝ}
    (hu : QStab.E (fun x => u x ^ 4) ≤ P ^ 4)
    (hw : QStab.E (fun x => w x ^ 4) ≤ Q ^ 4) :
    QStab.E (fun x => u x ^ 2 * w x ^ 2) ≤ P ^ 2 * Q ^ 2 := by
  have hcs := QStab.HC.E_mul_sq_le (fun x => u x ^ 2) (fun x => w x ^ 2)
  have hu' : QStab.E (fun x => (u x ^ 2) ^ 2) ≤ P ^ 4 := by
    convert hu using 1; congr 1; funext x; ring
  have hw' : QStab.E (fun x => (w x ^ 2) ^ 2) ≤ Q ^ 4 := by
    convert hw using 1; congr 1; funext x; ring
  have hsq : QStab.E (fun x => u x ^ 2 * w x ^ 2) ^ 2 ≤ (P ^ 2 * Q ^ 2) ^ 2 := by
    calc QStab.E (fun x => u x ^ 2 * w x ^ 2) ^ 2
        ≤ QStab.E (fun x => (u x ^ 2) ^ 2) * QStab.E (fun x => (w x ^ 2) ^ 2) := hcs
      _ ≤ P ^ 4 * Q ^ 4 := mul_le_mul hu' hw'
            (QStab.HC.E_nonneg_of fun x => sq_nonneg _) (by positivity)
      _ = (P ^ 2 * Q ^ 2) ^ 2 := by ring
  nlinarith [mul_nonneg (sq_nonneg P) (sq_nonneg Q),
    QStab.HC.E_nonneg_of (fun x => mul_nonneg (sq_nonneg (u x)) (sq_nonneg (w x)))]

/-- Minkowski's inequality in `L^4`: `E[(u + w)^4] ≤ (P + Q)^4` for `u, w ≥ 0`. -/
private lemma E_add_pow_four_le {u w : (α → Bool) → ℝ}
    (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : QStab.E (fun x => u x ^ 4) ≤ P ^ 4)
    (hw : QStab.E (fun x => w x ^ 4) ≤ Q ^ 4) :
    QStab.E (fun x => (u x + w x) ^ 4) ≤ (P + Q) ^ 4 := by
  have hexp : QStab.E (fun x => (u x + w x) ^ 4) =
      QStab.E (fun x => u x ^ 4) + 4 * QStab.E (fun x => u x ^ 3 * w x) +
      6 * QStab.E (fun x => u x ^ 2 * w x ^ 2) + 4 * QStab.E (fun x => w x ^ 3 * u x) +
      QStab.E (fun x => w x ^ 4) := by
    rw [show (fun x => (u x + w x) ^ 4) =
        (fun x => u x ^ 4 + 4 * (u x ^ 3 * w x) + 6 * (u x ^ 2 * w x ^ 2) +
          4 * (w x ^ 3 * u x) + w x ^ 4) from funext fun x => by ring,
      QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add,
      QStab.E_smul, QStab.E_smul, QStab.E_smul]
  have h1 := E_cube_mul_le hu0 hw0 hP hQ hu hw
  have h2 := E_sq_mul_sq_le hu hw
  have h3 := E_cube_mul_le hw0 hu0 hQ hP hw hu
  rw [hexp]
  nlinarith

private lemma hc8_step {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 7)
    (ih : ∀ g : (α → Bool) → ℝ, QStab.E (fun x => QStab.T σ g x ^ 8) ≤ QStab.E (fun x => g x ^ 2) ^ 4)
    (h : (Option α → Bool) → ℝ) :
    QStab.E (fun x => QStab.T σ h x ^ 8) ≤ QStab.E (fun x => h x ^ 2) ^ 4 := by
  rw [QStab.HC.E_T_pow_option, QStab.HC.E_sq_option]
  set a : (α → Bool) → ℝ := fun y => (h (QStab.HC.ocons true y) + h (QStab.HC.ocons false y)) / 2
  set b : (α → Bool) → ℝ := fun y => (h (QStab.HC.ocons true y) - h (QStab.HC.ocons false y)) / 2
  have hs : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hA : QStab.E (fun x => (QStab.T σ a x ^ 2) ^ 4) ≤ QStab.E (fun x => a x ^ 2) ^ 4 := by
    rw [show (fun x => (QStab.T σ a x ^ 2) ^ 4) = (fun x => QStab.T σ a x ^ 8) from
      funext fun x => by ring]
    exact ih a
  have hB : QStab.E (fun x => (QStab.T σ b x ^ 2) ^ 4) ≤ QStab.E (fun x => b x ^ 2) ^ 4 := by
    rw [show (fun x => (QStab.T σ b x ^ 2) ^ 4) = (fun x => QStab.T σ b x ^ 8) from
      funext fun x => by ring]
    exact ih b
  calc _ ≤ QStab.E (fun x => (QStab.T σ a x ^ 2 + QStab.T σ b x ^ 2) ^ 4) := by
        apply QStab.E_mono
        intro x
        set A2 := QStab.T σ a x ^ 2
        set B2 := QStab.T σ b x ^ 2
        have hA2 : 0 ≤ A2 := sq_nonneg _
        have hB2 : 0 ≤ B2 := sq_nonneg _
        have hs2 : (σ ^ 2) ^ 2 ≤ 1 / 49 := by nlinarith
        have hs3 : (σ ^ 2) ^ 3 ≤ 1 / 343 := by nlinarith
        have hs4 : (σ ^ 2) ^ 4 ≤ 1 / 2401 := by nlinarith
        have hdiff : (A2 + B2) ^ 4 -
            ((QStab.T σ a x + σ * QStab.T σ b x) ^ 8 +
             (QStab.T σ a x - σ * QStab.T σ b x) ^ 8) / 2 =
            (4 - 28 * σ ^ 2) * (A2 ^ 3 * B2) +
            (6 - 70 * (σ ^ 2) ^ 2) * (A2 ^ 2 * B2 ^ 2) +
            (4 - 28 * (σ ^ 2) ^ 3) * (A2 * B2 ^ 3) +
            (1 - (σ ^ 2) ^ 4) * B2 ^ 4 := by
          simp only [A2, B2]; ring
        have hpos : 0 ≤ (4 - 28 * σ ^ 2) * (A2 ^ 3 * B2) +
            (6 - 70 * (σ ^ 2) ^ 2) * (A2 ^ 2 * B2 ^ 2) +
            (4 - 28 * (σ ^ 2) ^ 3) * (A2 * B2 ^ 3) +
            (1 - (σ ^ 2) ^ 4) * B2 ^ 4 := by
          have c1 : 0 ≤ 4 - 28 * σ ^ 2 := by linarith
          have c2 : 0 ≤ 6 - 70 * (σ ^ 2) ^ 2 := by linarith
          have c3 : 0 ≤ 4 - 28 * (σ ^ 2) ^ 3 := by linarith
          have c4 : 0 ≤ 1 - (σ ^ 2) ^ 4 := by linarith
          positivity
        linarith
    _ ≤ _ := E_add_pow_four_le (fun x => sq_nonneg _) (fun x => sq_nonneg _)
          (QStab.HC.E_nonneg_of fun x => sq_nonneg _)
          (QStab.HC.E_nonneg_of fun x => sq_nonneg _) hA hB

/-- Bonami's `(2 → 8)` inequality `E (T_σ h)^8 ≤ (E h²)^4` for `σ² ≤ 1/7`. -/
theorem hypercontractive_eight {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 7)
    (ι : Type u) [Fintype ι] [DecidableEq ι] (h : (ι → Bool) → ℝ) :
    QStab.E (fun x => QStab.T σ h x ^ 8) ≤ QStab.E (fun x => h x ^ 2) ^ 4 := by
  revert h
  refine QStab.HC.cube_induction (P := fun β [Fintype β] [DecidableEq β] =>
    ∀ h : (β → Bool) → ℝ, QStab.E (fun x => QStab.T σ h x ^ 8) ≤ QStab.E (fun x => h x ^ 2) ^ 4)
    ?_ ?_ ?_ ι
  · intro β γ _ _ _ _ e hβ h
    have := hβ (fun y => h (y ∘ e.symm))
    rw [show (fun x => QStab.T σ (fun y => h (y ∘ e.symm)) x ^ 8) =
        (fun x => QStab.T σ h (x ∘ e.symm) ^ 8) from
      funext fun x => by rw [QStab.HC.T_comp_equiv e σ h x]] at this
    rwa [QStab.HC.E_comp_equiv e (fun z => QStab.T σ h z ^ 8),
         QStab.HC.E_comp_equiv e (fun z => h z ^ 2)] at this
  · intro β _ _ _ h
    rw [QStab.HC.E_of_isEmpty _ (fun _ => true), QStab.HC.E_of_isEmpty _ (fun _ => true),
        QStab.HC.T_of_isEmpty]
    ring_nf
    exact le_rfl
  · intro β _ _ ih h
    exact hc8_step hσ ih h

/-- Level-`≥ d` Bonami–Beckner `(2 → 8)` inequality: if `ĥ(S) = 0` for `|S| < d` and `7ρ² ≤ 1`,
then `E (T_ρ h)^8 ≤ (7ρ²)^{4d} (E h²)^4`. -/
theorem hypercontractive_eight_level {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 7 * ρ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → QStab.fc h S = 0) :
    QStab.E (fun x => QStab.T ρ h x ^ 8) ≤
      (7 * ρ ^ 2) ^ (4 * d) * QStab.E (fun x => h x ^ 2) ^ 4 := by
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 7 / 7) ^ 2 ≤ 1 / 7 := by rw [div_pow, hs7]; norm_num
  have hτ : (Real.sqrt 7 * ρ) ^ 2 = 7 * ρ ^ 2 := by rw [mul_pow, hs7]
  have hστ : Real.sqrt 7 / 7 * (Real.sqrt 7 * ρ) = ρ := by
    rw [show Real.sqrt 7 / 7 * (Real.sqrt 7 * ρ) = Real.sqrt 7 ^ 2 / 7 * ρ by ring, hs7]
    ring
  have hT : (fun x => QStab.T ρ h x ^ 8) =
      (fun x => QStab.T (Real.sqrt 7 / 7) (QStab.T (Real.sqrt 7 * ρ) h) x ^ 8) := by
    funext x; rw [QStab.HC.T_T, hστ]
  have h1 := hypercontractive_eight hσ ι (QStab.T (Real.sqrt 7 * ρ) h)
  have h2 := QStab.HC.E_T_sq_le_of_level (τ := Real.sqrt 7 * ρ) (by rw [hτ]; exact hρ) d h hd
  rw [hτ] at h2
  have h0 : 0 ≤ QStab.E (fun x => QStab.T (Real.sqrt 7 * ρ) h x ^ 2) :=
    QStab.HC.E_nonneg_of fun x => sq_nonneg _
  rw [hT]
  calc _ ≤ QStab.E (fun x => QStab.T (Real.sqrt 7 * ρ) h x ^ 2) ^ 4 := h1
    _ ≤ ((7 * ρ ^ 2) ^ d * QStab.E (fun x => h x ^ 2)) ^ 4 := by gcongr
    _ = (7 * ρ ^ 2) ^ (4 * d) * QStab.E (fun x => h x ^ 2) ^ 4 := by
      rw [mul_pow, ← pow_mul, mul_comm d 4]

end HC8

/-! ## 2. Self-Contained Hölder Inequality and Interval Partition -/

lemma abs_E_le_E_abs {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    |QStab.E f| ≤ QStab.E (fun x => |f x|) := by
  unfold QStab.E
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card (Fin N) := by positivity
  rw [abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpos.le

/-- Self-contained Hölder inequality for even exponents `m = 2 k > 0`:
if `E[u^m] ≤ A^m` and `E[w^m] ≤ B^m`, then `|E[u^{m-j} w^j]| ≤ A^{m-j} B^j` for `j ≤ m`. -/
theorem abs_E_mul_pow_le {N : ℕ} {u w : (Fin N → Bool) → ℝ}
    {m j : ℕ} (hm_even : Even m) (hm_pos : 0 < m) (hjm : j ≤ m)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : QStab.E (fun x => u x ^ m) ≤ A ^ m)
    (hw : QStab.E (fun x => w x ^ m) ≤ B ^ m) :
    |QStab.E (fun x => u x ^ (m - j) * w x ^ j)| ≤ A ^ (m - j) * B ^ j := by
  have habs_pow : ∀ (z : ℝ), |z| ^ m = z ^ m := fun z => by
    obtain ⟨k, rfl⟩ := hm_even
    rw [← two_mul, pow_mul, pow_mul, sq_abs]
  have hu_nn : ∀ x, 0 ≤ u x ^ m := fun x => by rw [← habs_pow]; positivity
  have hw_nn : ∀ x, 0 ≤ w x ^ m := fun x => by rw [← habs_pow]; positivity
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
  · simp only [Nat.sub_zero, pow_zero, mul_one]
    rw [abs_of_nonneg (QStab.HC.E_nonneg_of hu_nn)]
    exact hu
  rcases hjm.eq_or_lt with rfl | hj_lt
  · simp only [Nat.sub_self, pow_zero, one_mul]
    rw [abs_of_nonneg (QStab.HC.E_nonneg_of hw_nn)]
    exact hw
  rcases hA.eq_or_lt with rfl | hA_pos
  · have hmj_pos : 0 < m - j := Nat.sub_pos_of_lt hj_lt
    have hu0 : ∀ x, u x = 0 := fun x => by
      have h := QStab.HC.eq_zero_of_E_nonpos hu_nn (by simpa [zero_pow hm_pos.ne'] using hu) x
      exact eq_zero_of_pow_eq_zero h
    have hfun : (fun x => u x ^ (m - j) * w x ^ j) = fun _ => (0 : ℝ) := by
      funext x; simp [hu0 x, zero_pow hmj_pos.ne']
    rw [hfun, QStab.E_const, abs_zero, zero_pow hmj_pos.ne', zero_mul]
  rcases hB.eq_or_lt with rfl | hB_pos
  · have hw0 : ∀ x, w x = 0 := fun x => by
      have h := QStab.HC.eq_zero_of_E_nonpos hw_nn (by simpa [zero_pow hm_pos.ne'] using hw) x
      exact eq_zero_of_pow_eq_zero h
    have hfun : (fun x => u x ^ (m - j) * w x ^ j) = fun _ => (0 : ℝ) := by
      funext x; simp [hw0 x, zero_pow hj_pos.ne']
    rw [hfun, QStab.E_const, abs_zero, zero_pow hj_pos.ne', mul_zero]
  set p : ℝ := ((m - j : ℕ) : ℝ) / (m : ℝ)
  set q : ℝ := (j : ℝ) / (m : ℝ)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hp_nn : 0 ≤ p := by positivity
  have hq_nn : 0 ≤ q := by positivity
  have hpq : p + q = 1 := by
    simp only [p, q, ← add_div]
    rw [← Nat.cast_add, Nat.sub_add_cancel hjm, div_self hmR.ne']
  have hpt : ∀ x, |u x ^ (m - j) * w x ^ j| / (A ^ (m - j) * B ^ j) ≤
      p * (u x ^ m / A ^ m) + q * (w x ^ m / B ^ m) := by
    intro x
    set a := |u x| / A
    set b := |w x| / B
    have ha_nn : 0 ≤ a := div_nonneg (abs_nonneg _) hA
    have hb_nn : 0 ≤ b := div_nonneg (abs_nonneg _) hB
    have ham := Real.geom_mean_le_arith_mean2_weighted hp_nn hq_nn
      (pow_nonneg ha_nn m) (pow_nonneg hb_nn m) hpq
    have ha_pow : (a ^ m) ^ p = a ^ (m - j) := by
      rw [← Real.rpow_natCast a m, ← Real.rpow_mul ha_nn]
      have hmp : (m : ℝ) * p = ((m - j : ℕ) : ℝ) := by
        simp only [p]; field_simp [hmR.ne']
      rw [hmp, Real.rpow_natCast]
    have hb_pow : (b ^ m) ^ q = b ^ j := by
      rw [← Real.rpow_natCast b m, ← Real.rpow_mul hb_nn]
      have hmq : (m : ℝ) * q = (j : ℝ) := by
        simp only [q]; field_simp [hmR.ne']
      rw [hmq, Real.rpow_natCast]
    rw [ha_pow, hb_pow] at ham
    have hlhs : |u x ^ (m - j) * w x ^ j| / (A ^ (m - j) * B ^ j) = a ^ (m - j) * b ^ j := by
      rw [abs_mul, abs_pow, abs_pow]
      simp only [a, b, div_pow]; ring
    have ha_eq : a ^ m = u x ^ m / A ^ m := by simp only [a, div_pow, habs_pow]
    have hb_eq : b ^ m = w x ^ m / B ^ m := by simp only [b, div_pow, habs_pow]
    rw [hlhs, ← ha_eq, ← hb_eq]
    exact ham
  have hAB_pos : 0 < A ^ (m - j) * B ^ j := by positivity
  have hE_le : QStab.E (fun x => |u x ^ (m - j) * w x ^ j|) / (A ^ (m - j) * B ^ j) ≤ 1 := by
    calc QStab.E (fun x => |u x ^ (m - j) * w x ^ j|) / (A ^ (m - j) * B ^ j)
        = QStab.E (fun x => |u x ^ (m - j) * w x ^ j| / (A ^ (m - j) * B ^ j)) := by
          simp only [div_eq_mul_inv, mul_comm _ ((A ^ (m - j) * B ^ j)⁻¹), ← QStab.E_smul]
      _ ≤ QStab.E (fun x => p * (u x ^ m / A ^ m) + q * (w x ^ m / B ^ m)) := QStab.E_mono hpt
      _ = p * (QStab.E (fun x => u x ^ m) / A ^ m) + q * (QStab.E (fun x => w x ^ m) / B ^ m) := by
          rw [QStab.E_add, QStab.E_smul, QStab.E_smul]
          simp only [div_eq_mul_inv, mul_comm _ ((A ^ m)⁻¹), mul_comm _ ((B ^ m)⁻¹), QStab.E_smul]
      _ ≤ p * 1 + q * 1 := by
          have h1 : QStab.E (fun x => u x ^ m) / A ^ m ≤ 1 := (div_le_one (by positivity)).mpr hu
          have h2 : QStab.E (fun x => w x ^ m) / B ^ m ≤ 1 := (div_le_one (by positivity)).mpr hw
          nlinarith
      _ = 1 := by linarith
  calc |QStab.E (fun x => u x ^ (m - j) * w x ^ j)|
      ≤ QStab.E (fun x => |u x ^ (m - j) * w x ^ j|) := abs_E_le_E_abs _
    _ ≤ A ^ (m - j) * B ^ j := (div_le_one hAB_pos).mp hE_le

/-- Partition `[0, 1]` into `n` uniform subintervals `[k/n, (k+1)/n]`. -/
lemma exists_fin_interval (n : ℕ) (hn : 0 < n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ k : Fin n, (k.val : ℝ) / n ≤ x ∧ x ≤ ((k.val + 1 : ℕ) : ℝ) / n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m := min (n - 1) (Nat.floor (x * n))
  have hm_lt : m < n := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hn Nat.one_pos)
  refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
  · change (m : ℝ) / n ≤ x
    rw [div_le_iff₀ hnR]
    calc (m : ℝ) ≤ (Nat.floor (x * n) : ℝ) := by exact_mod_cast Nat.min_le_right _ _
      _ ≤ x * n := Nat.floor_le (mul_nonneg h0 hnR.le)
  · change x ≤ ((m + 1 : ℕ) : ℝ) / n
    rw [le_div_iff₀ hnR]
    rcases le_total (Nat.floor (x * n)) (n - 1) with hle | hge
    · have hm_eq : m = Nat.floor (x * n) := min_eq_right hle
      rw [hm_eq, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one (x * n)).le
    · have hm_eq : m = n - 1 := min_eq_left hge
      rw [hm_eq, Nat.sub_add_cancel hn]
      nlinarith

/-! ## 3. Soundness of `YuQ9.Exterior.Claim2Eval` -/

private lemma Bmem_four : Bmem B.four (4 : ℝ) := by
  intro _
  have hM : B.four.M = 2 ^ 192 + 4 * 2 ^ 96 := by decide
  have hR : B.four.R = 0 := rfl
  unfold Bin B.mid B.rad
  rw [hM, hR]; push_cast; norm_num

private lemma Bmem_five : Bmem B.five (5 : ℝ) := by
  intro _; unfold Bin B.five B.mid B.rad B.cO B.cS
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast; norm_num

private lemma Bmem_six : Bmem B.six (6 : ℝ) := by
  intro _; unfold Bin B.six B.mid B.rad B.cO B.cS
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast; norm_num

private lemma Bmem_eight : Bmem B.eight (8 : ℝ) := by
  intro _
  have hM : B.eight.M = 2 ^ 192 + 8 * 2 ^ 96 := by decide
  have hR : B.eight.R = 0 := rfl
  unfold Bin B.mid B.rad
  rw [hM, hR]; push_cast; norm_num

private lemma Bmem_sqrt2B : Bmem sqrt2B (Real.sqrt 2) := Bmem_sqrt Bmem_two
private lemma Bmem_sqrt15B : Bmem sqrt15B (Real.sqrt 15) := Bmem_sqrt (by simpa using Bmem_ofInt 15)
private lemma Bmem_sqrt105B : Bmem sqrt105B (Real.sqrt 105) := Bmem_sqrt (by simpa using Bmem_ofInt 105)
private lemma Bmem_sqrt945B : Bmem sqrt945B (Real.sqrt 945) := Bmem_sqrt (by simpa using Bmem_ofInt 945)
private lemma Bmem_sqrt10395B : Bmem sqrt10395B (Real.sqrt 10395) :=
  Bmem_sqrt (by simpa using Bmem_ofInt 10395)
private lemma Bmem_sqrt135135B : Bmem sqrt135135B (Real.sqrt 135135) :=
  Bmem_sqrt (by simpa using Bmem_ofInt 135135)

private def hornerIntR (x : ℝ) (cs : List Int) : ℝ :=
  cs.foldl (fun acc (c : Int) => acc * x + (c : ℝ)) 0

private def hornerBR (x : ℝ) (cs : List ℝ) : ℝ :=
  cs.foldl (fun acc c => acc * x + c) 0

private lemma Bmem_foldl_hornerInt {xB : B} {x : ℝ} (hx : Bmem xB x)
    (cs : List Int) (accB : B) (acc : ℝ) (hacc : Bmem accB acc) :
    Bmem (cs.foldl (fun a c => B.add (B.mul a xB) (B.ofInt c)) accB)
         (cs.foldl (fun a (c : Int) => a * x + (c : ℝ)) acc) := by
  induction cs generalizing accB acc with
  | nil => exact hacc
  | cons c cs ih =>
      simp only [List.foldl_cons]
      exact ih _ _ (Bmem_add (Bmem_mul hacc hx) (Bmem_ofInt c))

private lemma Bmem_hornerInt {xB : B} {x : ℝ} (hx : Bmem xB x) (cs : List Int) :
    Bmem (hornerInt xB cs) (hornerIntR x cs) :=
  Bmem_foldl_hornerInt hx cs B.zero 0 Bmem_zero

private lemma Bmem_foldl_hornerB {xB : B} {x : ℝ} (hx : Bmem xB x)
    {csB : List B} {cs : List ℝ} (hcs : List.Forall₂ Bmem csB cs)
    (accB : B) (acc : ℝ) (hacc : Bmem accB acc) :
    Bmem (csB.foldl (fun a c => B.add (B.mul a xB) c) accB)
         (cs.foldl (fun a c => a * x + c) acc) := by
  induction hcs generalizing accB acc with
  | nil => simpa only [List.foldl_nil] using hacc
  | cons hc _ ih =>
      simp only [List.foldl_cons]
      exact ih _ _ (Bmem_add (Bmem_mul hacc hx) hc)

private lemma Bmem_hornerB {xB : B} {x : ℝ} (hx : Bmem xB x)
    {csB : List B} {cs : List ℝ} (hcs : List.Forall₂ Bmem csB cs) :
    Bmem (hornerB xB csB) (hornerBR x cs) :=
  Bmem_foldl_hornerB hx hcs B.zero 0 Bmem_zero

/-- Exact real linear-moment upper bounds `E[L^m]_ub(b, v)`. -/
def ub4R (b v : ℝ) : ℝ := b ^ 4 + 6 * b ^ 2 * v + 3 * v ^ 2
def ub6R (b v : ℝ) : ℝ := b ^ 6 + 15 * b ^ 4 * v + 45 * b ^ 2 * v ^ 2 + 15 * v ^ 3
def ub8R (b v : ℝ) : ℝ :=
  b ^ 8 + 28 * b ^ 6 * v + 210 * b ^ 4 * v ^ 2 + 420 * b ^ 2 * v ^ 3 + 105 * v ^ 4

/-- Exact real `j = 1` cross-term numerators `M_m(b, v)`. -/
noncomputable def M4NumR (b v : ℝ) : ℝ :=
  3 * b * Real.sqrt 2 * v + Real.sqrt 15 * (v * Real.sqrt v)

noncomputable def M6NumR (b v : ℝ) : ℝ :=
  10 * b ^ 3 * Real.sqrt 2 * v + 10 * b ^ 2 * Real.sqrt 15 * (v * Real.sqrt v) +
  5 * b * Real.sqrt 105 * v ^ 2 + Real.sqrt 945 * (v ^ 2 * Real.sqrt v)

noncomputable def M8NumR (b v : ℝ) : ℝ :=
  21 * b ^ 5 * Real.sqrt 2 * v + 35 * b ^ 4 * Real.sqrt 15 * (v * Real.sqrt v) +
  35 * b ^ 3 * Real.sqrt 105 * v ^ 2 + 21 * b ^ 2 * Real.sqrt 945 * (v ^ 2 * Real.sqrt v) +
  7 * b * Real.sqrt 10395 * v ^ 3 + Real.sqrt 135135 * (v ^ 3 * Real.sqrt v)

private lemma Bmem_quotPoly4B {eB tB : B} {eta t : ℝ} (he : Bmem eB eta) (ht : Bmem tB t)
    (hη : eta ≠ 0) :
    Bmem (quotPoly4B eB tB) ((ub4R (1 - eta) (t * eta) - 1) / eta) := by
  have h := Bmem_hornerB he (List.Forall₂.cons Bmem_one
    (List.Forall₂.cons (Bmem_hornerInt ht [6, -4])
    (List.Forall₂.cons (Bmem_hornerInt ht [3, -12, 6])
    (List.Forall₂.cons (Bmem_hornerInt ht [6, -4]) List.Forall₂.nil))))
  have heq : hornerBR eta [1, hornerIntR t [6, -4], hornerIntR t [3, -12, 6],
      hornerIntR t [6, -4]] = (ub4R (1 - eta) (t * eta) - 1) / eta := by
    rw [eq_div_iff hη]; simp [hornerBR, hornerIntR, ub4R]; ring
  rwa [heq] at h

private lemma Bmem_quotPoly6B {eB tB : B} {eta t : ℝ} (he : Bmem eB eta) (ht : Bmem tB t)
    (hη : eta ≠ 0) :
    Bmem (quotPoly6B eB tB) ((ub6R (1 - eta) (t * eta) - 1) / eta) := by
  have h := Bmem_hornerB he (List.Forall₂.cons Bmem_one
    (List.Forall₂.cons (Bmem_hornerInt ht [15, -6])
    (List.Forall₂.cons (Bmem_hornerInt ht [45, -60, 15])
    (List.Forall₂.cons (Bmem_hornerInt ht [15, -90, 90, -20])
    (List.Forall₂.cons (Bmem_hornerInt ht [45, -60, 15])
    (List.Forall₂.cons (Bmem_hornerInt ht [15, -6]) List.Forall₂.nil))))))
  have heq : hornerBR eta [1, hornerIntR t [15, -6], hornerIntR t [45, -60, 15],
      hornerIntR t [15, -90, 90, -20], hornerIntR t [45, -60, 15],
      hornerIntR t [15, -6]] = (ub6R (1 - eta) (t * eta) - 1) / eta := by
    rw [eq_div_iff hη]; simp [hornerBR, hornerIntR, ub6R]; ring
  rwa [heq] at h

private lemma Bmem_quotPoly8B {eB tB : B} {eta t : ℝ} (he : Bmem eB eta) (ht : Bmem tB t)
    (hη : eta ≠ 0) :
    Bmem (quotPoly8B eB tB) ((ub8R (1 - eta) (t * eta) - 1) / eta) := by
  have h := Bmem_hornerB he (List.Forall₂.cons Bmem_one
    (List.Forall₂.cons (Bmem_hornerInt ht [28, -8])
    (List.Forall₂.cons (Bmem_hornerInt ht [210, -168, 28])
    (List.Forall₂.cons (Bmem_hornerInt ht [420, -840, 420, -56])
    (List.Forall₂.cons (Bmem_hornerInt ht [105, -840, 1260, -560, 70])
    (List.Forall₂.cons (Bmem_hornerInt ht [420, -840, 420, -56])
    (List.Forall₂.cons (Bmem_hornerInt ht [210, -168, 28])
    (List.Forall₂.cons (Bmem_hornerInt ht [28, -8]) List.Forall₂.nil))))))))
  have heq : hornerBR eta [1, hornerIntR t [28, -8], hornerIntR t [210, -168, 28],
      hornerIntR t [420, -840, 420, -56], hornerIntR t [105, -840, 1260, -560, 70],
      hornerIntR t [420, -840, 420, -56], hornerIntR t [210, -168, 28],
      hornerIntR t [28, -8]] = (ub8R (1 - eta) (t * eta) - 1) / eta := by
    rw [eq_div_iff hη]; simp [hornerBR, hornerIntR, ub8R]; ring
  rwa [heq] at h

private lemma Bmem_M4Reg1B {eB tB : B} {eta t : ℝ} (he : Bmem eB eta) (ht : Bmem tB t)
    (hη : 0 < eta) (ht0 : 0 ≤ t) (hd : 0 < 2 - t - eta) :
    Bmem (M4Reg1B eB tB) (M4NumR (1 - eta) (t * eta) / Real.sqrt (eta * (2 - t - eta))) := by
  have hb := Bmem_sub Bmem_one he
  have hse := Bmem_sqrtNonneg he
  have hst := Bmem_sqrtNonneg ht
  have hsd := Bmem_sqrt (Bmem_sub (Bmem_sub Bmem_two ht) he)
  have ht2 := Bmem_mul (Bmem_mul (Bmem_mul Bmem_three hb) Bmem_sqrt2B) (Bmem_mul ht hse)
  have ht3 := Bmem_mul Bmem_sqrt15B (Bmem_mul (Bmem_mul ht hst) he)
  have hdiv := Bmem_div (Bmem_add ht2 ht3) hsd
  have heq : (3 * (1 - eta) * Real.sqrt 2 * (t * Real.sqrt eta) +
      Real.sqrt 15 * (t * Real.sqrt t * eta)) / Real.sqrt (2 - t - eta) =
      M4NumR (1 - eta) (t * eta) / Real.sqrt (eta * (2 - t - eta)) := by
    have hsqe : Real.sqrt eta ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hsqd : Real.sqrt (2 - t - eta) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    have hsq : Real.sqrt eta ^ 2 = eta := Real.sq_sqrt hη.le
    unfold M4NumR
    rw [Real.sqrt_mul hη.le, Real.sqrt_mul ht0, div_eq_div_iff hsqd (mul_ne_zero hsqe hsqd)]
    linear_combination (3 * (1 - eta) * Real.sqrt 2 * t * Real.sqrt (2 - t - eta)) * hsq
  simpa only [M4Reg1B, heq] using hdiv

private lemma Bmem_M6Reg1B {eB tB : B} {eta t : ℝ} (he : Bmem eB eta) (ht : Bmem tB t)
    (hη : 0 < eta) (ht0 : 0 ≤ t) (hd : 0 < 2 - t - eta) :
    Bmem (M6Reg1B eB tB) (M6NumR (1 - eta) (t * eta) / Real.sqrt (eta * (2 - t - eta))) := by
  have hb := Bmem_sub Bmem_one he
  have hb2 := Bmem_sq hb
  have hb3 := Bmem_mul hb2 hb
  have hse := Bmem_sqrtNonneg he
  have hst := Bmem_sqrtNonneg ht
  have ht2 := Bmem_sq ht
  have he2 := Bmem_sq he
  have hsd := Bmem_sqrt (Bmem_sub (Bmem_sub Bmem_two ht) he)
  have hs2 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 10) hb3) Bmem_sqrt2B) (Bmem_mul ht hse)
  have hs3 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 10) hb2) Bmem_sqrt15B) (Bmem_mul (Bmem_mul ht hst) he)
  have hs4 := Bmem_mul (Bmem_mul (Bmem_mul Bmem_five hb) Bmem_sqrt105B) (Bmem_mul ht2 (Bmem_mul he hse))
  have hs5 := Bmem_mul Bmem_sqrt945B (Bmem_mul (Bmem_mul ht2 hst) he2)
  have hdiv := Bmem_div (Bmem_add (Bmem_add (Bmem_add hs2 hs3) hs4) hs5) hsd
  have heq : (10 * ((1 - eta) ^ 2 * (1 - eta)) * Real.sqrt 2 * (t * Real.sqrt eta) +
      10 * (1 - eta) ^ 2 * Real.sqrt 15 * (t * Real.sqrt t * eta) +
      5 * (1 - eta) * Real.sqrt 105 * (t ^ 2 * (eta * Real.sqrt eta)) +
      Real.sqrt 945 * (t ^ 2 * Real.sqrt t * eta ^ 2)) / Real.sqrt (2 - t - eta) =
      M6NumR (1 - eta) (t * eta) / Real.sqrt (eta * (2 - t - eta)) := by
    have hsqe : Real.sqrt eta ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hsqd : Real.sqrt (2 - t - eta) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    have hsq : Real.sqrt eta ^ 2 = eta := Real.sq_sqrt hη.le
    unfold M6NumR
    rw [Real.sqrt_mul hη.le, Real.sqrt_mul ht0, div_eq_div_iff hsqd (mul_ne_zero hsqe hsqd)]
    linear_combination
      (10 * (1 - eta) ^ 3 * Real.sqrt 2 * t * Real.sqrt (2 - t - eta) +
       5 * (1 - eta) * Real.sqrt 105 * t ^ 2 * eta * Real.sqrt (2 - t - eta)) * hsq
  simpa only [M6Reg1B, heq] using hdiv

private lemma Bmem_M8Reg1B {eB tB : B} {eta t : ℝ} (he : Bmem eB eta) (ht : Bmem tB t)
    (hη : 0 < eta) (ht0 : 0 ≤ t) (hd : 0 < 2 - t - eta) :
    Bmem (M8Reg1B eB tB) (M8NumR (1 - eta) (t * eta) / Real.sqrt (eta * (2 - t - eta))) := by
  have hb := Bmem_sub Bmem_one he
  have hb2 := Bmem_sq hb
  have hb3 := Bmem_mul hb2 hb
  have hb4 := Bmem_sq hb2
  have hb5 := Bmem_mul hb4 hb
  have hse := Bmem_sqrtNonneg he
  have hst := Bmem_sqrtNonneg ht
  have ht2 := Bmem_sq ht
  have ht3 := Bmem_mul ht2 ht
  have he2 := Bmem_sq he
  have he3 := Bmem_mul he2 he
  have hsd := Bmem_sqrt (Bmem_sub (Bmem_sub Bmem_two ht) he)
  have hs2 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 21) hb5) Bmem_sqrt2B) (Bmem_mul ht hse)
  have hs3 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 35) hb4) Bmem_sqrt15B) (Bmem_mul (Bmem_mul ht hst) he)
  have hs4 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 35) hb3) Bmem_sqrt105B) (Bmem_mul ht2 (Bmem_mul he hse))
  have hs5 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 21) hb2) Bmem_sqrt945B) (Bmem_mul (Bmem_mul ht2 hst) he2)
  have hs6 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 7) hb) Bmem_sqrt10395B) (Bmem_mul ht3 (Bmem_mul he2 hse))
  have hs7 := Bmem_mul Bmem_sqrt135135B (Bmem_mul (Bmem_mul ht3 hst) he3)
  have hdiv := Bmem_div (Bmem_add (Bmem_add (Bmem_add (Bmem_add (Bmem_add hs2 hs3) hs4) hs5) hs6) hs7) hsd
  have heq : (21 * (((1 - eta) ^ 2) ^ 2 * (1 - eta)) * Real.sqrt 2 * (t * Real.sqrt eta) +
      35 * ((1 - eta) ^ 2) ^ 2 * Real.sqrt 15 * (t * Real.sqrt t * eta) +
      35 * ((1 - eta) ^ 2 * (1 - eta)) * Real.sqrt 105 * (t ^ 2 * (eta * Real.sqrt eta)) +
      21 * (1 - eta) ^ 2 * Real.sqrt 945 * (t ^ 2 * Real.sqrt t * eta ^ 2) +
      7 * (1 - eta) * Real.sqrt 10395 * (t ^ 2 * t * (eta ^ 2 * Real.sqrt eta)) +
      Real.sqrt 135135 * (t ^ 2 * t * Real.sqrt t * (eta ^ 2 * eta))) / Real.sqrt (2 - t - eta) =
      M8NumR (1 - eta) (t * eta) / Real.sqrt (eta * (2 - t - eta)) := by
    have hsqe : Real.sqrt eta ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hsqd : Real.sqrt (2 - t - eta) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    have hsq : Real.sqrt eta ^ 2 = eta := Real.sq_sqrt hη.le
    unfold M8NumR
    rw [Real.sqrt_mul hη.le, Real.sqrt_mul ht0, div_eq_div_iff hsqd (mul_ne_zero hsqe hsqd)]
    linear_combination
      (21 * (1 - eta) ^ 5 * Real.sqrt 2 * t * Real.sqrt (2 - t - eta) +
       35 * (1 - eta) ^ 3 * Real.sqrt 105 * t ^ 2 * eta * Real.sqrt (2 - t - eta) +
       7 * (1 - eta) * Real.sqrt 10395 * t ^ 3 * eta ^ 2 * Real.sqrt (2 - t - eta)) * hsq
  simpa only [M8Reg1B, heq] using hdiv

private lemma Bmem_ub4B {bB vB : B} {b v : ℝ} (hb : Bmem bB b) (hv : Bmem vB v) :
    Bmem (ub4B bB vB) (ub4R b v) := by
  have hb2 := Bmem_sq hb
  have h := Bmem_add (Bmem_add (Bmem_sq hb2) (Bmem_mul (Bmem_mul Bmem_six hb2) hv))
                     (Bmem_mul Bmem_three (Bmem_sq hv))
  have heq : (b ^ 2) ^ 2 + 6 * b ^ 2 * v + 3 * v ^ 2 = ub4R b v := by unfold ub4R; ring
  simpa only [ub4B, heq] using h

private lemma Bmem_ub6B {bB vB : B} {b v : ℝ} (hb : Bmem bB b) (hv : Bmem vB v) :
    Bmem (ub6B bB vB) (ub6R b v) := by
  have hb2 := Bmem_sq hb
  have hb4 := Bmem_sq hb2
  have hb6 := Bmem_mul hb4 hb2
  have hv2 := Bmem_sq hv
  have hv3 := Bmem_mul hv2 hv
  have h := Bmem_add (Bmem_add (Bmem_add hb6 (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 15) hb4) hv))
                               (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 45) hb2) hv2))
                     (Bmem_mul (by simpa using Bmem_ofInt 15) hv3)
  have heq : (b ^ 2) ^ 2 * b ^ 2 + 15 * (b ^ 2) ^ 2 * v + 45 * b ^ 2 * v ^ 2 + 15 * (v ^ 2 * v) =
      ub6R b v := by unfold ub6R; ring
  simpa only [ub6B, heq] using h

private lemma Bmem_ub8B {bB vB : B} {b v : ℝ} (hb : Bmem bB b) (hv : Bmem vB v) :
    Bmem (ub8B bB vB) (ub8R b v) := by
  have hb2 := Bmem_sq hb
  have hb4 := Bmem_sq hb2
  have hb6 := Bmem_mul hb4 hb2
  have hb8 := Bmem_sq hb4
  have hv2 := Bmem_sq hv
  have hv3 := Bmem_mul hv2 hv
  have hv4 := Bmem_sq hv2
  have h := Bmem_add (Bmem_add (Bmem_add (Bmem_add hb8
              (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 28) hb6) hv))
              (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 210) hb4) hv2))
              (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 420) hb2) hv3))
              (Bmem_mul (by simpa using Bmem_ofInt 105) hv4)
  have heq : ((b ^ 2) ^ 2) ^ 2 + 28 * ((b ^ 2) ^ 2 * b ^ 2) * v + 210 * (b ^ 2) ^ 2 * v ^ 2 +
      420 * b ^ 2 * (v ^ 2 * v) + 105 * (v ^ 2) ^ 2 = ub8R b v := by unfold ub8R; ring
  simpa only [ub8B, heq] using h

private lemma Bmem_M4NumB {bB vB : B} {b v : ℝ} (hb : Bmem bB b) (hv : Bmem vB v) :
    Bmem (M4NumB bB vB) (M4NumR b v) := by
  have hsv := Bmem_sqrtNonneg hv
  have h := Bmem_add (Bmem_mul (Bmem_mul (Bmem_mul Bmem_three hb) Bmem_sqrt2B) hv)
                     (Bmem_mul Bmem_sqrt15B (Bmem_mul hv hsv))
  simpa only [M4NumB, M4NumR] using h

private lemma Bmem_M6NumB {bB vB : B} {b v : ℝ} (hb : Bmem bB b) (hv : Bmem vB v) :
    Bmem (M6NumB bB vB) (M6NumR b v) := by
  have hb2 := Bmem_sq hb
  have hb3 := Bmem_mul hb2 hb
  have hsv := Bmem_sqrtNonneg hv
  have hv2 := Bmem_sq hv
  have hs2 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 10) hb3) Bmem_sqrt2B) hv
  have hs3 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 10) hb2) Bmem_sqrt15B) (Bmem_mul hv hsv)
  have hs4 := Bmem_mul (Bmem_mul (Bmem_mul Bmem_five hb) Bmem_sqrt105B) hv2
  have hs5 := Bmem_mul Bmem_sqrt945B (Bmem_mul hv2 hsv)
  have h := Bmem_add (Bmem_add (Bmem_add hs2 hs3) hs4) hs5
  have heq : 10 * (b ^ 2 * b) * Real.sqrt 2 * v + 10 * b ^ 2 * Real.sqrt 15 * (v * Real.sqrt v) +
      5 * b * Real.sqrt 105 * v ^ 2 + Real.sqrt 945 * (v ^ 2 * Real.sqrt v) = M6NumR b v := by
    unfold M6NumR; ring
  simpa only [M6NumB, heq] using h

private lemma Bmem_M8NumB {bB vB : B} {b v : ℝ} (hb : Bmem bB b) (hv : Bmem vB v) :
    Bmem (M8NumB bB vB) (M8NumR b v) := by
  have hb2 := Bmem_sq hb
  have hb3 := Bmem_mul hb2 hb
  have hb4 := Bmem_sq hb2
  have hb5 := Bmem_mul hb4 hb
  have hsv := Bmem_sqrtNonneg hv
  have hv2 := Bmem_sq hv
  have hv3 := Bmem_mul hv2 hv
  have hs2 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 21) hb5) Bmem_sqrt2B) hv
  have hs3 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 35) hb4) Bmem_sqrt15B) (Bmem_mul hv hsv)
  have hs4 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 35) hb3) Bmem_sqrt105B) hv2
  have hs5 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 21) hb2) Bmem_sqrt945B) (Bmem_mul hv2 hsv)
  have hs6 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 7) hb) Bmem_sqrt10395B) hv3
  have hs7 := Bmem_mul Bmem_sqrt135135B (Bmem_mul hv3 hsv)
  have h := Bmem_add (Bmem_add (Bmem_add (Bmem_add (Bmem_add hs2 hs3) hs4) hs5) hs6) hs7
  have heq : 21 * ((b ^ 2) ^ 2 * b) * Real.sqrt 2 * v +
      35 * (b ^ 2) ^ 2 * Real.sqrt 15 * (v * Real.sqrt v) +
      35 * (b ^ 2 * b) * Real.sqrt 105 * v ^ 2 +
      21 * b ^ 2 * Real.sqrt 945 * (v ^ 2 * Real.sqrt v) +
      7 * b * Real.sqrt 10395 * (v ^ 2 * v) +
      Real.sqrt 135135 * (v ^ 2 * v * Real.sqrt v) = M8NumR b v := by
    unfold M8NumR; ring
  simpa only [M8NumB, heq] using h

private lemma Bmem_hull_of_Icc {a b : B} {x y z : ℝ} (ha : Bmem a x) (hb : Bmem b y)
    (hxy : x ≤ y) (hxz : x ≤ z) (hzy : z ≤ y) : Bmem (B.hull a b) z := by
  refine Bmem_hull ha hb ?_
  rw [min_eq_left hxy, max_eq_right hxy]
  exact ⟨hxz, hzy⟩

/-- Uniform certified bounds `(K_m, M_m)` on Region 1 (`β ∈ [1/2, 1)`, `v ∈ [0, 1 - β]`). -/
theorem reg1_bounds {b v : ℝ} (hb_lo : 1 / 2 ≤ b) (hb_lt : b < 1)
    (hv_nn : 0 ≤ v) (hbv : b + v ≤ 1) :
    let e := 1 - b ^ 2 - v
    (ub4R b v - 1) / e ≤ (K4Cap : ℝ) ∧
    (ub6R b v - 1) / e ≤ (K6Cap : ℝ) ∧
    (ub8R b v - 1) / e ≤ (K8Cap : ℝ) ∧
    M4NumR b v / Real.sqrt e ≤ (M4Cap : ℝ) ∧
    M6NumR b v / Real.sqrt e ≤ (M6Cap : ℝ) ∧
    M8NumR b v / Real.sqrt e ≤ (M8Cap : ℝ) := by
  intro e
  set eta := 1 - b
  have hη_pos : 0 < eta := by simp only [eta]; linarith
  have hη_le : eta ≤ 1 / 2 := by simp only [eta]; linarith
  set t := v / eta
  have ht_nn : 0 ≤ t := div_nonneg hv_nn hη_pos.le
  have ht_le : t ≤ 1 := (div_le_one hη_pos).mpr (by simp only [eta]; linarith)
  have hv_eq : v = t * eta := by simp only [t]; field_simp [hη_pos.ne']
  have hb_eq : b = 1 - eta := by simp only [eta]; ring
  have hd_pos : 0 < 2 - t - eta := by linarith
  have he_eq : e = eta * (2 - t - eta) := by simp only [e, hb_eq, hv_eq]; ring
  obtain ⟨ie, hie_lo, hie_hi⟩ := exists_fin_interval 8 (by decide)
    (show 0 ≤ 2 * eta by linarith) (show 2 * eta ≤ 1 by linarith)
  obtain ⟨it, hit_lo, hit_hi⟩ := exists_fin_interval 8 (by decide) ht_nn ht_le
  have hη_lo : (ie.val : ℝ) / 16 ≤ eta := by push_cast at hie_lo ⊢; linarith
  have hη_hi : eta ≤ ((ie.val + 1 : ℕ) : ℝ) / 16 := by push_cast at hie_hi ⊢; linarith
  have heB : Bmem (B.hull (B.ofRat (Int.ofNat ie.val) 16) (B.ofRat (Int.ofNat (ie.val + 1)) 16)) eta :=
    Bmem_hull_of_Icc (by simpa using Bmem_ofRat (Int.ofNat ie.val) 16)
      (by simpa using Bmem_ofRat (Int.ofNat (ie.val + 1)) 16)
      (by push_cast; linarith) hη_lo hη_hi
  have htB : Bmem (B.hull (B.ofRat (Int.ofNat it.val) 8) (B.ofRat (Int.ofNat (it.val + 1)) 8)) t :=
    Bmem_hull_of_Icc (by simpa using Bmem_ofRat (Int.ofNat it.val) 8)
      (by simpa using Bmem_ofRat (Int.ofNat (it.val + 1)) 8)
      (by push_cast; linarith) hit_lo hit_hi
  have hdenomB := Bmem_sub (Bmem_sub Bmem_two htB) heB
  have hok := checkReg1_ok ie it
  unfold checkReg1Box at hok
  dsimp only [] at hok
  obtain ⟨hk4, h1⟩ := band_eq_true_iff.mp hok
  obtain ⟨hk6, h2⟩ := band_eq_true_iff.mp h1
  obtain ⟨hk8, h3⟩ := band_eq_true_iff.mp h2
  obtain ⟨hm4, h4⟩ := band_eq_true_iff.mp h3
  obtain ⟨hm6, hm8⟩ := band_eq_true_iff.mp h4
  have hdiv_eq : ∀ u : ℝ, (u - 1) / eta / (2 - t - eta) = (u - 1) / (eta * (2 - t - eta)) :=
    fun u => by rw [div_div]
  rw [hb_eq, hv_eq, he_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hdiv_eq]
    exact B.le_sound hk4 (Bmem_div (Bmem_quotPoly4B heB htB hη_pos.ne') hdenomB)
      (by simpa using Bmem_ofInt (Int.ofNat K4Cap))
  · rw [← hdiv_eq]
    exact B.le_sound hk6 (Bmem_div (Bmem_quotPoly6B heB htB hη_pos.ne') hdenomB)
      (by simpa using Bmem_ofInt (Int.ofNat K6Cap))
  · rw [← hdiv_eq]
    exact B.le_sound hk8 (Bmem_div (Bmem_quotPoly8B heB htB hη_pos.ne') hdenomB)
      (by simpa using Bmem_ofInt (Int.ofNat K8Cap))
  · exact B.le_sound hm4 (Bmem_M4Reg1B heB htB hη_pos ht_nn hd_pos)
      (by simpa using Bmem_ofInt (Int.ofNat M4Cap))
  · exact B.le_sound hm6 (Bmem_M6Reg1B heB htB hη_pos ht_nn hd_pos)
      (by simpa using Bmem_ofInt (Int.ofNat M6Cap))
  · exact B.le_sound hm8 (Bmem_M8Reg1B heB htB hη_pos ht_nn hd_pos)
      (by simpa using Bmem_ofInt (Int.ofNat M8Cap))

/-- Uniform certified bounds `(K_m, M_m)` on Region 2 (`β ∈ [k/20, (k+1)/20]`, Table-2 cap). -/
theorem reg2_bounds (k : Fin 10) {b v : ℝ}
    (hb_lo : (k.val : ℝ) / 20 ≤ b) (hb_hi : b ≤ ((k.val + 1 : ℕ) : ℝ) / 20)
    (hv_nn : 0 ≤ v) (hbv : b + v ≤ 1)
    (hW1 : b ^ 2 + v ≤ (table2CapNum k : ℝ) / 200) :
    let e := 1 - b ^ 2 - v
    (ub4R b v - 1) / e ≤ (K4Cap : ℝ) ∧
    (ub6R b v - 1) / e ≤ (K6Cap : ℝ) ∧
    (ub8R b v - 1) / e ≤ (K8Cap : ℝ) ∧
    M4NumR b v / Real.sqrt e ≤ (M4Cap : ℝ) ∧
    M6NumR b v / Real.sqrt e ≤ (M6Cap : ℝ) ∧
    M8NumR b v / Real.sqrt e ≤ (M8Cap : ℝ) := by
  intro e
  have hcap_lt200 : table2CapNum k < 200 := by fin_cases k <;> decide
  have hk_le : k.val ≤ 9 := Nat.lt_succ_iff.mp k.isLt
  have hk2_le : k.val * k.val ≤ 2 * table2CapNum k := by fin_cases k <;> decide
  have hk20_le : 20 * k.val ≤ 400 := by omega
  have hv_le1 : v ≤ ((400 - 20 * k.val : ℕ) : ℝ) / 400 := by
    rw [Nat.cast_sub hk20_le]; push_cast; linarith
  have hv_le2 : v ≤ ((2 * table2CapNum k - k.val * k.val : ℕ) : ℝ) / 400 := by
    rw [Nat.cast_sub hk2_le]; push_cast
    have hb2_ge : ((k.val : ℝ) / 20) ^ 2 ≤ b ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (k.val : ℝ) / 20 by positivity]
    nlinarith
  have hv_le : v ≤ (vMaxNum k : ℝ) / 400 := by
    unfold vMaxNum Nat.min
    rcases le_total (400 - 20 * k.val) (2 * table2CapNum k - k.val * k.val) with h | h
    · rw [min_eq_left h]; exact hv_le1
    · rw [min_eq_right h]; exact hv_le2
  have hepsLo_pos : (0 : ℝ) < ((200 - table2CapNum k : ℕ) : ℝ) / 200 := by
    have : 0 < 200 - table2CapNum k := Nat.sub_pos_of_lt hcap_lt200
    positivity
  have he_lo : ((200 - table2CapNum k : ℕ) : ℝ) / 200 ≤ e := by
    rw [Nat.cast_sub hcap_lt200.le]; push_cast; simp only [e]; linarith
  have he_hi : e ≤ 1 := by simp only [e]; nlinarith [sq_nonneg b]
  have hbB : Bmem (B.hull (B.ofRat (Int.ofNat k.val) 20) (B.ofRat (Int.ofNat (k.val + 1)) 20)) b :=
    Bmem_hull_of_Icc (by simpa using Bmem_ofRat (Int.ofNat k.val) 20)
      (by simpa using Bmem_ofRat (Int.ofNat (k.val + 1)) 20)
      (by push_cast; linarith) hb_lo hb_hi
  have hvB : Bmem (B.hull B.zero (B.ofRat (Int.ofNat (vMaxNum k)) 400)) v :=
    Bmem_hull_of_Icc Bmem_zero (by simpa using Bmem_ofRat (Int.ofNat (vMaxNum k)) 400)
      (by positivity) hv_nn hv_le
  have hepsLoB : Bmem (B.ofRat (Int.ofNat (200 - table2CapNum k)) 200)
      (((200 - table2CapNum k : ℕ) : ℝ) / 200) := by
    simpa using Bmem_ofRat (Int.ofNat (200 - table2CapNum k)) 200
  have hepsB : Bmem (B.hull (B.ofRat (Int.ofNat (200 - table2CapNum k)) 200) B.one) e :=
    Bmem_hull_of_Icc hepsLoB Bmem_one (by linarith) he_lo he_hi
  have hseB : Bmem (B.sqrt (B.ofRat (Int.ofNat (200 - table2CapNum k)) 200))
      (Real.sqrt (((200 - table2CapNum k : ℕ) : ℝ) / 200)) := Bmem_sqrt hepsLoB
  have hok := checkReg2_ok k
  unfold checkReg2Piece at hok
  dsimp only [] at hok
  obtain ⟨hk4, h1⟩ := band_eq_true_iff.mp hok
  obtain ⟨hk6, h2⟩ := band_eq_true_iff.mp h1
  obtain ⟨hk8, h3⟩ := band_eq_true_iff.mp h2
  obtain ⟨hm4, h4⟩ := band_eq_true_iff.mp h3
  obtain ⟨hm6, hm8⟩ := band_eq_true_iff.mp h4
  have hsq_le : Real.sqrt (((200 - table2CapNum k : ℕ) : ℝ) / 200) ≤ Real.sqrt e :=
    Real.sqrt_le_sqrt he_lo
  have hsq_pos : 0 < Real.sqrt (((200 - table2CapNum k : ℕ) : ℝ) / 200) :=
    Real.sqrt_pos.mpr hepsLo_pos
  have hb_nn : 0 ≤ b := le_trans (by positivity) hb_lo
  have hM4_nn : 0 ≤ M4NumR b v := by unfold M4NumR; positivity
  have hM6_nn : 0 ≤ M6NumR b v := by unfold M6NumR; positivity
  have hM8_nn : 0 ≤ M8NumR b v := by unfold M8NumR; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact B.le_sound hk4 (Bmem_div (Bmem_sub (Bmem_ub4B hbB hvB) Bmem_one) hepsB)
      (by simpa using Bmem_ofInt (Int.ofNat K4Cap))
  · exact B.le_sound hk6 (Bmem_div (Bmem_sub (Bmem_ub6B hbB hvB) Bmem_one) hepsB)
      (by simpa using Bmem_ofInt (Int.ofNat K6Cap))
  · exact B.le_sound hk8 (Bmem_div (Bmem_sub (Bmem_ub8B hbB hvB) Bmem_one) hepsB)
      (by simpa using Bmem_ofInt (Int.ofNat K8Cap))
  · exact le_trans (div_le_div_of_nonneg_left hM4_nn hsq_pos hsq_le)
      (B.le_sound hm4 (Bmem_div (Bmem_M4NumB hbB hvB) hseB)
        (by simpa using Bmem_ofInt (Int.ofNat M4Cap)))
  · exact le_trans (div_le_div_of_nonneg_left hM6_nn hsq_pos hsq_le)
      (B.le_sound hm6 (Bmem_div (Bmem_M6NumB hbB hvB) hseB)
        (by simpa using Bmem_ofInt (Int.ofNat M6Cap)))
  · exact le_trans (div_le_div_of_nonneg_left hM8_nn hsq_pos hsq_le)
      (B.le_sound hm8 (Bmem_div (Bmem_M8NumB hbB hvB) hseB)
        (by simpa using Bmem_ofInt (Int.ofNat M8Cap)))

/-! ## 4. Step B: Real Contribution Functions and `total(ρ) < 36` on `(0, 3/20]` -/

noncomputable def A4R : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4)
noncomputable def A6R : ℝ := (15 : ℝ) ^ ((1 : ℝ) / 6)
noncomputable def A8R : ℝ := (105 : ℝ) ^ ((1 : ℝ) / 8)

def t3TermR (binom : ℕ) (A : ℝ) (m j : ℕ) (r : ℝ) : ℝ :=
  (binom : ℝ) * A ^ (m - j) * (((m - 1 : ℕ) : ℝ) ^ j * r ^ (m + j - 2))

noncomputable def contrib4R (r : ℝ) : ℝ :=
  ((K4Cap : ℝ) * r ^ 2 + (4 * (M4Cap : ℝ)) * r ^ 4 +
    (t3TermR 6 A4R 4 2 r + t3TermR 4 A4R 4 3 r + t3TermR 1 A4R 4 4 r)) / (1 - r ^ 2)

noncomputable def contrib6R (r : ℝ) : ℝ :=
  ((K6Cap : ℝ) * r ^ 4 + (6 * (M6Cap : ℝ)) * r ^ 6 +
    (t3TermR 15 A6R 6 2 r + t3TermR 20 A6R 6 3 r + t3TermR 15 A6R 6 4 r +
     t3TermR 6 A6R 6 5 r + t3TermR 1 A6R 6 6 r)) / (1 - r ^ 2)

noncomputable def contrib8R (r : ℝ) : ℝ :=
  ((K8Cap : ℝ) * r ^ 6 + (8 * (M8Cap : ℝ)) * r ^ 8 +
    (t3TermR 28 A8R 8 2 r + t3TermR 56 A8R 8 3 r + t3TermR 70 A8R 8 4 r +
     t3TermR 56 A8R 8 5 r + t3TermR 28 A8R 8 6 r + t3TermR 8 A8R 8 7 r +
     t3TermR 1 A8R 8 8 r)) / (1 - r ^ 2)

lemma A4R_pos : 0 < A4R := Real.rpow_pos_of_pos (by norm_num) _
lemma A6R_pos : 0 < A6R := Real.rpow_pos_of_pos (by norm_num) _
lemma A8R_pos : 0 < A8R := Real.rpow_pos_of_pos (by norm_num) _

lemma A4R_pow4 : A4R ^ 4 = 3 := by
  unfold A4R; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

lemma A6R_pow6 : A6R ^ 6 = 15 := by
  unfold A6R; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

lemma A8R_pow8 : A8R ^ 8 = 105 := by
  unfold A8R; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma Bmem_A4B : Bmem A4B A4R :=
  Bmem_rpow Bmem_three (by simpa using Bmem_ofRat 1 4)

private lemma Bmem_A6B : Bmem A6B A6R :=
  Bmem_rpow (by simpa using Bmem_ofInt 15) (by simpa using Bmem_ofRat 1 6)

private lemma Bmem_A8B : Bmem A8B A8R :=
  Bmem_rpow (by simpa using Bmem_ofInt 105) (by simpa using Bmem_ofRat 1 8)

private lemma Bmem_t3TermB {AB rB : B} {A r : ℝ} (hA : Bmem AB A) (hr : Bmem rB r)
    (binom m j : ℕ) :
    Bmem (t3TermB binom AB m j rB) (t3TermR binom A m j r) := by
  unfold t3TermB t3TermR
  exact Bmem_mul
    (Bmem_mul (by simpa using Bmem_ofInt (Int.ofNat binom)) (Bmem_powNat hA (m - j)))
    (Bmem_mul (Bmem_powNat (by simpa using Bmem_ofInt (Int.ofNat (m - 1))) j)
              (Bmem_powNat hr (m + j - 2)))

private lemma Bmem_contrib4B {rB : B} {r : ℝ} (hr : Bmem rB r) :
    Bmem (contrib4B rB) (contrib4R r) := by
  unfold contrib4B contrib4R
  exact Bmem_div
    (Bmem_add
      (Bmem_add
        (Bmem_mul (by simpa using Bmem_ofInt (Int.ofNat K4Cap)) (Bmem_powNat hr 2))
        (Bmem_mul (Bmem_mul Bmem_four (by simpa using Bmem_ofInt (Int.ofNat M4Cap))) (Bmem_powNat hr 4)))
      (Bmem_add (Bmem_add (Bmem_t3TermB Bmem_A4B hr 6 4 2) (Bmem_t3TermB Bmem_A4B hr 4 4 3))
                (Bmem_t3TermB Bmem_A4B hr 1 4 4)))
    (Bmem_sub Bmem_one (Bmem_sq hr))

private lemma Bmem_contrib6B {rB : B} {r : ℝ} (hr : Bmem rB r) :
    Bmem (contrib6B rB) (contrib6R r) := by
  unfold contrib6B contrib6R
  exact Bmem_div
    (Bmem_add
      (Bmem_add
        (Bmem_mul (by simpa using Bmem_ofInt (Int.ofNat K6Cap)) (Bmem_powNat hr 4))
        (Bmem_mul (Bmem_mul Bmem_six (by simpa using Bmem_ofInt (Int.ofNat M6Cap))) (Bmem_powNat hr 6)))
      (Bmem_add (Bmem_add (Bmem_add (Bmem_add
        (Bmem_t3TermB Bmem_A6B hr 15 6 2) (Bmem_t3TermB Bmem_A6B hr 20 6 3))
        (Bmem_t3TermB Bmem_A6B hr 15 6 4))
        (Bmem_t3TermB Bmem_A6B hr 6 6 5))
        (Bmem_t3TermB Bmem_A6B hr 1 6 6)))
    (Bmem_sub Bmem_one (Bmem_sq hr))

private lemma Bmem_contrib8B {rB : B} {r : ℝ} (hr : Bmem rB r) :
    Bmem (contrib8B rB) (contrib8R r) := by
  unfold contrib8B contrib8R
  exact Bmem_div
    (Bmem_add
      (Bmem_add
        (Bmem_mul (by simpa using Bmem_ofInt (Int.ofNat K8Cap)) (Bmem_powNat hr 6))
        (Bmem_mul (Bmem_mul Bmem_eight (by simpa using Bmem_ofInt (Int.ofNat M8Cap))) (Bmem_powNat hr 8)))
      (Bmem_add (Bmem_add (Bmem_add (Bmem_add (Bmem_add (Bmem_add
        (Bmem_t3TermB Bmem_A8B hr 28 8 2) (Bmem_t3TermB Bmem_A8B hr 56 8 3))
        (Bmem_t3TermB Bmem_A8B hr 70 8 4))
        (Bmem_t3TermB Bmem_A8B hr 56 8 5))
        (Bmem_t3TermB Bmem_A8B hr 28 8 6))
        (Bmem_t3TermB Bmem_A8B hr 8 8 7))
        (Bmem_t3TermB Bmem_A8B hr 1 8 8)))
    (Bmem_sub Bmem_one (Bmem_sq hr))

/-- Certified strict inequality at `ρ = 3/20`: `126 c_4 + 84 c_6 + 9 c_8 < 36`. -/
theorem total_at_3_20_lt_36 :
    126 * contrib4R (3 / 20) + 84 * contrib6R (3 / 20) + 9 * contrib8R (3 / 20) < 36 := by
  have hrB : Bmem (B.ofRat 3 20) ((3 : ℝ) / 20) := by simpa using Bmem_ofRat 3 20
  have htot := Bmem_add
    (Bmem_add (Bmem_mul (by simpa using Bmem_ofInt 126) (Bmem_contrib4B hrB))
              (Bmem_mul (by simpa using Bmem_ofInt 84) (Bmem_contrib6B hrB)))
    (Bmem_mul Bmem_nine (Bmem_contrib8B hrB))
  have hok := checkTotalLt36_ok
  unfold checkTotalLt36 at hok
  exact B.lt_sound hok htot (by simpa using Bmem_ofInt 36)

private lemma t3TermR_mono {A : ℝ} (hA : 0 ≤ A) (binom m j : ℕ) {r₁ r₂ : ℝ}
    (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    t3TermR binom A m j r₁ ≤ t3TermR binom A m j r₂ := by
  unfold t3TermR
  have hc : 0 ≤ (binom : ℝ) * A ^ (m - j) := by positivity
  have hm : 0 ≤ ((m - 1 : ℕ) : ℝ) ^ j := by positivity
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h12 _) hm) hc

theorem total_lt_36_of_Ioc {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 3 / 20) :
    126 * contrib4R ρ + 84 * contrib6R ρ + 9 * contrib8R ρ < 36 := by
  have hden_pos : 0 < 1 - (3 / 20 : ℝ) ^ 2 := by norm_num
  have hden_le : 1 - (3 / 20 : ℝ) ^ 2 ≤ 1 - ρ ^ 2 := by nlinarith
  have hA4 := A4R_pos.le
  have hA6 := A6R_pos.le
  have hA8 := A8R_pos.le
  have hc4 : contrib4R ρ ≤ contrib4R (3 / 20) := by
    unfold contrib4R
    refine div_le_div₀ (by unfold t3TermR; positivity) ?_ hden_pos hden_le
    gcongr
    · exact t3TermR_mono hA4 6 4 2 hρ0.le hρ
    · exact t3TermR_mono hA4 4 4 3 hρ0.le hρ
    · exact t3TermR_mono hA4 1 4 4 hρ0.le hρ
  have hc6 : contrib6R ρ ≤ contrib6R (3 / 20) := by
    unfold contrib6R
    refine div_le_div₀ (by unfold t3TermR; positivity) ?_ hden_pos hden_le
    gcongr
    · exact t3TermR_mono hA6 15 6 2 hρ0.le hρ
    · exact t3TermR_mono hA6 20 6 3 hρ0.le hρ
    · exact t3TermR_mono hA6 15 6 4 hρ0.le hρ
    · exact t3TermR_mono hA6 6 6 5 hρ0.le hρ
    · exact t3TermR_mono hA6 1 6 6 hρ0.le hρ
  have hc8 : contrib8R ρ ≤ contrib8R (3 / 20) := by
    unfold contrib8R
    refine div_le_div₀ (by unfold t3TermR; positivity) ?_ hden_pos hden_le
    gcongr
    · exact t3TermR_mono hA8 28 8 2 hρ0.le hρ
    · exact t3TermR_mono hA8 56 8 3 hρ0.le hρ
    · exact t3TermR_mono hA8 70 8 4 hρ0.le hρ
    · exact t3TermR_mono hA8 56 8 5 hρ0.le hρ
    · exact t3TermR_mono hA8 28 8 6 hρ0.le hρ
    · exact t3TermR_mono hA8 8 8 7 hρ0.le hρ
    · exact t3TermR_mono hA8 1 8 8 hρ0.le hρ
  linarith [total_at_3_20_lt_36]

end YuQ9.Exterior


