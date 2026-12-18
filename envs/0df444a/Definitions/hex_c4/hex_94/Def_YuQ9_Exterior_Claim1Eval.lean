-- Prove2me | Definitions.hex_c4.hex_94.Def_YuQ9_Exterior_Claim1Eval
-- name    : YuQ9_Exterior_Claim1Eval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:30:18.69961+00:00
-- url     : https://prove2.me/theorems/c4947fe2-0775-5232-a958-898f3703fe0a
-- title:
--   Upstream lift: YuQ9.Exterior.Claim1Eval
-- statement:
--   Verbatim lift of the upstream file `YuQ9.Exterior.Claim1Eval` from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: High-`β` Hölder upper bound `ψ(b) = b² + √(3 (1 - b)³)`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names; no absolute-value bars were rewritten, because no card in this import closure defines its own absolute value.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_8e.hex_66.Def_YuQ9_Cert_Ball96Ext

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


