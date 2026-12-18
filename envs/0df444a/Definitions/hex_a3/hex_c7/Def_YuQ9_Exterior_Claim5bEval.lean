-- Prove2me | Definitions.hex_a3.hex_c7.Def_YuQ9_Exterior_Claim5bEval
-- name    : YuQ9_Exterior_Claim5bEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:31:59.514619+00:00
-- url     : https://prove2.me/theorems/a3c7580d-0ac3-5e04-b1cb-f51f695ff2f2
-- title:
--   Upstream lift: YuQ9.Exterior.Claim5bEval
-- statement:
--   Verbatim lift of the upstream file `YuQ9.Exterior.Claim5bEval` from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Explicit binary subdivision tree over `[a, b]` (midpoint splits). -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names; no absolute-value bars were rewritten, because no card in this import closure defines its own absolute value.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_8e.hex_66.Def_YuQ9_Cert_Ball96Ext

/-!
# `YuQ9.Exterior.Claim5bEval`: Pure-Kernel Ball96Ext Checks for Claim 5b (`ρ ∈ [99/100, 1)`)

Pure `Init` + `YuQ9.Cert.Ball96Ext` (ZERO Mathlib imports) so all numerical checks run
via `decide +kernel` at GMP speed:
* **Discrete band `[99/100, 9999/10000]`**: all `10` contiguous rational Courtade–Kumar
  intervals from `refs/q9_audit_bundle/exterior_q9_certs.json`, certifying
  `Φ(u) ≤ cap` on `[0, 1 - 10⁻⁸]` via 2nd-order Taylor-Lagrange bisection trees (`IvTree`),
  the tiny-tail bound on `[1 - 10⁻⁸, 1]`, and strict positivity of the master margin.
* **Analytic tail `[9999/10000, 1)`**: `c₂ = 780`, `A = 650`, `c₃,max = 650 / ln 20000`,
  certifying `Φ(u) ≤ 0` on `[0, 99/100]` via an 8-leaf `IvTree`, and strict positivity of
  `780 · (35/32) + 325 - (650 / (2 ln 20000)) · (1/20000)^(347/6250) - 1152 > 0`.
-/

namespace YuQ9.Exterior.Claim5bEval

open YuHalf.Cert

/-! ## Binary Subdivision Tree and Potential Enclosures -/

/-- Explicit binary subdivision tree over `[a, b]` (midpoint splits). -/
inductive IvTree where
  | leaf : IvTree
  | split : IvTree → IvTree → IvTree
  deriving Repr, DecidableEq

/-- `F₉(u) = 36 u² + 126 u⁴ + 84 u⁶ + 9 u⁸` (Horner in `u²`). -/
def F9B (u : B) : B :=
  B.withStrict (B.sq u) fun u2 =>
    B.mul (B.add (B.mul (B.add (B.mul (B.add (B.mul (B.ofInt 9) u2) (B.ofInt 84)) u2)
      (B.ofInt 126)) u2) (B.ofInt 36)) u2

/-- `F₉'(u) = 72 u + 504 u³ + 504 u⁵ + 72 u⁷`. -/
def F9pB (u : B) : B :=
  B.withStrict (B.sq u) fun u2 =>
    B.mul u (B.add (B.mul (B.add (B.mul (B.add (B.mul (B.ofInt 72) u2) (B.ofInt 504)) u2)
      (B.ofInt 504)) u2) (B.ofInt 72))

/-- `F₉''(u) = 72 + 1512 u² + 2520 u⁴ + 504 u⁶`. -/
def F9ppB (u : B) : B :=
  B.withStrict (B.sq u) fun u2 =>
    B.add (B.mul (B.add (B.mul (B.add (B.mul (B.ofInt 504) u2) (B.ofInt 2520)) u2)
      (B.ofInt 1512)) u2) (B.ofInt 72)

/-- `|x| = max x (-x)`. -/
def absB (a : B) : B :=
  B.max a (B.neg a)

/-- Potential `Φ(u) = c₂ (1 - u)(1 + u - rl²) + c₃ h₂((1 + u)/2) - (255 - F₉(u))`. -/
def phiB (c2 c3 rl2 u : B) : B :=
  let t1 := B.mul c2 (B.mul (B.sub B.one u) (B.sub (B.add B.one u) rl2))
  let t2 := B.mul c3 (B.h2Ball (B.scalePow2 (B.add B.one u) (-1)))
  let t3 := B.sub (B.ofInt 255) (F9B u)
  B.sub (B.add t1 t2) t3

/-- Derivative `Φ'(u) = c₂ (rl² - 2 u) + (c₃ / 2) ln((1 - u)/(1 + u)) + F₉'(u)`. -/
def phipB (c2 c3 rl2 u : B) : B :=
  let t1 := B.mul c2 (B.sub rl2 (B.scalePow2 u 1))
  let t2 := B.mul (B.scalePow2 c3 (-1)) (B.log (B.div (B.sub B.one u) (B.add B.one u)))
  B.add (B.add t1 t2) (F9pB u)

/-- Second-order Taylor upper bound on `[aNum/den, bNum/den]` (`aNum ≤ bNum < den`):
`Φ(m) + |Φ'(m)| h + (1/2) max(0, F₉''(b) - 2 c₂ - c₃ / (1 - a²)) h² ≤ cap`,
where `m = (a + b)/2` and `h = (b - a)/2`. -/
def checkPhiLeaf (c2 c3 rl2 cap : B) (aNum bNum den : Nat) : Bool :=
  B.withStrict (B.ofRat (Int.ofNat aNum) den) fun aB =>
  B.withStrict (B.ofRat (Int.ofNat bNum) den) fun bB =>
  B.withStrict (B.ofRat (Int.ofNat (Nat.add aNum bNum)) (Nat.mul 2 den)) fun mB =>
  B.withStrict (B.ofRat (Int.ofNat (Nat.sub bNum aNum)) (Nat.mul 2 den)) fun hB =>
    let m2Raw := B.sub (B.sub (F9ppB bB) (B.scalePow2 c2 1)) (B.div c3 (B.sub B.one (B.sq aB)))
    let m2Pos := B.max B.zero m2Raw
    let ub := B.add (B.add (phiB c2 c3 rl2 mB) (B.mul (absB (phipB c2 c3 rl2 mB)) hB))
      (B.scalePow2 (B.mul m2Pos (B.sq hB)) (-1))
    B.le ub cap

/-- Walk an `IvTree`, verifying `checkPhiLeaf` at every leaf with exact dyadic midpoint splits. -/
def checkPhiTree (c2 c3 rl2 cap : B) : IvTree → Nat → Nat → Nat → Bool
  | .leaf, aNum, bNum, den => checkPhiLeaf c2 c3 rl2 cap aNum bNum den
  | .split l r, aNum, bNum, den =>
    let mid := Nat.add aNum bNum
    let den2 := Nat.mul 2 den
    band (checkPhiTree c2 c3 rl2 cap l (Nat.mul 2 aNum) mid den2)
         (checkPhiTree c2 c3 rl2 cap r mid (Nat.mul 2 bNum) den2)

/-! ## Part 1: Analytic Tail `[9999/10000, 1)` -/

/-- `c₃,max = 650 / ln(20000)`. -/
def c3MaxB : B :=
  B.div (B.ofInt 650) (B.log (B.ofInt 20000))

/-- 8-leaf subdivision tree certifying `Φ(u) ≤ 0` on `[0, 99/100]` for the analytic tail. -/
def tailBodyTree : IvTree :=
  .split (.split .leaf (.split .leaf .leaf))
         (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf)))

/-- Certifies `Φ(u) ≤ 0` for all `u ∈ [0, 99/100]` at `c₂ = 780`, `c₃ = c₃,max`, `rl = 9999/10000`. -/
def checkTailBody : Bool :=
  B.withStrict (B.ofInt 780) fun c2 =>
  B.withStrict c3MaxB fun c3 =>
  B.withStrict (B.sq (B.ofRat 9999 10000)) fun rl2 =>
    checkPhiTree c2 c3 rl2 B.zero tailBodyTree 0 99 100

/-- Analytic tail final margin:
`780 · (35/32) + 325 - (650 / (2 ln 20000)) · (1/20000)^(347/6250) - 1152 > 0`. -/
def checkTailMargin : Bool :=
  let nuDivEpsHi :=
    B.mul (B.div (B.ofInt 650) (B.scalePow2 (B.log (B.ofInt 20000)) 1))
          (B.rpow (B.ofRat 1 20000) (B.ofRat 347 6250))
  let margin :=
    B.sub (B.sub (B.add (B.ofRat 27300 32) (B.ofInt 325)) nuDivEpsHi) (B.ofInt 1152)
  B.pos margin

theorem checkTailBody_ok : checkTailBody = true := by decide +kernel
theorem checkTailMargin_ok : checkTailMargin = true := by decide +kernel

/-! ## Part 2: Discrete Band `[99/100, 9999/10000]` (10 Contiguous Intervals) -/

/-- Exact rational parameters for one discrete Courtade–Kumar interval `[rl, rh]`. -/
structure CKBox where
  rlNum  : Nat
  rhNum  : Nat
  rDen   : Nat
  c2Num  : Nat
  c2Den  : Nat
  c3Num  : Nat
  c3Den  : Nat
  capNum : Nat
  tree   : IvTree

/-- All `10` contiguous Courtade–Kumar intervals covering `[99/100, 9999/10000]`
from `refs/q9_audit_bundle/exterior_q9_certs.json` (with `cap = capNum / 1000000`). -/
def ckBoxes : Fin 10 → CKBox
  | ⟨0, _⟩ => {
      rlNum := 1980, rhNum := 1981, rDen := 2000,
      c2Num := 1716, c2Den := 5, c3Num := 1306, c3Den := 5, capNum := 638733,
      tree := .split (.split .leaf (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))) (.split (.split .leaf .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))))) }
  | ⟨1, _⟩ => {
      rlNum := 1981, rhNum := 1983, rDen := 2000,
      c2Num := 1846, c2Den := 5, c3Num := 1251, c3Den := 5, capNum := 566231,
      tree := .split (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))) (.split (.split .leaf .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf .leaf) (.split .leaf .leaf)))))))) }
  | ⟨2, _⟩ => {
      rlNum := 1983, rhNum := 1986, rDen := 2000,
      c2Num := 4137, c2Den := 10, c3Num := 2311, c3Den := 10, capNum := 447450,
      tree := .split (.split .leaf (.split .leaf (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))))))) }
  | ⟨3, _⟩ => {
      rlNum := 993, rhNum := 994, rDen := 1000,
      c2Num := 2163, c2Den := 5, c3Num := 1119, c3Den := 5, capNum := 447099,
      tree := .split (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))) }
  | ⟨4, _⟩ => {
      rlNum := 994, rhNum := 995, rDen := 1000,
      c2Num := 2337, c2Den := 5, c3Num := 1044, c3Den := 5, capNum := 373590,
      tree := .split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))))) }
  | ⟨5, _⟩ => {
      rlNum := 1990, rhNum := 1993, rDen := 2000,
      c2Num := 5353, c2Den := 10, c3Num := 357, c3Den := 2, capNum := 216646,
      tree := .split (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) .leaf) .leaf) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf))))))))) }
  | ⟨6, _⟩ => {
      rlNum := 1993, rhNum := 1996, rDen := 2000,
      c2Num := 6061, c2Den := 10, c3Num := 1469, c3Den := 10, capNum := 103606,
      tree := .split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))))))) }
  | ⟨7, _⟩ => {
      rlNum := 998, rhNum := 999, rDen := 1000,
      c2Num := 3321, c2Den := 5, c3Num := 606, c3Den := 5, capNum := 52134,
      tree := .split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf)) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf))))))))) }
  | ⟨8, _⟩ => {
      rlNum := 9990, rhNum := 9996, rDen := 10000,
      c2Num := 7161, c2Den := 10, c3Num := 489, c3Den := 5, capNum := 18666,
      tree := .split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)) .leaf)) (.split .leaf .leaf)) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))))))) }
  | ⟨9, _⟩ => {
      rlNum := 9996, rhNum := 9999, rDen := 10000,
      c2Num := 780, c2Den := 1, c3Num := 67, c3Den := 1, capNum := 1526,
      tree := .split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf))))))))))))) }

/-- Certifies one discrete Courtade–Kumar interval `[rl, rh]`:
1. `Φ(u) ≤ cap` on `[0, 1 - 10⁻⁸]` via `checkPhiTree`,
2. `c₂ · 10⁻⁸ · (2 - rl²) + c₃ · h₂(10⁻⁸ / 2) ≤ cap` (tiny tail `[1 - 10⁻⁸, 1]`),
3. Master margin `c₂ (1 + rh - (29/32) rh²) + c₃ h₂((1 + rl)/2)/(1 - rl) - cap/(1 - rh) - (255 - F₉(rh))/(1 - rh) > 0`. -/
def checkCKBox (bx : CKBox) : Bool :=
  B.withStrict (B.ofRat (Int.ofNat bx.rlNum) bx.rDen) fun rl =>
  B.withStrict (B.ofRat (Int.ofNat bx.rhNum) bx.rDen) fun rh =>
  B.withStrict (B.sq rl) fun rl2 =>
  B.withStrict (B.sq rh) fun rh2 =>
  B.withStrict (B.ofRat (Int.ofNat bx.c2Num) bx.c2Den) fun c2 =>
  B.withStrict (B.ofRat (Int.ofNat bx.c3Num) bx.c3Den) fun c3 =>
  B.withStrict (B.ofRat (Int.ofNat bx.capNum) 1000000) fun cap =>
    let okBody := checkPhiTree c2 c3 rl2 cap bx.tree 0 99999999 100000000
    let etaTiny := B.ofRat 1 100000000
    let tinyUb := B.add (B.mul c2 (B.mul etaTiny (B.sub B.two rl2)))
      (B.mul c3 (B.h2Ball (B.scalePow2 etaTiny (-1))))
    let okTiny := B.le tinyUb cap
    let wB := B.ofRat 29 32
    let margin :=
      B.sub
        (B.sub
          (B.add
            (B.mul c2 (B.sub (B.add B.one rh) (B.mul wB rh2)))
            (B.mul c3 (B.div (B.h2Ball (B.scalePow2 (B.add B.one rl) (-1))) (B.sub B.one rl))))
          (B.div cap (B.sub B.one rh)))
        (B.div (B.sub (B.ofInt 255) (F9B rh)) (B.sub B.one rh))
    let okMargin := B.pos margin
    band okBody (band okTiny okMargin)

theorem checkCKBoxes_ok : ∀ k : Fin 10, checkCKBox (ckBoxes k) = true := by
  decide +kernel

end YuQ9.Exterior.Claim5bEval


