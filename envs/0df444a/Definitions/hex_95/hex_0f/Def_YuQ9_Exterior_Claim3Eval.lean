-- Prove2me | Definitions.hex_95.hex_0f.Def_YuQ9_Exterior_Claim3Eval
-- name    : YuQ9_Exterior_Claim3Eval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:23:30.711315+00:00
-- url     : https://prove2.me/theorems/950ffd76-0cc4-5aa8-b47a-9cda79689617
-- title:
--   YuQ9.Exterior.Claim3Eval: verbatim lift of upstream YuQ9/Exterior/Claim3Eval.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Exterior/Claim3Eval.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 49 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 560-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_8e.hex_66.Def_YuQ9_Cert_Ball96Ext
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim3Eval`: Pure-Kernel Certificates for Claim 3 (Proposition 2.3)

Pure `Init` + `YuQ9.Cert.Ball96Ext` (ZERO Mathlib imports) so all numerical and exact-integer
Bernstein polynomial checks run via `decide +kernel` at GMP speed:
* Exact integer 3D monomial-to-Bernstein conversion (`subLinear8`, `monToBern8`, `monToBern4`,
  `monToBern7`) and unrolled degree-7 de Casteljau midpoint subdivision (`dc7Left`, `dc7Right`)
  along the `s`-axis, certifying nonnegativity of the exact dual polynomial
  `pp(s, v, r) = -H_r(s u, s(1-u))/s + c₀ + c₁ s(1+v)/2 + c₃ s³(1+6v+v²)/8 + c₆ s v + c_R(1-r)`
  (where `v = (2 u - 1)² ∈ [0, 1]`) across:
  - the analytic tail `[15/16, 1]` (1 split on `s`),
  - all `16` contiguous interior boxes covering `[3/20, 15/16]` from
    `refs/q9_audit_bundle/exterior_q9_certs.json`.
* `Ball96Ext` expectation checks certifying strict negativity of the Bonami–Beckner + Parseval
  expectation upper bound on all `16` interior boxes and the analytic tail `[15/16, 1)`.
-/

namespace YuQ9.Exterior.Claim3Eval

open YuHalf.Cert

/-! ## Strict Call-by-Value Helpers and Fixed-Size Exact Integer Vectors -/

/-- Force call-by-value WHNF reduction of `n : Int` to an atomic GMP literal before calling `k`.
Mathematically `withInt z k = k z` by `cases z <;> cases ‹Nat› <;> rfl`. -/
def withInt {α : Type} (z : Int) (k : Int → α) : α :=
  match z with
  | Int.ofNat n => B.withNat n fun m => k (Int.ofNat m)
  | Int.negSucc n => B.withNat n fun m => k (Int.negSucc m)

theorem withInt_eq {α : Type} (z : Int) (k : Int → α) : withInt z k = k z := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

/-- Exact 5-tuple of integers (degree-4 polynomial in `v`). -/
structure Vec5 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  deriving Repr, DecidableEq

/-- Exact 8-tuple of integers (degree-7 polynomial in `s`). -/
structure Vec8 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int
  deriving Repr, DecidableEq

/-- Exact 9-tuple of integers (degree-8 polynomial in `r` or `t`). -/
structure Vec9 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int
  x8 : Int
  deriving Repr, DecidableEq

def Vec5.get (v : Vec5) : Fin 5 → Int
  | ⟨0, _⟩ => v.x0 | ⟨1, _⟩ => v.x1 | ⟨2, _⟩ => v.x2 | ⟨3, _⟩ => v.x3 | ⟨4, _⟩ => v.x4

def Vec8.get (v : Vec8) : Fin 8 → Int
  | ⟨0, _⟩ => v.x0 | ⟨1, _⟩ => v.x1 | ⟨2, _⟩ => v.x2 | ⟨3, _⟩ => v.x3
  | ⟨4, _⟩ => v.x4 | ⟨5, _⟩ => v.x5 | ⟨6, _⟩ => v.x6 | ⟨7, _⟩ => v.x7

def Vec9.get (v : Vec9) : Fin 9 → Int
  | ⟨0, _⟩ => v.x0 | ⟨1, _⟩ => v.x1 | ⟨2, _⟩ => v.x2 | ⟨3, _⟩ => v.x3 | ⟨4, _⟩ => v.x4
  | ⟨5, _⟩ => v.x5 | ⟨6, _⟩ => v.x6 | ⟨7, _⟩ => v.x7 | ⟨8, _⟩ => v.x8

def withVec5 {α : Type} (v : Vec5) (k : Vec5 → α) : α :=
  withInt v.x0 fun a0 => withInt v.x1 fun a1 => withInt v.x2 fun a2 =>
  withInt v.x3 fun a3 => withInt v.x4 fun a4 =>
    k ⟨a0, a1, a2, a3, a4⟩

def withVec8 {α : Type} (v : Vec8) (k : Vec8 → α) : α :=
  withInt v.x0 fun a0 => withInt v.x1 fun a1 => withInt v.x2 fun a2 => withInt v.x3 fun a3 =>
  withInt v.x4 fun a4 => withInt v.x5 fun a5 => withInt v.x6 fun a6 => withInt v.x7 fun a7 =>
    k ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩

def withVec9 {α : Type} (v : Vec9) (k : Vec9 → α) : α :=
  withInt v.x0 fun a0 => withInt v.x1 fun a1 => withInt v.x2 fun a2 =>
  withInt v.x3 fun a3 => withInt v.x4 fun a4 => withInt v.x5 fun a5 =>
  withInt v.x6 fun a6 => withInt v.x7 fun a7 => withInt v.x8 fun a8 =>
    k ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩

theorem withVec5_eq {α : Type} (v : Vec5) (k : Vec5 → α) : withVec5 v k = k v := by
  cases v; simp only [withVec5, withInt_eq]

theorem withVec8_eq {α : Type} (v : Vec8) (k : Vec8 → α) : withVec8 v k = k v := by
  cases v; simp only [withVec8, withInt_eq]

theorem withVec9_eq {α : Type} (v : Vec9) (k : Vec9 → α) : withVec9 v k = k v := by
  cases v; simp only [withVec9, withInt_eq]

/-! ## Exact 1D Linear Substitution, Monomial-to-Bernstein, and De Casteljau Splits -/

/-- Exact affine substitution `r = (rl + dr * t) / d` scaled by `d^8`:
`(subLinear8 rl dr d v)` gives the monomial coefficients in `t` of
`d^8 * ∑_{k=0}^8 v_k ((rl + dr * t) / d)^k`. -/
def subLinear8 (rl dr d : Int) (v : Vec9) : Vec9 :=
  withInt d fun d1 => withInt (d1 * d1) fun d2 => withInt (d2 * d1) fun d3 =>
  withInt (d3 * d1) fun d4 => withInt (d4 * d1) fun d5 => withInt (d5 * d1) fun d6 =>
  withInt (d6 * d1) fun d7 => withInt (d7 * d1) fun d8 =>
  withInt rl fun r1 => withInt (r1 * r1) fun r2 => withInt (r2 * r1) fun r3 =>
  withInt (r3 * r1) fun r4 => withInt (r4 * r1) fun r5 => withInt (r5 * r1) fun r6 =>
  withInt (r6 * r1) fun r7 => withInt (r7 * r1) fun r8 =>
  withInt dr fun dr1 => withInt (dr1 * dr1) fun dr2 => withInt (dr2 * dr1) fun dr3 =>
  withInt (dr3 * dr1) fun dr4 => withInt (dr4 * dr1) fun dr5 => withInt (dr5 * dr1) fun dr6 =>
  withInt (dr6 * dr1) fun dr7 => withInt (dr7 * dr1) fun dr8 =>
  { x0 := d8 * v.x0 + d7 * r1 * v.x1 + d6 * r2 * v.x2 + d5 * r3 * v.x3 + d4 * r4 * v.x4 +
          d3 * r5 * v.x5 + d2 * r6 * v.x6 + d1 * r7 * v.x7 + r8 * v.x8
    x1 := dr1 * (d7 * v.x1 + 2 * d6 * r1 * v.x2 + 3 * d5 * r2 * v.x3 + 4 * d4 * r3 * v.x4 +
          5 * d3 * r4 * v.x5 + 6 * d2 * r5 * v.x6 + 7 * d1 * r6 * v.x7 + 8 * r7 * v.x8)
    x2 := dr2 * (d6 * v.x2 + 3 * d5 * r1 * v.x3 + 6 * d4 * r2 * v.x4 + 10 * d3 * r3 * v.x5 +
          15 * d2 * r4 * v.x6 + 21 * d1 * r5 * v.x7 + 28 * r6 * v.x8)
    x3 := dr3 * (d5 * v.x3 + 4 * d4 * r1 * v.x4 + 10 * d3 * r2 * v.x5 + 20 * d2 * r3 * v.x6 +
          35 * d1 * r4 * v.x7 + 56 * r5 * v.x8)
    x4 := dr4 * (d4 * v.x4 + 5 * d3 * r1 * v.x5 + 15 * d2 * r2 * v.x6 + 35 * d1 * r3 * v.x7 +
          70 * r4 * v.x8)
    x5 := dr5 * (d3 * v.x5 + 6 * d2 * r1 * v.x6 + 21 * d1 * r2 * v.x7 + 56 * r3 * v.x8)
    x6 := dr6 * (d2 * v.x6 + 7 * d1 * r1 * v.x7 + 28 * r2 * v.x8)
    x7 := dr7 * (d1 * v.x7 + 8 * r1 * v.x8)
    x8 := dr8 * v.x8 }

/-- Exact degree-8 monomial-to-Bernstein conversion (scaled by `280 = lcm_{k≤8} C(8, k)`). -/
def monToBern8 (v : Vec9) : Vec9 :=
  { x0 := 280 * v.x0
    x1 := 280 * v.x0 + 35 * v.x1
    x2 := 280 * v.x0 + 70 * v.x1 + 10 * v.x2
    x3 := 280 * v.x0 + 105 * v.x1 + 30 * v.x2 + 5 * v.x3
    x4 := 280 * v.x0 + 140 * v.x1 + 60 * v.x2 + 20 * v.x3 + 4 * v.x4
    x5 := 280 * v.x0 + 175 * v.x1 + 100 * v.x2 + 50 * v.x3 + 20 * v.x4 + 5 * v.x5
    x6 := 280 * v.x0 + 210 * v.x1 + 150 * v.x2 + 100 * v.x3 + 60 * v.x4 + 30 * v.x5 + 10 * v.x6
    x7 := 280 * v.x0 + 245 * v.x1 + 210 * v.x2 + 175 * v.x3 + 140 * v.x4 + 105 * v.x5 +
          70 * v.x6 + 35 * v.x7
    x8 := 280 * v.x0 + 280 * v.x1 + 280 * v.x2 + 280 * v.x3 + 280 * v.x4 + 280 * v.x5 +
          280 * v.x6 + 280 * v.x7 + 280 * v.x8 }

/-- Exact degree-4 monomial-to-Bernstein conversion (scaled by `12 = lcm_{j≤4} C(4, j)`). -/
def monToBern4 (v : Vec5) : Vec5 :=
  { x0 := 12 * v.x0
    x1 := 12 * v.x0 + 3 * v.x1
    x2 := 12 * v.x0 + 6 * v.x1 + 2 * v.x2
    x3 := 12 * v.x0 + 9 * v.x1 + 6 * v.x2 + 3 * v.x3
    x4 := 12 * v.x0 + 12 * v.x1 + 12 * v.x2 + 12 * v.x3 + 12 * v.x4 }

/-- Exact degree-7 monomial-to-Bernstein conversion (scaled by `105 = lcm_{i≤7} C(7, i)`). -/
def monToBern7 (v : Vec8) : Vec8 :=
  { x0 := 105 * v.x0
    x1 := 105 * v.x0 + 15 * v.x1
    x2 := 105 * v.x0 + 30 * v.x1 + 5 * v.x2
    x3 := 105 * v.x0 + 45 * v.x1 + 15 * v.x2 + 3 * v.x3
    x4 := 105 * v.x0 + 60 * v.x1 + 30 * v.x2 + 12 * v.x3 + 3 * v.x4
    x5 := 105 * v.x0 + 75 * v.x1 + 50 * v.x2 + 30 * v.x3 + 15 * v.x4 + 5 * v.x5
    x6 := 105 * v.x0 + 90 * v.x1 + 75 * v.x2 + 60 * v.x3 + 45 * v.x4 + 30 * v.x5 + 15 * v.x6
    x7 := 105 * v.x0 + 105 * v.x1 + 105 * v.x2 + 105 * v.x3 + 105 * v.x4 + 105 * v.x5 +
          105 * v.x6 + 105 * v.x7 }

/-- Exact degree-7 de Casteljau left half-interval Bernstein vector (scaled by `128 = 2^7`). -/
def dc7Left (v : Vec8) : Vec8 :=
  { x0 := 128 * v.x0
    x1 := 64 * (v.x0 + v.x1)
    x2 := 32 * (v.x0 + 2 * v.x1 + v.x2)
    x3 := 16 * (v.x0 + 3 * v.x1 + 3 * v.x2 + v.x3)
    x4 := 8 * (v.x0 + 4 * v.x1 + 6 * v.x2 + 4 * v.x3 + v.x4)
    x5 := 4 * (v.x0 + 5 * v.x1 + 10 * v.x2 + 10 * v.x3 + 5 * v.x4 + v.x5)
    x6 := 2 * (v.x0 + 6 * v.x1 + 15 * v.x2 + 20 * v.x3 + 15 * v.x4 + 6 * v.x5 + v.x6)
    x7 := v.x0 + 7 * v.x1 + 21 * v.x2 + 35 * v.x3 + 35 * v.x4 + 21 * v.x5 + 7 * v.x6 + v.x7 }

/-- Exact degree-7 de Casteljau right half-interval Bernstein vector (scaled by `128 = 2^7`). -/
def dc7Right (v : Vec8) : Vec8 :=
  { x0 := v.x0 + 7 * v.x1 + 21 * v.x2 + 35 * v.x3 + 35 * v.x4 + 21 * v.x5 + 7 * v.x6 + v.x7
    x1 := 2 * (v.x1 + 6 * v.x2 + 15 * v.x3 + 20 * v.x4 + 15 * v.x5 + 6 * v.x6 + v.x7)
    x2 := 4 * (v.x2 + 5 * v.x3 + 10 * v.x4 + 10 * v.x5 + 5 * v.x6 + v.x7)
    x3 := 8 * (v.x3 + 4 * v.x4 + 6 * v.x5 + 4 * v.x6 + v.x7)
    x4 := 16 * (v.x4 + 3 * v.x5 + 3 * v.x6 + v.x7)
    x5 := 32 * (v.x5 + 2 * v.x6 + v.x7)
    x6 := 64 * (v.x6 + v.x7)
    x7 := 128 * v.x7 }

/-- Nonnegativity test for a single `Int` (`0 ≤ z`). -/
def intNonneg (z : Int) : Bool :=
  match z with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

/-- Check all 8 entries of `v : Vec8` are nonnegative. -/
def allNonneg8 (v : Vec8) : Bool :=
  band (intNonneg v.x0) (band (intNonneg v.x1) (band (intNonneg v.x2) (band (intNonneg v.x3)
    (band (intNonneg v.x4) (band (intNonneg v.x5) (band (intNonneg v.x6) (intNonneg v.x7)))))))

/-- Binary subdivision tree along the `s ∈ [0, 1]` axis. -/
inductive STree where
  | leaf : STree
  | split : STree → STree → STree
  deriving Repr, DecidableEq

/-- Verify nonnegativity of a degree-7 Bernstein vector on `[0, 1]` along an `STree`. -/
def checkSTree7 (v : Vec8) : STree → Bool
  | .leaf => allNonneg8 v
  | .split l r =>
    withVec8 v fun v' =>
      band (checkSTree7 (dc7Left v') l) (checkSTree7 (dc7Right v') r)

/-! ## Exact 50-Term `H_r(su, s(1-u)) / s` Monomial Table and Dual Boxes -/

/-- Exact integer coefficient of `s^i v^j r^k` in `H_r(su, s(1-u)) / s` where `v = (2u - 1)²`. -/
def hDivSCoeff (i j k : Nat) : Int :=
  match i, j, k with
  | 0, 0, 2 => -72
  | 0, 0, 4 => -504
  | 0, 0, 6 => -504
  | 0, 0, 8 => -72
  | 1, 0, 2 => 36
  | 1, 0, 4 => 756
  | 1, 0, 6 => 1260
  | 1, 0, 8 => 252
  | 1, 1, 0 => 36
  | 1, 1, 2 => 756
  | 1, 1, 4 => 1260
  | 1, 1, 6 => 252
  | 2, 0, 4 => -504
  | 2, 0, 6 => -1680
  | 2, 0, 8 => -504
  | 2, 1, 2 => -1512
  | 2, 1, 4 => -5040
  | 2, 1, 6 => -1512
  | 3, 0, 4 => 126
  | 3, 0, 6 => 1260
  | 3, 0, 8 => 630
  | 3, 1, 2 => 756
  | 3, 1, 4 => 7560
  | 3, 1, 6 => 3780
  | 3, 2, 0 => 126
  | 3, 2, 2 => 1260
  | 3, 2, 4 => 630
  | 4, 0, 6 => -504
  | 4, 0, 8 => -504
  | 4, 1, 4 => -5040
  | 4, 1, 6 => -5040
  | 4, 2, 2 => -2520
  | 4, 2, 4 => -2520
  | 5, 0, 6 => 84
  | 5, 0, 8 => 252
  | 5, 1, 4 => 1260
  | 5, 1, 6 => 3780
  | 5, 2, 2 => 1260
  | 5, 2, 4 => 3780
  | 5, 3, 0 => 84
  | 5, 3, 2 => 252
  | 6, 0, 8 => -72
  | 6, 1, 6 => -1512
  | 6, 2, 4 => -2520
  | 6, 3, 2 => -504
  | 7, 0, 8 => 9
  | 7, 1, 6 => 252
  | 7, 2, 4 => 630
  | 7, 3, 2 => 252
  | 7, 4, 0 => 9
  | _, _, _ => 0

/-- Exact rational parameters for one Claim 3 dual box on `r ∈ [rlNum/rDen, rhNum/rDen]`.
Dual multipliers `c0, c1, c3, c6, cR` are stored scaled by `1000` (exact integers). -/
structure NDPolyBox where
  rlNum : Nat
  rhNum : Nat
  rDen  : Nat
  c0    : Int
  c1    : Int
  c3    : Int
  c6    : Int
  cR    : Int
  tree  : STree

/-- Exact integer coefficient of `s^i v^j r^k` in `8000 * pp_bx(s, v, r)`. -/
def dualMonEntry (bx : NDPolyBox) (i j k : Nat) : Int :=
  let base := -(8000 * hDivSCoeff i j k)
  let add :=
    match i, j, k with
    | 0, 0, 0 => 8 * bx.c0 + 8 * bx.cR
    | 0, 0, 1 => -(8 * bx.cR)
    | 1, 0, 0 => 4 * bx.c1
    | 1, 1, 0 => 4 * bx.c1 + 8 * bx.c6
    | 3, 0, 0 => bx.c3
    | 3, 1, 0 => 6 * bx.c3
    | 3, 2, 0 => bx.c3
    | _, _, _ => 0
  base + add

/-- Degree-8 monomial vector in `r` for fixed `(i, j)`. -/
def dualMonRow (bx : NDPolyBox) (i j : Nat) : Vec9 :=
  { x0 := dualMonEntry bx i j 0, x1 := dualMonEntry bx i j 1, x2 := dualMonEntry bx i j 2
    x3 := dualMonEntry bx i j 3, x4 := dualMonEntry bx i j 4, x5 := dualMonEntry bx i j 5
    x6 := dualMonEntry bx i j 6, x7 := dualMonEntry bx i j 7, x8 := dualMonEntry bx i j 8 }

/-- Apply `subLinear8` then `monToBern8` along the `r → t` axis for fixed `(i, j)`. -/
def stepT (bx : NDPolyBox) (i j : Nat) : Vec9 :=
  let rl : Int := Int.ofNat bx.rlNum
  let dr : Int := Int.ofNat (Nat.sub bx.rhNum bx.rlNum)
  let d  : Int := Int.ofNat bx.rDen
  monToBern8 (subLinear8 rl dr d (dualMonRow bx i j))

/-- Precomputed 5-row plane of `stepT bx i j` (`j = 0..4`) for fixed `i`. -/
structure Plane5x9 where
  r0 : Vec9
  r1 : Vec9
  r2 : Vec9
  r3 : Vec9
  r4 : Vec9

def withPlane5x9 {α : Type} (p : Plane5x9) (k : Plane5x9 → α) : α :=
  match p with
  | ⟨r0, r1, r2, r3, r4⟩ =>
    withVec9 r0 fun a0 => withVec9 r1 fun a1 => withVec9 r2 fun a2 =>
    withVec9 r3 fun a3 => withVec9 r4 fun a4 =>
      k ⟨a0, a1, a2, a3, a4⟩

theorem withPlane5x9_eq {α : Type} (p : Plane5x9) (k : Plane5x9 → α) :
    withPlane5x9 p k = k p := by
  cases p; simp only [withPlane5x9, withVec9_eq]

def buildPlaneT (bx : NDPolyBox) (i : Nat) : Plane5x9 :=
  withVec9 (stepT bx i 0) fun r0 =>
  withVec9 (stepT bx i 1) fun r1 =>
  withVec9 (stepT bx i 2) fun r2 =>
  withVec9 (stepT bx i 3) fun r3 =>
  withVec9 (stepT bx i 4) fun r4 =>
    ⟨r0, r1, r2, r3, r4⟩

/-- Apply `monToBern4` along the `v` axis for fixed `i` and Bernstein index `c : Fin 9` in `t`. -/
def stepV (p : Plane5x9) (c : Fin 9) : Vec5 :=
  monToBern4 ⟨p.r0.get c, p.r1.get c, p.r2.get c, p.r3.get c, p.r4.get c⟩

/-- Precomputed `stepV` across all `i = 0..7` for fixed `c : Fin 9`. -/
structure Slice8x5 where
  s0 : Vec5
  s1 : Vec5
  s2 : Vec5
  s3 : Vec5
  s4 : Vec5
  s5 : Vec5
  s6 : Vec5
  s7 : Vec5

def buildSliceV (p0 p1 p2 p3 p4 p5 p6 p7 : Plane5x9) (c : Fin 9) : Slice8x5 :=
  withVec5 (stepV p0 c) fun s0 =>
  withVec5 (stepV p1 c) fun s1 =>
  withVec5 (stepV p2 c) fun s2 =>
  withVec5 (stepV p3 c) fun s3 =>
  withVec5 (stepV p4 c) fun s4 =>
  withVec5 (stepV p5 c) fun s5 =>
  withVec5 (stepV p6 c) fun s6 =>
  withVec5 (stepV p7 c) fun s7 =>
    ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩

def withSlice8x5 {α : Type} (sl : Slice8x5) (k : Slice8x5 → α) : α :=
  match sl with
  | ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ =>
    withVec5 s0 fun a0 => withVec5 s1 fun a1 => withVec5 s2 fun a2 => withVec5 s3 fun a3 =>
    withVec5 s4 fun a4 => withVec5 s5 fun a5 => withVec5 s6 fun a6 => withVec5 s7 fun a7 =>
      k ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩

theorem withSlice8x5_eq {α : Type} (sl : Slice8x5) (k : Slice8x5 → α) :
    withSlice8x5 sl k = k sl := by
  cases sl; simp only [withSlice8x5, withVec5_eq]

/-- Apply `monToBern7` along the `s` axis for fixed `(b : Fin 5, c : Fin 9)`. -/
def stepS (sl : Slice8x5) (b : Fin 5) : Vec8 :=
  monToBern7 ⟨sl.s0.get b, sl.s1.get b, sl.s2.get b, sl.s3.get b,
              sl.s4.get b, sl.s5.get b, sl.s6.get b, sl.s7.get b⟩

/-- Check all 5 `b : Fin 5` slices for a fixed `c : Fin 9`. -/
def checkSliceC (sl : Slice8x5) (tr : STree) : Bool :=
  withSlice8x5 sl fun sl' =>
    band (checkSTree7 (stepS sl' ⟨0, by decide⟩) tr)
      (band (checkSTree7 (stepS sl' ⟨1, by decide⟩) tr)
        (band (checkSTree7 (stepS sl' ⟨2, by decide⟩) tr)
          (band (checkSTree7 (stepS sl' ⟨3, by decide⟩) tr)
            (checkSTree7 (stepS sl' ⟨4, by decide⟩) tr))))

/-- Check all 45 `(b, c) ∈ Fin 5 × Fin 9` 1D Bernstein slices of `bx`. -/
def checkNDPoly (bx : NDPolyBox) : Bool :=
  withPlane5x9 (buildPlaneT bx 0) fun p0 =>
  withPlane5x9 (buildPlaneT bx 1) fun p1 =>
  withPlane5x9 (buildPlaneT bx 2) fun p2 =>
  withPlane5x9 (buildPlaneT bx 3) fun p3 =>
  withPlane5x9 (buildPlaneT bx 4) fun p4 =>
  withPlane5x9 (buildPlaneT bx 5) fun p5 =>
  withPlane5x9 (buildPlaneT bx 6) fun p6 =>
  withPlane5x9 (buildPlaneT bx 7) fun p7 =>
    let c0 := checkSliceC (buildSliceV p0 p1 p2 p3 p4 p5 p6 p7 ⟨0, by decide⟩) bx.tree
    let c1 := checkSliceC (buildSliceV p0 p1 p2 p3 p4 p5 p6 p7 ⟨1, by decide⟩) bx.tree
    let c2 := checkSliceC (buildSliceV p0 p1 p2 p3 p4 p5 p6 p7 ⟨2, by decide⟩) bx.tree
    let c3 := checkSliceC (buildSliceV p0 p1 p2 p3 p4 p5 p6 p7 ⟨3, by decide⟩) bx.tree
    let c4 := checkSliceC (buildSliceV p0 p1 p2 p3 p4 p5 p6 p7 ⟨4, by decide⟩) bx.tree
    let c5 := checkSliceC (buildSliceV p0 p1 p2 p3 p4 p5 p6 p7 ⟨5, by decide⟩) bx.tree
    let c6 := checkSliceC (buildSliceV p0 p1 p2 p3 p4 p5 p6 p7 ⟨6, by decide⟩) bx.tree
    let c7 := checkSliceC (buildSliceV p0 p1 p2 p3 p4 p5 p6 p7 ⟨7, by decide⟩) bx.tree
    let c8 := checkSliceC (buildSliceV p0 p1 p2 p3 p4 p5 p6 p7 ⟨8, by decide⟩) bx.tree
    band c0 (band c1 (band c2 (band c3 (band c4 (band c5 (band c6 (band c7 c8)))))))

/-! ## Certificate Data: Analytic Tail `[15/16, 1]` and 16 Interior Boxes `[3/20, 15/16]` -/

/-- Analytic tail box `[15/16, 1]`:
`H_r(p, q) ≤ -450 (p(1-p) + q(1-q)) + 1152 (1 - r)(p + q)`. -/
def tailPolyBox : NDPolyBox :=
  { rlNum := 15, rhNum := 16, rDen := 16,
    c0 := -450000, c1 := 450000, c3 := 0, c6 := 0, cR := 1152000,
    tree := .split .leaf .leaf }

/-- All `16` contiguous interior near-dictator boxes covering `[3/20, 15/16]`
from `refs/q9_audit_bundle/exterior_q9_certs.json`. -/
def ndBoxes (k : Fin 16) : NDPolyBox :=
  match k.val with
  | 0  => { rlNum := 384,  rhNum := 447,  rDen := 2560, c0 := -1782,   c1 := 748,    c3 := 203996, c6 := 51207, cR := 0,
            tree := .split (.split (.split .leaf .leaf) .leaf) .leaf }
  | 1  => { rlNum := 447,  rhNum := 510,  rDen := 2560, c0 := -2528,   c1 := 1270,   c3 := 198717, c6 := 56379, cR := 0,
            tree := .split (.split (.split .leaf .leaf) .leaf) .leaf }
  | 2  => { rlNum := 255,  rhNum := 318,  rDen := 1280, c0 := -3436,   c1 := 64281,  c3 := 192618, c6 := 0,     cR := 0,
            tree := .split (.split (.split .leaf .leaf) .leaf) .leaf }
  | 3  => { rlNum := 159,  rhNum := 222,  rDen := 640,  c0 := -5950,   c1 := 79567,  c3 := 178787, c6 := 0,     cR := 0,
            tree := .split (.split (.split .leaf .leaf) .leaf) .leaf }
  | 4  => { rlNum := 222,  rhNum := 285,  rDen := 640,  c0 := -14575,  c1 := 121511, c3 := 142225, c6 := 0,     cR := 0,
            tree := .split (.split .leaf .leaf) .leaf }
  | 5  => { rlNum := 285,  rhNum := 348,  rDen := 640,  c0 := -30605,  c1 := 172237, c3 := 101192, c6 := 0,     cR := 0,
            tree := .split (.split (.split .leaf .leaf) .leaf) .leaf }
  | 6  => { rlNum := 696,  rhNum := 759,  rDen := 1280, c0 := -59999,  c1 := 255854, c3 := 37762,  c6 := 0,     cR := 0,
            tree := .split (.split .leaf .leaf) .leaf }
  | 7  => { rlNum := 759,  rhNum := 822,  rDen := 1280, c0 := -81012,  c1 := 294773, c3 := 11848,  c6 := 0,     cR := 0,
            tree := .split (.split .leaf .leaf) .leaf }
  | 8  => { rlNum := 822,  rhNum := 885,  rDen := 1280, c0 := -104034, c1 := 319151, c3 := 0,      c6 := 0,     cR := 0,
            tree := .split (.split .leaf .leaf) .leaf }
  | 9  => { rlNum := 885,  rhNum := 948,  rDen := 1280, c0 := -128927, c1 := 330436, c3 := 0,      c6 := 0,     cR := 0,
            tree := .split (.split .leaf .leaf) .leaf }
  | 10 => { rlNum := 948,  rhNum := 1011, rDen := 1280, c0 := -159851, c1 := 343950, c3 := 0,      c6 := 0,     cR := 0,
            tree := .split (.split .leaf .leaf) .leaf }
  | 11 => { rlNum := 1011, rhNum := 1074, rDen := 1280, c0 := -198921, c1 := 360969, c3 := 0,      c6 := 0,     cR := 0,
            tree := .split (.split .leaf (.split .leaf .leaf)) .leaf }
  | 12 => { rlNum := 2148, rhNum := 2211, rDen := 2560, c0 := -244027, c1 := 382905, c3 := 0,      c6 := 0,     cR := 0,
            tree := .split (.split .leaf .leaf) .leaf }
  | 13 => { rlNum := 2211, rhNum := 2274, rDen := 2560, c0 := -273336, c1 := 396233, c3 := 0,      c6 := 0,     cR := 0,
            tree := .split (.split .leaf .leaf) .leaf }
  | 14 => { rlNum := 2274, rhNum := 2337, rDen := 2560, c0 := -306375, c1 := 411320, c3 := 0,      c6 := 0,     cR := 0,
            tree := .split (.split .leaf .leaf) .leaf }
  | _  => { rlNum := 2337, rhNum := 2400, rDen := 2560, c0 := -343693, c1 := 428474, c3 := 0,      c6 := 0,     cR := 0,
            tree := .split (.split .leaf (.split .leaf (.split .leaf .leaf))) .leaf }

/-! ## `Ball96Ext` Expectation Checks (Tail & 16 Interior Boxes) -/

/-- Analytic tail expectation check: `-450 * 16 * (1 - (1/32)^(1/16)) + 1152 < 0`. -/
def checkNDTailExp : Bool :=
  let fac := B.mul (B.ofInt 16) (B.sub B.one (B.rpow (B.ofRat 1 32) (B.ofRat 1 16)))
  let val := B.add (B.mul (B.ofInt (-450)) fac) (B.ofInt 1152)
  B.negPred val

/-- Interior box expectation check at `r = rh`:
`c0 + c1 * (1/32)^((1 - rh²)/(1 + rh²)) + c3 * (1/32)^(3(1 - rh²)/(1 + 3 rh²)) + c6 * rh² < 0`. -/
def checkNDExp (bx : NDPolyBox) : Bool :=
  B.withStrict (B.sq (B.ofRat (Int.ofNat bx.rhNum) bx.rDen)) fun rh2 =>
  B.withStrict (B.ofRat 1 32) fun dB =>
    let e1 := B.div (B.sub B.one rh2) (B.add B.one rh2)
    let e3 := B.div (B.mul B.three (B.sub B.one rh2)) (B.add B.one (B.mul B.three rh2))
    let t0 := B.ofRat bx.c0 1000
    let t1 := B.mul (B.ofRat bx.c1 1000) (B.rpow dB e1)
    let t3 := B.mul (B.ofRat bx.c3 1000) (B.rpow dB e3)
    let t6 := B.mul (B.ofRat bx.c6 1000) rh2
    B.negPred (B.add (B.add (B.add t0 t1) t3) t6)

/-! ## Kernel-Verified Theorems (`decide +kernel`) -/

theorem checkTailPoly_ok : checkNDPoly tailPolyBox = true := by decide +kernel
theorem checkTailExp_ok : checkNDTailExp = true := by decide +kernel
theorem checkInteriorPoly_ok : ∀ k : Fin 16, checkNDPoly (ndBoxes k) = true := by decide +kernel
theorem checkInteriorExp_ok : ∀ k : Fin 16, checkNDExp (ndBoxes k) = true := by decide +kernel

end YuQ9.Exterior.Claim3Eval


