-- Prove2me | Definitions.hex_6b.hex_fb.Def_YuQ9_E712
-- name    : YuQ9_E712
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T01:42:50.774207+00:00
-- url     : https://prove2.me/theorems/6bfbe822-e33c-5017-9375-adfd40e0c79d

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Definitions.hex_61.hex_ed.Def_YuQ9_E700
import Definitions.hex_23.hex_fd.Def_YuHalf_C2009
import Definitions.hex_36.hex_a5.Def_YuQ9_E701
import Definitions.hex_4e.hex_f1.Def_YuQ9_E710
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
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim3HC`: General Bonami–Beckner `(p → q)` Hypercontractivity

Self-contained proof of the Bonami–Beckner `(p → q)` hypercontractive inequality for nonnegative
functions on the discrete hypercube `{-1, 1}^N`:
For every `1 < p ≤ q`, `0 < ρ ≤ 1` with `ρ² = (p - 1) / (q - 1)`, and every `f : (ι → Bool) → ℝ`
with `∀ x, 0 ≤ f x`:
  `(E[(T_ρ f)^q])^(1/q) ≤ (E[f^p])^(1/p)`.

Proof architecture (Gross 1975 / Bonami–Beckner tensorization):
1. `stroock_varopoulos`: `(u^{q/2} - v^{q/2})² ≤ (q² / (4 (q - 1))) (u - v)(u^{q-1} - v^{q-1})`.
2. `two_point_log_sobolev`: 2-point logarithmic Sobolev inequality via 2nd derivative.
3. `two_point_bonami_beckner`: 2-point `(p → q)` hypercontractivity along the Ornstein–Uhlenbeck
   semigroup `s ↦ (E[(T_{e^{-s}} f)^{q(s)}])^{1/q(s)}`, extended to `t = 1` by continuity.
4. `E_minkowski_rpow`: `L^r` Minkowski inequality (`r = q/p ≥ 1`) via `convexOn_rpow`.
5. `bonami_beckner_nonneg`: tensorization over `ι` via `QStab.HC.cube_induction`.
6. `bonami_beckner_indicator`: for any `{0, 1}`-valued indicator `A` with `E[A] = δ` and integer
   `k ≥ 2`, `E[(T_ρ A)^k] ≤ δ^{k / (1 + (k - 1) ρ²)}`.
-/

namespace YuQ9.Exterior

open Finset
open YuHalf.Cert

/-! ## 1. Stroock–Varopoulos Inequality -/

private lemma stroock_varopoulos_one {q x : ℝ} (hq : 1 < q) (hx : 1 ≤ x) :
    (x ^ (q / 2) - 1) ^ 2 ≤ (q ^ 2 / (4 * (q - 1))) * (x - 1) * (x ^ (q - 1) - 1) := by
  rcases hx.eq_or_lt with rfl | hx1
  · simp
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  -- For any real `c`, `F(t) = (t^{q-1} - 1)/(q-1) - (4c/q)(t^{q/2} - 1) + c²(t - 1)` has `F'(t) ≥ 0`.
  have hF_nonneg : ∀ c : ℝ,
      0 ≤ (x ^ (q - 1) - 1) / (q - 1) - (4 * c / q) * (x ^ (q / 2) - 1) + c ^ 2 * (x - 1) := by
    intro c
    let F : ℝ → ℝ := fun t =>
      (t ^ (q - 1) - 1) / (q - 1) - (4 * c / q) * (t ^ (q / 2) - 1) + c ^ 2 * (t - 1)
    have hF1 : F 1 = 0 := by simp [F]
    have hF' : ∀ t ∈ Set.Icc (1 : ℝ) x,
        HasDerivAt F ((t ^ ((q - 2) / 2) - c) ^ 2) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have h1 : HasDerivAt (fun z : ℝ => (z ^ (q - 1) - 1) / (q - 1)) (t ^ (q - 2)) t := by
        have hp := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl ht0.ne')).sub_const (1 : ℝ)
        refine (hp.div_const (q - 1)).congr_deriv ?_
        have hsub : q - 1 - 1 = q - 2 := by ring
        rw [hsub]; field_simp [hqm1.ne']
      have h2 : HasDerivAt (fun z : ℝ => (4 * c / q) * (z ^ (q / 2) - 1))
          (2 * c * t ^ ((q - 2) / 2)) t := by
        have hp := (Real.hasDerivAt_rpow_const (p := q / 2) (Or.inl ht0.ne')).sub_const (1 : ℝ)
        refine (hp.const_mul (4 * c / q)).congr_deriv ?_
        have hsub : q / 2 - 1 = (q - 2) / 2 := by ring
        rw [hsub]; field_simp [hq0.ne']; ring
      have h3 : HasDerivAt (fun z : ℝ => c ^ 2 * (z - 1)) (c ^ 2) t := by
        have := ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (c ^ 2)
        simpa using this
      refine ((h1.sub h2).add h3).congr_deriv ?_
      have hsq : (t ^ ((q - 2) / 2)) ^ 2 = t ^ (q - 2) := by
        rw [← Real.rpow_natCast (t ^ ((q - 2) / 2)) 2, ← Real.rpow_mul ht0.le]
        congr 1; push_cast; ring
      linarith [show (t ^ ((q - 2) / 2) - c) ^ 2 =
        (t ^ ((q - 2) / 2)) ^ 2 - 2 * c * t ^ ((q - 2) / 2) + c ^ 2 by ring]
    have hle := le_of_hasDerivAt_nonneg hx1.le
      (fun t ht => (hF' t ht).continuousAt.continuousWithinAt)
      (fun t ht => hF' t ⟨ht.1.le, ht.2.le⟩)
      (fun t _ => sq_nonneg _)
    linarith [hF1]
  set c : ℝ := (2 / q) * (x ^ (q / 2) - 1) / (x - 1)
  have hFc := hF_nonneg c
  have hmul := mul_nonneg hFc (by positivity : (0 : ℝ) ≤ (q ^ 2 / 4) * (x - 1))
  have hid : ((x ^ (q - 1) - 1) / (q - 1) - (4 * c / q) * (x ^ (q / 2) - 1) + c ^ 2 * (x - 1)) *
      ((q ^ 2 / 4) * (x - 1)) =
      (q ^ 2 / (4 * (q - 1))) * (x - 1) * (x ^ (q - 1) - 1) - (x ^ (q / 2) - 1) ^ 2 := by
    simp only [c]
    field_simp [hq0.ne', hqm1.ne', hx1_pos.ne']
    ring
  linarith

/-- **Stroock–Varopoulos inequality** for `q > 1` and `u, v > 0`:
`(u^{q/2} - v^{q/2})² ≤ (q² / (4(q - 1))) (u - v)(u^{q-1} - v^{q-1})`. -/
lemma stroock_varopoulos {q u v : ℝ} (hq : 1 < q) (hu : 0 < u) (hv : 0 < v) :
    (u ^ (q / 2) - v ^ (q / 2)) ^ 2 ≤ (q ^ 2 / (4 * (q - 1))) * (u - v) * (u ^ (q - 1) - v ^ (q - 1)) := by
  suffices h : ∀ a b : ℝ, 0 < b → b ≤ a →
      (a ^ (q / 2) - b ^ (q / 2)) ^ 2 ≤
        (q ^ 2 / (4 * (q - 1))) * (a - b) * (a ^ (q - 1) - b ^ (q - 1)) by
    rcases le_total v u with hle | hle
    · exact h u v hv hle
    · have := h v u hu hle
      have hl : (u ^ (q / 2) - v ^ (q / 2)) ^ 2 = (v ^ (q / 2) - u ^ (q / 2)) ^ 2 := by ring
      have hr : (u - v) * (u ^ (q - 1) - v ^ (q - 1)) = (v - u) * (v ^ (q - 1) - u ^ (q - 1)) := by ring
      rw [hl, mul_assoc, hr, ← mul_assoc]; exact this
  intro a b hb hba
  have hx : 1 ≤ a / b := (one_le_div hb).mpr hba
  have h1 := stroock_varopoulos_one hq hx
  have hbq : 0 < b ^ q := Real.rpow_pos_of_pos hb q
  have hmul := mul_le_mul_of_nonneg_right h1 hbq.le
  have hlhs : ((a / b) ^ (q / 2) - 1) ^ 2 * b ^ q = (a ^ (q / 2) - b ^ (q / 2)) ^ 2 := by
    have hsq : b ^ q = (b ^ (q / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (b ^ (q / 2)) 2, ← Real.rpow_mul hb.le]
      congr 1; push_cast; ring
    have hdiv : (a / b) ^ (q / 2) * b ^ (q / 2) = a ^ (q / 2) := by
      rw [Real.div_rpow (lt_of_lt_of_le hb hba).le hb.le]
      field_simp [(Real.rpow_pos_of_pos hb (q / 2)).ne']
    rw [hsq, ← mul_pow, sub_mul, one_mul, hdiv]
  have hrhs : (q ^ 2 / (4 * (q - 1))) * (a / b - 1) * ((a / b) ^ (q - 1) - 1) * b ^ q =
      (q ^ 2 / (4 * (q - 1))) * (a - b) * (a ^ (q - 1) - b ^ (q - 1)) := by
    have hsplit : b ^ q = b * b ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add hb, Real.rpow_one]
    have hdiv : (a / b) ^ (q - 1) * b ^ (q - 1) = a ^ (q - 1) := by
      rw [Real.div_rpow (lt_of_lt_of_le hb hba).le hb.le]
      field_simp [(Real.rpow_pos_of_pos hb (q - 1)).ne']
    have h1' : (a / b - 1) * b = a - b := by field_simp [hb.ne']
    have h2' : ((a / b) ^ (q - 1) - 1) * b ^ (q - 1) = a ^ (q - 1) - b ^ (q - 1) := by
      rw [sub_mul, one_mul, hdiv]
    calc (q ^ 2 / (4 * (q - 1))) * (a / b - 1) * ((a / b) ^ (q - 1) - 1) * b ^ q
        = (q ^ 2 / (4 * (q - 1))) * ((a / b - 1) * b) * (((a / b) ^ (q - 1) - 1) * b ^ (q - 1)) := by
          rw [hsplit]; ring
      _ = (q ^ 2 / (4 * (q - 1))) * (a - b) * (a ^ (q - 1) - b ^ (q - 1)) := by rw [h1', h2']
  rw [hlhs, hrhs] at hmul
  exact hmul

/-! ## 2. Two-Point Logarithmic Sobolev Inequality -/

private lemma two_point_log_sobolev_unit {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (1 + y) ^ 2 * Real.log (1 + y) + (1 - y) ^ 2 * Real.log (1 - y) -
      (1 + y ^ 2) * Real.log (1 + y ^ 2) ≤ 2 * y ^ 2 := by
  let h : ℝ → ℝ := fun t =>
    (1 + t) ^ 2 * Real.log (1 + t) + (1 - t) ^ 2 * Real.log (1 - t) -
      (1 + t ^ 2) * Real.log (1 + t ^ 2) - 2 * t ^ 2
  let h' : ℝ → ℝ := fun t =>
    2 * (1 + t) * Real.log (1 + t) - 2 * (1 - t) * Real.log (1 - t) -
      2 * t * Real.log (1 + t ^ 2) - 4 * t
  let h'' : ℝ → ℝ := fun t =>
    2 * Real.log ((1 - t ^ 2) / (1 + t ^ 2)) - 4 * t ^ 2 / (1 + t ^ 2)
  have hh0 : h 0 = 0 := by simp [h]
  have hh'0 : h' 0 = 0 := by simp [h']
  have hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) y, HasDerivAt h (h' t) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2, hy1]
    have h1t2 : 0 < 1 + t ^ 2 := by positivity
    have d1 : HasDerivAt (fun z : ℝ => (1 + z) ^ 2 * Real.log (1 + z))
        (2 * (1 + t) * Real.log (1 + t) + (1 + t)) t := by
      have hlin : HasDerivAt (fun z : ℝ => 1 + z) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have ha : HasDerivAt (fun z : ℝ => (1 + z) ^ 2) (2 * (1 + t)) t := by
        refine (hlin.pow 2).congr_deriv ?_; ring
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + t)) t := by
        simpa using hlin.log h1pt.ne'
      refine (ha.mul hb).congr_deriv ?_; field_simp [h1pt.ne']
    have d2 : HasDerivAt (fun z : ℝ => (1 - z) ^ 2 * Real.log (1 - z))
        (-2 * (1 - t) * Real.log (1 - t) - (1 - t)) t := by
      have hlin : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have ha : HasDerivAt (fun z : ℝ => (1 - z) ^ 2) (-2 * (1 - t)) t := by
        refine (hlin.pow 2).congr_deriv ?_; ring
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - t)) t := by
        simpa using hlin.log h1mt.ne'
      refine (ha.mul hb).congr_deriv ?_; field_simp [h1mt.ne']; ring
    have d3 : HasDerivAt (fun z : ℝ => (1 + z ^ 2) * Real.log (1 + z ^ 2))
        (2 * t * Real.log (1 + t ^ 2) + 2 * t) t := by
      have hq : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 + z ^ 2)) (2 * t / (1 + t ^ 2)) t :=
        hq.log h1t2.ne'
      refine (hq.mul hb).congr_deriv ?_; field_simp [h1t2.ne']
    have d4 : HasDerivAt (fun z : ℝ => 2 * z ^ 2) (4 * t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).congr_deriv ?_; ring
    exact (((d1.add d2).sub d3).sub d4).congr_deriv (by simp only [h']; ring)
  have hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) y, HasDerivAt h' (h'' t) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2, hy1]
    have h1t2 : 0 < 1 + t ^ 2 := by positivity
    have d1 : HasDerivAt (fun z : ℝ => 2 * (1 + z) * Real.log (1 + z))
        (2 * Real.log (1 + t) + 2) t := by
      have hlin : HasDerivAt (fun z : ℝ => 1 + z) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have ha : HasDerivAt (fun z : ℝ => 2 * (1 + z)) 2 t := by
        simpa using hlin.const_mul (2 : ℝ)
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + t)) t := by
        simpa using hlin.log h1pt.ne'
      refine (ha.mul hb).congr_deriv ?_; field_simp [h1pt.ne']
    have d2 : HasDerivAt (fun z : ℝ => 2 * (1 - z) * Real.log (1 - z))
        (-2 * Real.log (1 - t) - 2) t := by
      have hlin : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have ha : HasDerivAt (fun z : ℝ => 2 * (1 - z)) (-2) t := by
        refine (hlin.const_mul (2 : ℝ)).congr_deriv ?_; ring
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - t)) t := by
        simpa using hlin.log h1mt.ne'
      refine (ha.mul hb).congr_deriv ?_; field_simp [h1mt.ne']; ring
    have d3 : HasDerivAt (fun z : ℝ => 2 * z * Real.log (1 + z ^ 2))
        (2 * Real.log (1 + t ^ 2) + 4 * t ^ 2 / (1 + t ^ 2)) t := by
      have ha : HasDerivAt (fun z : ℝ => 2 * z) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hq : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 + z ^ 2)) (2 * t / (1 + t ^ 2)) t :=
        hq.log h1t2.ne'
      refine (ha.mul hb).congr_deriv ?_; field_simp [h1t2.ne']; ring
    have d4 : HasDerivAt (fun z : ℝ => 4 * z) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    refine (((d1.sub d2).sub d3).sub d4).congr_deriv ?_
    have hlog_comb : Real.log (1 + t) + Real.log (1 - t) - Real.log (1 + t ^ 2) =
        Real.log ((1 - t ^ 2) / (1 + t ^ 2)) := by
      have hmul : (1 + t) * (1 - t) = 1 - t ^ 2 := by ring
      rw [← Real.log_mul h1pt.ne' h1mt.ne', hmul,
          ← Real.log_div (by nlinarith [ht.2, hy1]) h1t2.ne']
    simp only [h'']; linarith
  have hh'_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) y, h' t ≤ 0 := by
    intro t ht
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 y := fun z hz => ⟨hz.1, le_trans hz.2 ht.2⟩
    have hle := le_of_hasDerivAt_nonneg ht.1
      (fun z hz => (hderiv2 z (hsub hz)).neg.continuousAt.continuousWithinAt)
      (fun z hz => (hderiv2 z (hsub ⟨hz.1.le, hz.2.le⟩)).neg)
      (fun z hz => by
        have hz0 : 0 ≤ z := hz.1.le
        have hz1 : z < 1 := lt_of_le_of_lt (le_trans hz.2.le ht.2) hy1
        have h1z2 : 0 < 1 + z ^ 2 := by positivity
        have hrat_pos : 0 < (1 - z ^ 2) / (1 + z ^ 2) := div_pos (by nlinarith) h1z2
        have hrat_le1 : (1 - z ^ 2) / (1 + z ^ 2) ≤ 1 := (div_le_one h1z2).mpr (by nlinarith)
        have hlog_np : Real.log ((1 - z ^ 2) / (1 + z ^ 2)) ≤ 0 := Real.log_nonpos hrat_pos.le hrat_le1
        have hq_nn : 0 ≤ 4 * z ^ 2 / (1 + z ^ 2) := by positivity
        simp only [h'']; linarith)
    change -h' 0 ≤ -h' t at hle
    linarith [hh'0]
  have hle := le_of_hasDerivAt_nonneg hy0
    (fun t ht => (hderiv1 t ht).neg.continuousAt.continuousWithinAt)
    (fun t ht => (hderiv1 t ⟨ht.1.le, ht.2.le⟩).neg)
    (fun t ht => by linarith [hh'_nonpos t ⟨ht.1.le, ht.2.le⟩])
  change -h 0 ≤ -h y at hle
  dsimp only [h] at hle hh0
  linarith

/-- **Two-point logarithmic Sobolev inequality** for all `A, B > 0`:
`(A² ln(A²) + B² ln(B²))/2 - ((A² + B²)/2) ln((A² + B²)/2) ≤ (A - B)² / 2`. -/
lemma two_point_log_sobolev {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (A ^ 2 * Real.log (A ^ 2) + B ^ 2 * Real.log (B ^ 2)) / 2 -
      ((A ^ 2 + B ^ 2) / 2) * Real.log ((A ^ 2 + B ^ 2) / 2) ≤ (A - B) ^ 2 / 2 := by
  suffices h : ∀ a b : ℝ, 0 < b → b ≤ a →
      (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
        ((a ^ 2 + b ^ 2) / 2) * Real.log ((a ^ 2 + b ^ 2) / 2) ≤ (a - b) ^ 2 / 2 by
    rcases le_total B A with hle | hle
    · exact h A B hB hle
    · have := h B A hA hle
      have h1 : A ^ 2 * Real.log (A ^ 2) + B ^ 2 * Real.log (B ^ 2) =
          B ^ 2 * Real.log (B ^ 2) + A ^ 2 * Real.log (A ^ 2) := add_comm _ _
      have h2 : A ^ 2 + B ^ 2 = B ^ 2 + A ^ 2 := add_comm _ _
      have h3 : (A - B) ^ 2 = (B - A) ^ 2 := by ring
      rw [h1, h2, h3]; exact this
  intro a b hb hba
  have ha : 0 < a := lt_of_lt_of_le hb hba
  set m : ℝ := (a + b) / 2
  set y : ℝ := (a - b) / (a + b)
  have hm_pos : 0 < m := by simp only [m]; linarith
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have hy1 : y < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ha_eq : a = m * (1 + y) := by simp only [m, y]; field_simp [(by linarith : a + b ≠ 0)]; ring
  have hb_eq : b = m * (1 - y) := by simp only [m, y]; field_simp [(by linarith : a + b ≠ 0)]; ring
  have h1py : 0 < 1 + y := by linarith
  have h1my : 0 < 1 - y := by linarith
  have h1y2 : 0 < 1 + y ^ 2 := by positivity
  have hlogA : Real.log (a ^ 2) = 2 * Real.log m + 2 * Real.log (1 + y) := by
    rw [ha_eq, mul_pow, Real.log_mul (pow_pos hm_pos 2).ne' (pow_pos h1py 2).ne',
      Real.log_pow, Real.log_pow]; push_cast; ring
  have hlogB : Real.log (b ^ 2) = 2 * Real.log m + 2 * Real.log (1 - y) := by
    rw [hb_eq, mul_pow, Real.log_mul (pow_pos hm_pos 2).ne' (pow_pos h1my 2).ne',
      Real.log_pow, Real.log_pow]; push_cast; ring
  have havg : (a ^ 2 + b ^ 2) / 2 = m ^ 2 * (1 + y ^ 2) := by rw [ha_eq, hb_eq]; ring
  have hlogAvg : Real.log ((a ^ 2 + b ^ 2) / 2) = 2 * Real.log m + Real.log (1 + y ^ 2) := by
    rw [havg, Real.log_mul (pow_pos hm_pos 2).ne' h1y2.ne', Real.log_pow]; push_cast; ring
  have hunit := two_point_log_sobolev_unit hy0 hy1
  have hmul := mul_le_mul_of_nonneg_left hunit (sq_nonneg m)
  rw [hlogA, hlogB, hlogAvg, havg]
  have hdiff : (a - b) ^ 2 / 2 = m ^ 2 * (2 * y ^ 2) := by rw [ha_eq, hb_eq]; ring
  have hlhs : (a ^ 2 * (2 * Real.log m + 2 * Real.log (1 + y)) +
        b ^ 2 * (2 * Real.log m + 2 * Real.log (1 - y))) / 2 -
        m ^ 2 * (1 + y ^ 2) * (2 * Real.log m + Real.log (1 + y ^ 2)) =
      m ^ 2 * ((1 + y) ^ 2 * Real.log (1 + y) + (1 - y) ^ 2 * Real.log (1 - y) -
        (1 + y ^ 2) * Real.log (1 + y ^ 2)) := by
    rw [ha_eq, hb_eq]; ring
  rw [hlhs, hdiff]; exact hmul

/-! ## 3. Two-Point Bonami–Beckner `(p → q)` Hypercontractivity -/

private lemma two_point_bonami_beckner_interior {p q ρ t : ℝ}
    (hp : 1 < p) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hrel : ρ ^ 2 = (p - 1) / (q - 1)) (hq1 : 1 < q)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (((1 + ρ * t) ^ q + (1 - ρ * t) ^ q) / 2) ^ (1 / q) ≤
      (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (1 / p) := by
  set s₀ : ℝ := -Real.log ρ
  have hs₀ : 0 ≤ s₀ := by
    simp only [s₀]
    linarith [Real.log_nonpos hρ0.le hρ1]
  let Q : ℝ → ℝ := fun s => 1 + (p - 1) * Real.exp (2 * s)
  let u : ℝ → ℝ := fun s => 1 + Real.exp (-s) * t
  let v : ℝ → ℝ := fun s => 1 - Real.exp (-s) * t
  let S : ℝ → ℝ := fun s =>
    (Real.exp (Q s * Real.log (u s)) + Real.exp (Q s * Real.log (v s))) / 2
  let L : ℝ → ℝ := fun s => Real.log (S s) / Q s
  have hQ_gt1 : ∀ s : ℝ, 1 < Q s := fun s => by
    simp only [Q]; linarith [mul_pos (by linarith : 0 < p - 1) (Real.exp_pos (2 * s))]
  have hQ0 : Q 0 = p := by simp [Q]
  have hQs₀ : Q s₀ = q := by
    have hexp2 : Real.exp (2 * s₀) = (ρ ^ 2)⁻¹ := by
      simp only [s₀]
      rw [show 2 * -Real.log ρ = -(2 * Real.log ρ) by ring, Real.exp_neg,
        show 2 * Real.log ρ = ((2 : ℕ) : ℝ) * Real.log ρ by push_cast; ring,
        ← Real.log_pow, Real.exp_log (pow_pos hρ0 2)]
    simp only [Q, hexp2, hrel]
    have hqm1 : q - 1 ≠ 0 := by linarith
    have hpm1 : p - 1 ≠ 0 := by linarith
    field_simp [hqm1, hpm1]; ring
  have hu_pos : ∀ s ≥ 0, 0 < u s := fun s _ => by
    simp only [u]; positivity
  have hv_pos : ∀ s ≥ 0, 0 < v s := fun s hs => by
    have hexp_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod : Real.exp (-s) * t < 1 := by nlinarith [Real.exp_pos (-s)]
    simp only [v]; linarith
  have hS_pos : ∀ s : ℝ, 0 < S s := fun s => by simp only [S]; positivity
  have hu0 : u 0 = 1 + t := by simp [u]
  have hv0 : v 0 = 1 - t := by simp [v]
  have hus₀ : u s₀ = 1 + ρ * t := by
    simp only [u, s₀, neg_neg, Real.exp_log hρ0]
  have hvs₀ : v s₀ = 1 - ρ * t := by
    simp only [v, s₀, neg_neg, Real.exp_log hρ0]
  -- Derivative of `-L` is nonnegative on `[0, s₀]`.
  have hL_deriv : ∀ s ∈ Set.Icc (0 : ℝ) s₀,
      HasDerivAt (fun z => -L z)
        (-((2 * (Q s - 1) * ((u s ^ Q s * Real.log (u s ^ Q s) +
              v s ^ Q s * Real.log (v s ^ Q s)) / 2 - S s * Real.log (S s)) -
            (Q s ^ 2 / 4) * (u s - v s) * (u s ^ (Q s - 1) - v s ^ (Q s - 1))) /
          (Q s ^ 2 * S s))) s := by
    intro s hs
    have hus : 0 < u s := hu_pos s hs.1
    have hvs : 0 < v s := hv_pos s hs.1
    have hQs : 0 < Q s := by linarith [hQ_gt1 s]
    have hSs : 0 < S s := hS_pos s
    have hQ' : HasDerivAt Q (2 * (Q s - 1)) s := by
      have he : HasDerivAt (fun z : ℝ => Real.exp (2 * z)) (Real.exp (2 * s) * 2) s :=
        (Real.hasDerivAt_exp (2 * s)).comp s (by simpa using (hasDerivAt_id s).const_mul (2 : ℝ))
      refine ((he.const_mul (p - 1)).const_add (1 : ℝ)).congr_deriv ?_
      simp only [Q]; ring
    have hu' : HasDerivAt u (-(Real.exp (-s) * t)) s := by
      have hneg : HasDerivAt (fun z : ℝ => -z) (-1) s := (hasDerivAt_id s).neg
      have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-s)) s :=
        ((Real.hasDerivAt_exp (-s)).comp s hneg).congr_deriv (by ring)
      refine ((he.mul_const t).const_add (1 : ℝ)).congr_deriv ?_; ring
    have hv' : HasDerivAt v (Real.exp (-s) * t) s := by
      have hneg : HasDerivAt (fun z : ℝ => -z) (-1) s := (hasDerivAt_id s).neg
      have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-s)) s :=
        ((Real.hasDerivAt_exp (-s)).comp s hneg).congr_deriv (by ring)
      refine ((he.mul_const t).const_sub (1 : ℝ)).congr_deriv ?_; ring
    have hpu : Real.exp (Q s * Real.log (u s)) = u s ^ Q s := by
      rw [Real.rpow_def_of_pos hus, mul_comm]
    have hpv : Real.exp (Q s * Real.log (v s)) = v s ^ Q s := by
      rw [Real.rpow_def_of_pos hvs, mul_comm]
    have hdu : HasDerivAt (fun z => Real.exp (Q z * Real.log (u z)))
        (u s ^ Q s * (2 * (Q s - 1) * Real.log (u s) - Q s * (Real.exp (-s) * t) / u s)) s := by
      have hlog := hu'.log hus.ne'
      have hprod := hQ'.mul hlog
      refine ((Real.hasDerivAt_exp _).comp s hprod).congr_deriv ?_
      simp only [Pi.mul_apply, hpu]; field_simp [hus.ne']; ring
    have hdv : HasDerivAt (fun z => Real.exp (Q z * Real.log (v z)))
        (v s ^ Q s * (2 * (Q s - 1) * Real.log (v s) + Q s * (Real.exp (-s) * t) / v s)) s := by
      have hlog := hv'.log hvs.ne'
      have hprod := hQ'.mul hlog
      refine ((Real.hasDerivAt_exp _).comp s hprod).congr_deriv ?_
      simp only [Pi.mul_apply, hpv]; field_simp [hvs.ne']
    have hS' : HasDerivAt S
        ((u s ^ Q s * (2 * (Q s - 1) * Real.log (u s) - Q s * (Real.exp (-s) * t) / u s) +
          v s ^ Q s * (2 * (Q s - 1) * Real.log (v s) + Q s * (Real.exp (-s) * t) / v s)) / 2) s :=
      (hdu.add hdv).div_const 2
    have hlogS' := hS'.log hSs.ne'
    have hL' := (hlogS'.div hQ' hQs.ne').neg
    refine hL'.congr_deriv ?_
    have hu_qm1 : u s ^ Q s / u s = u s ^ (Q s - 1) := by
      rw [Real.rpow_sub hus, Real.rpow_one]
    have hv_qm1 : v s ^ Q s / v s = v s ^ (Q s - 1) := by
      rw [Real.rpow_sub hvs, Real.rpow_one]
    have hloguQ : Real.log (u s ^ Q s) = Q s * Real.log (u s) := Real.log_rpow hus (Q s)
    have hlogvQ : Real.log (v s ^ Q s) = Q s * Real.log (v s) := Real.log_rpow hvs (Q s)
    have huv_diff : u s - v s = 2 * (Real.exp (-s) * t) := by simp only [u, v]; ring
    have hstep1 : u s ^ Q s * (Q s * (Real.exp (-s) * t) / u s) =
        Q s * (Real.exp (-s) * t) * u s ^ (Q s - 1) := by
      rw [← hu_qm1]; ring
    have hstep2 : v s ^ Q s * (Q s * (Real.exp (-s) * t) / v s) =
        Q s * (Real.exp (-s) * t) * v s ^ (Q s - 1) := by
      rw [← hv_qm1]; ring
    have hclean1 : u s ^ Q s * (2 * (Q s - 1) * Real.log (u s) - Q s * (Real.exp (-s) * t) / u s) =
        2 * (Q s - 1) * u s ^ Q s * Real.log (u s) - Q s * (Real.exp (-s) * t) * u s ^ (Q s - 1) := by
      rw [mul_sub, hstep1]; ring
    have hclean2 : v s ^ Q s * (2 * (Q s - 1) * Real.log (v s) + Q s * (Real.exp (-s) * t) / v s) =
        2 * (Q s - 1) * v s ^ Q s * Real.log (v s) + Q s * (Real.exp (-s) * t) * v s ^ (Q s - 1) := by
      rw [mul_add, hstep2]; ring
    rw [hloguQ, hlogvQ, huv_diff, hclean1, hclean2]
    field_simp [hQs.ne', hSs.ne']
    ring
  have hnegL_le := le_of_hasDerivAt_nonneg hs₀
    (fun s hs => (hL_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => hL_deriv s ⟨hs.1.le, hs.2.le⟩)
    (fun s hs => by
      have hus : 0 < u s := hu_pos s hs.1.le
      have hvs : 0 < v s := hv_pos s hs.1.le
      have hQgt : 1 < Q s := hQ_gt1 s
      have hQs : 0 < Q s := by linarith
      have hSs : 0 < S s := hS_pos s
      set A : ℝ := u s ^ (Q s / 2)
      set B : ℝ := v s ^ (Q s / 2)
      have hA : 0 < A := Real.rpow_pos_of_pos hus _
      have hB : 0 < B := Real.rpow_pos_of_pos hvs _
      have hA2 : A ^ 2 = u s ^ Q s := by
        simp only [A, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hus.le]; congr 1; push_cast; ring
      have hB2 : B ^ 2 = v s ^ Q s := by
        simp only [B, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hvs.le]; congr 1; push_cast; ring
      have hS_eq : S s = (A ^ 2 + B ^ 2) / 2 := by
        simp only [S, hA2, hB2, Real.rpow_def_of_pos hus, Real.rpow_def_of_pos hvs, mul_comm]
      have hlsi := two_point_log_sobolev hA hB
      rw [← hS_eq, hA2, hB2] at hlsi
      have hsv := stroock_varopoulos hQgt hus hvs
      have hnum_np : 2 * (Q s - 1) * ((u s ^ Q s * Real.log (u s ^ Q s) +
            v s ^ Q s * Real.log (v s ^ Q s)) / 2 - S s * Real.log (S s)) -
          (Q s ^ 2 / 4) * (u s - v s) * (u s ^ (Q s - 1) - v s ^ (Q s - 1)) ≤ 0 := by
        have h1 : 2 * (Q s - 1) * ((u s ^ Q s * Real.log (u s ^ Q s) +
              v s ^ Q s * Real.log (v s ^ Q s)) / 2 - S s * Real.log (S s)) ≤
            (Q s - 1) * (A - B) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hlsi (by linarith : 0 ≤ 2 * (Q s - 1))
          linarith
        have h2 : (Q s - 1) * (A - B) ^ 2 ≤
            (Q s ^ 2 / 4) * (u s - v s) * (u s ^ (Q s - 1) - v s ^ (Q s - 1)) := by
          have := mul_le_mul_of_nonneg_left hsv (by linarith : 0 ≤ Q s - 1)
          have hrhs : (Q s - 1) * ((Q s ^ 2 / (4 * (Q s - 1))) * (u s - v s) *
              (u s ^ (Q s - 1) - v s ^ (Q s - 1))) =
              (Q s ^ 2 / 4) * (u s - v s) * (u s ^ (Q s - 1) - v s ^ (Q s - 1)) := by
            field_simp [(by linarith : Q s - 1 ≠ 0)]
          linarith
        linarith
      have hdiv_np : (2 * (Q s - 1) * ((u s ^ Q s * Real.log (u s ^ Q s) +
            v s ^ Q s * Real.log (v s ^ Q s)) / 2 - S s * Real.log (S s)) -
          (Q s ^ 2 / 4) * (u s - v s) * (u s ^ (Q s - 1) - v s ^ (Q s - 1))) /
          (Q s ^ 2 * S s) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum_np (by positivity)
      linarith)
  have hLs₀_le : L s₀ ≤ L 0 := by linarith
  have hexp := Real.exp_le_exp.mpr hLs₀_le
  have hS0 : S 0 = ((1 + t) ^ p + (1 - t) ^ p) / 2 := by
    simp only [S, hQ0, hu0, hv0]
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + t),
        Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 - t)]
    ring_nf
  have hSs₀ : S s₀ = ((1 + ρ * t) ^ q + (1 - ρ * t) ^ q) / 2 := by
    simp only [S, hQs₀, hus₀, hvs₀]
    rw [Real.rpow_def_of_pos (by nlinarith : (0 : ℝ) < 1 + ρ * t),
        Real.rpow_def_of_pos (by nlinarith : (0 : ℝ) < 1 - ρ * t)]
    ring_nf
  have hlhs_eq : Real.exp (L s₀) = (((1 + ρ * t) ^ q + (1 - ρ * t) ^ q) / 2) ^ (1 / q) := by
    simp only [L, hQs₀]
    rw [← hSs₀, Real.rpow_def_of_pos (hS_pos s₀)]
    congr 1; ring
  have hrhs_eq : Real.exp (L 0) = (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (1 / p) := by
    simp only [L, hQ0]
    rw [← hS0, Real.rpow_def_of_pos (hS_pos 0)]
    congr 1; ring
  rwa [hlhs_eq, hrhs_eq] at hexp

/-- **Two-point Bonami–Beckner `(p → q)` hypercontractivity** for all `X, Y ≥ 0`:
if `1 < p`, `1 < q`, `0 < ρ ≤ 1`, and `ρ² = (p - 1) / (q - 1)`, then
`((((1+ρ)/2 X + (1-ρ)/2 Y)^q + ((1-ρ)/2 X + (1+ρ)/2 Y)^q) / 2)^{1/q} ≤ ((X^p + Y^p) / 2)^{1/p}`. -/
lemma two_point_bonami_beckner {p q ρ X Y : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hrel : ρ ^ 2 = (p - 1) / (q - 1)) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ((((1 + ρ) / 2 * X + (1 - ρ) / 2 * Y) ^ q +
      ((1 - ρ) / 2 * X + (1 + ρ) / 2 * Y) ^ q) / 2) ^ (1 / q) ≤
    ((X ^ p + Y ^ p) / 2) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  -- First establish the unit-scale form for all `t ∈ [0, 1]` (including `t = 1` by continuity).
  have hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (((1 + ρ * t) ^ q + (1 - ρ * t) ^ q) / 2) ^ (1 / q) ≤
        (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (1 / p) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | ht1
    · -- Extend `t → 1⁻` along the sequence `t_n = 1 - 1 / (n + 2) ∈ [0, 1)`.
      let seq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
      have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          refine hc.congr fun n => ?_
          simp only [Function.comp_apply]; push_cast; ring
        simpa [seq] using tendsto_const_nhds.sub h1
      have hcontL : Continuous (fun z : ℝ => (((1 + ρ * z) ^ q + (1 - ρ * z) ^ q) / 2) ^ (1 / q)) := by
        have h1 : Continuous (fun z : ℝ => (1 + ρ * z) ^ q) :=
          (continuous_const.add (continuous_const.mul continuous_id)).rpow_const (fun _ => Or.inr hq0.le)
        have h2 : Continuous (fun z : ℝ => (1 - ρ * z) ^ q) :=
          (continuous_const.sub (continuous_const.mul continuous_id)).rpow_const (fun _ => Or.inr hq0.le)
        exact ((h1.add h2).div_const 2).rpow_const (fun _ => Or.inr (div_nonneg zero_le_one hq0.le))
      have hcontR : Continuous (fun z : ℝ => (((1 + z) ^ p + (1 - z) ^ p) / 2) ^ (1 / p)) := by
        have h1 : Continuous (fun z : ℝ => (1 + z) ^ p) :=
          (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hp0.le)
        have h2 : Continuous (fun z : ℝ => (1 - z) ^ p) :=
          (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hp0.le)
        exact ((h1.add h2).div_const 2).rpow_const (fun _ => Or.inr (div_nonneg zero_le_one hp0.le))
      have hle_seq : ∀ n : ℕ,
          (((1 + ρ * seq n) ^ q + (1 - ρ * seq n) ^ q) / 2) ^ (1 / q) ≤
            (((1 + seq n) ^ p + (1 - seq n) ^ p) / 2) ^ (1 / p) := fun n => by
        refine two_point_bonami_beckner_interior hp hρ0 hρ1 hrel hq ?_ ?_
        · simp only [seq]
          have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          linarith
        · simp only [seq]
          have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
      exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hseq_tend)
        (hcontR.continuousAt.tendsto.comp hseq_tend) (Filter.Eventually.of_forall hle_seq)
    · exact two_point_bonami_beckner_interior hp hρ0 hρ1 hrel hq ht.1 ht1
  -- Reduce general `X, Y ≥ 0` to `X + Y = 0` or `m = (X + Y)/2 > 0`.
  rcases eq_or_lt_of_le (add_nonneg hX hY) with hXY0 | hXY_pos
  · have hX0 : X = 0 := by linarith
    have hY0 : Y = 0 := by linarith
    rw [hX0, hY0]
    simp [Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne',
      Real.zero_rpow (inv_ne_zero hp0.ne'), Real.zero_rpow (inv_ne_zero hq0.ne')]
  -- WLOG `Y ≤ X` by symmetry of both sides.
  suffices hsym : ∀ a b : ℝ, 0 ≤ b → b ≤ a → 0 < a + b →
      ((((1 + ρ) / 2 * a + (1 - ρ) / 2 * b) ^ q +
        ((1 - ρ) / 2 * a + (1 + ρ) / 2 * b) ^ q) / 2) ^ (1 / q) ≤
      ((a ^ p + b ^ p) / 2) ^ (1 / p) by
    rcases le_total Y X with hle | hle
    · exact hsym X Y hY hle hXY_pos
    · have := hsym Y X hX hle (by linarith)
      have h1 : (1 + ρ) / 2 * X + (1 - ρ) / 2 * Y = (1 - ρ) / 2 * Y + (1 + ρ) / 2 * X := by ring
      have h2 : (1 - ρ) / 2 * X + (1 + ρ) / 2 * Y = (1 + ρ) / 2 * Y + (1 - ρ) / 2 * X := by ring
      rw [h1, h2, add_comm (((1 - ρ) / 2 * Y + (1 + ρ) / 2 * X) ^ q), add_comm (X ^ p)]
      exact this
  intro a b hb hba hab
  set m : ℝ := (a + b) / 2
  set t : ℝ := (a - b) / (a + b)
  have hm_pos : 0 < m := by simp only [m]; linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hab.le
  have ht1 : t ≤ 1 := (div_le_one hab).mpr (by linarith)
  have ha_eq : a = m * (1 + t) := by simp only [m, t]; field_simp [hab.ne']; ring
  have hb_eq : b = m * (1 - t) := by simp only [m, t]; field_simp [hab.ne']; ring
  have hc1 : (1 + ρ) / 2 * a + (1 - ρ) / 2 * b = m * (1 + ρ * t) := by rw [ha_eq, hb_eq]; ring
  have hc2 : (1 - ρ) / 2 * a + (1 + ρ) / 2 * b = m * (1 - ρ * t) := by rw [ha_eq, hb_eq]; ring
  have hL : ((((1 + ρ) / 2 * a + (1 - ρ) / 2 * b) ^ q +
      ((1 - ρ) / 2 * a + (1 + ρ) / 2 * b) ^ q) / 2) ^ (1 / q) =
      m * (((1 + ρ * t) ^ q + (1 - ρ * t) ^ q) / 2) ^ (1 / q) := by
    have hnn_inner : 0 ≤ ((1 + ρ * t) ^ q + (1 - ρ * t) ^ q) / 2 :=
      div_nonneg (add_nonneg (Real.rpow_nonneg (by nlinarith) _) (Real.rpow_nonneg (by nlinarith) _)) (by norm_num)
    rw [hc1, hc2, Real.mul_rpow hm_pos.le (by nlinarith), Real.mul_rpow hm_pos.le (by nlinarith),
      ← mul_add, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) hnn_inner,
      ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hR : ((a ^ p + b ^ p) / 2) ^ (1 / p) =
      m * (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (1 / p) := by
    have hnn_inner : 0 ≤ ((1 + t) ^ p + (1 - t) ^ p) / 2 :=
      div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)) (by norm_num)
    rw [ha_eq, hb_eq, Real.mul_rpow hm_pos.le (by linarith), Real.mul_rpow hm_pos.le (by linarith),
      ← mul_add, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) hnn_inner,
      ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left (hunit t ⟨ht0, ht1⟩) hm_pos.le

/-! ## 4. `L^r` Minkowski Inequality (`r ≥ 1`) on the Discrete Cube -/

/-- Minkowski's inequality in `L^r` (`r ≥ 1`) for nonnegative functions on `α → Bool`:
`(E[(U + V)^r])^(1/r) ≤ (E[U^r])^(1/r) + (E[V^r])^(1/r)`. -/
lemma E_minkowski_rpow {α : Type*} [Fintype α] [DecidableEq α] {r : ℝ} (hr : 1 ≤ r)
    {U V : (α → Bool) → ℝ} (hU : ∀ x, 0 ≤ U x) (hV : ∀ x, 0 ≤ V x) :
    QStab.E (fun x => (U x + V x) ^ r) ^ (1 / r) ≤
      QStab.E (fun x => U x ^ r) ^ (1 / r) + QStab.E (fun x => V x ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  set A : ℝ := QStab.E (fun x => U x ^ r) ^ (1 / r)
  set B : ℝ := QStab.E (fun x => V x ^ r) ^ (1 / r)
  have hEU_nn : 0 ≤ QStab.E (fun x => U x ^ r) := QStab.HC.E_nonneg_of fun x => Real.rpow_nonneg (hU x) _
  have hEV_nn : 0 ≤ QStab.E (fun x => V x ^ r) := QStab.HC.E_nonneg_of fun x => Real.rpow_nonneg (hV x) _
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hEU_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hEV_nn _
  have hAr : A ^ r = QStab.E (fun x => U x ^ r) := by
    simp only [A, ← Real.rpow_mul hEU_nn, one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hBr : B ^ r = QStab.E (fun x => V x ^ r) := by
    simp only [B, ← Real.rpow_mul hEV_nn, one_div_mul_cancel hr0.ne', Real.rpow_one]
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hEU0 : QStab.E (fun x => U x ^ r) = 0 := by rw [← hAr, ← hA0, Real.zero_rpow hr0.ne']
    have hU0 : ∀ x, U x = 0 := fun x => by
      have hx := QStab.HC.eq_zero_of_E_nonpos (fun y => Real.rpow_nonneg (hU y) r) hEU0.le x
      by_contra hne
      have hpos : 0 < U x := lt_of_le_of_ne (hU x) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos r).ne' hx
    have hfun : (fun x => (U x + V x) ^ r) = fun x => V x ^ r := funext fun x => by simp [hU0 x]
    rw [hfun, ← hA0, zero_add]
  rcases hB_nn.eq_or_lt with hB0 | hB_pos
  · have hEV0 : QStab.E (fun x => V x ^ r) = 0 := by rw [← hBr, ← hB0, Real.zero_rpow hr0.ne']
    have hV0 : ∀ x, V x = 0 := fun x => by
      have hx := QStab.HC.eq_zero_of_E_nonpos (fun y => Real.rpow_nonneg (hV y) r) hEV0.le x
      by_contra hne
      have hpos : 0 < V x := lt_of_le_of_ne (hV x) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos r).ne' hx
    have hfun : (fun x => (U x + V x) ^ r) = fun x => U x ^ r := funext fun x => by simp [hV0 x]
    rw [hfun, ← hB0, add_zero]
  -- Now `A > 0` and `B > 0`: apply `convexOn_rpow hr` with `θ = A / (A + B)`.
  have hAB : 0 < A + B := add_pos hA_pos hB_pos
  set θ : ℝ := A / (A + B)
  have hθ0 : 0 ≤ θ := div_nonneg hA_pos.le hAB.le
  have h1mθ0 : 0 ≤ 1 - θ := by
    simp only [θ]; rw [sub_nonneg]; exact (div_le_one hAB).mpr (by linarith)
  have hpt : ∀ x, ((U x + V x) / (A + B)) ^ r ≤ θ * (U x / A) ^ r + (1 - θ) * (V x / B) ^ r := by
    intro x
    have hcomb : (U x + V x) / (A + B) = θ * (U x / A) + (1 - θ) * (V x / B) := by
      simp only [θ]; field_simp [hA_pos.ne', hB_pos.ne', hAB.ne']; ring
    rw [hcomb]
    simpa only [smul_eq_mul] using
      (convexOn_rpow hr).2 (div_nonneg (hU x) hA_pos.le) (div_nonneg (hV x) hB_pos.le)
        hθ0 h1mθ0 (by ring)
  have hE_le1 : QStab.E (fun x => ((U x + V x) / (A + B)) ^ r) ≤ 1 := by
    calc QStab.E (fun x => ((U x + V x) / (A + B)) ^ r)
        ≤ QStab.E (fun x => θ * (U x / A) ^ r + (1 - θ) * (V x / B) ^ r) := QStab.E_mono hpt
      _ = θ * QStab.E (fun x => (U x / A) ^ r) + (1 - θ) * QStab.E (fun x => (V x / B) ^ r) := by
          rw [QStab.E_add, QStab.E_smul, QStab.E_smul]
      _ = θ * 1 + (1 - θ) * 1 := by
          have h1 : QStab.E (fun x => (U x / A) ^ r) = 1 := by
            have heq : (fun x => (U x / A) ^ r) = fun x => (A ^ r)⁻¹ * U x ^ r := funext fun x => by
              rw [Real.div_rpow (hU x) hA_pos.le, div_eq_inv_mul]
            rw [heq, QStab.E_smul, ← hAr, inv_mul_cancel₀ (Real.rpow_pos_of_pos hA_pos r).ne']
          have h2 : QStab.E (fun x => (V x / B) ^ r) = 1 := by
            have heq : (fun x => (V x / B) ^ r) = fun x => (B ^ r)⁻¹ * V x ^ r := funext fun x => by
              rw [Real.div_rpow (hV x) hB_pos.le, div_eq_inv_mul]
            rw [heq, QStab.E_smul, ← hBr, inv_mul_cancel₀ (Real.rpow_pos_of_pos hB_pos r).ne']
          rw [h1, h2]
      _ = 1 := by ring
  have hE_le : QStab.E (fun x => (U x + V x) ^ r) ≤ (A + B) ^ r := by
    have heq : QStab.E (fun x => ((U x + V x) / (A + B)) ^ r) =
        ((A + B) ^ r)⁻¹ * QStab.E (fun x => (U x + V x) ^ r) := by
      rw [← QStab.E_smul]
      congr 1; funext x
      rw [Real.div_rpow (add_nonneg (hU x) (hV x)) hAB.le, div_eq_inv_mul]
    rw [heq] at hE_le1
    have hABr : 0 < (A + B) ^ r := Real.rpow_pos_of_pos hAB r
    have := mul_le_mul_of_nonneg_left hE_le1 hABr.le
    rwa [mul_inv_cancel_left₀ hABr.ne', mul_one] at this
  calc QStab.E (fun x => (U x + V x) ^ r) ^ (1 / r)
      ≤ ((A + B) ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (QStab.HC.E_nonneg_of fun x => Real.rpow_nonneg (add_nonneg (hU x) (hV x)) _)
          hE_le (by positivity)
    _ = A + B := by rw [← Real.rpow_mul hAB.le, mul_one_div_cancel hr0.ne', Real.rpow_one]

/-! ## 5. Tensorization on the Hypercube and Forward Indicator Hypercontractivity -/

private lemma T_nonneg {α : Type*} [Fintype α] [DecidableEq α] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (α → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) (x : α → Bool) :
    0 ≤ QStab.T ρ f x := by
  unfold QStab.T
  refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (hf y)
  refine Finset.prod_nonneg fun i _ => ?_
  unfold QStab.kfac
  split_ifs <;> linarith

/-- **General Bonami–Beckner `(p → q)` hypercontractivity** for nonnegative functions on `ι → Bool`:
if `1 < p ≤ q`, `0 < ρ ≤ 1`, and `ρ² = (p - 1) / (q - 1)`, then
`(E[(T_ρ f)^q])^(1/q) ≤ (E[f^p])^(1/p)`. -/
theorem bonami_beckner_nonneg {p q ρ : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hrel : ρ ^ 2 = (p - 1) / (q - 1))
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    QStab.E (fun x => QStab.T ρ f x ^ q) ^ (1 / q) ≤
      QStab.E (fun x => f x ^ p) ^ (1 / p) := by
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  revert f hf
  refine QStab.HC.cube_induction (P := fun β [Fintype β] [DecidableEq β] =>
    ∀ f : (β → Bool) → ℝ, (∀ x, 0 ≤ f x) →
      QStab.E (fun x => QStab.T ρ f x ^ q) ^ (1 / q) ≤
        QStab.E (fun x => f x ^ p) ^ (1 / p)) ?_ ?_ ?_ ι
  · intro β γ _ _ _ _ e hβ f hf
    have h1 := hβ (fun y => f (y ∘ e.symm)) (fun y => hf _)
    rw [show (fun x => QStab.T ρ (fun y => f (y ∘ e.symm)) x ^ q) =
        (fun x => QStab.T ρ f (x ∘ e.symm) ^ q) from
      funext fun x => by rw [QStab.HC.T_comp_equiv e ρ f x]] at h1
    rwa [QStab.HC.E_comp_equiv e (fun z => QStab.T ρ f z ^ q),
         QStab.HC.E_comp_equiv e (fun z => f z ^ p)] at h1
  · intro β _ _ _ f hf
    have h0 : 0 ≤ f (fun _ => true) := hf _
    rw [QStab.HC.E_of_isEmpty _ (fun _ => true), QStab.HC.E_of_isEmpty _ (fun _ => true),
        QStab.HC.T_of_isEmpty, ← Real.rpow_mul h0, ← Real.rpow_mul h0,
        mul_one_div_cancel hq0.ne', mul_one_div_cancel hp0.ne']
  · intro β _ _ ih f hf
    let u : (β → Bool) → ℝ := fun y => f (QStab.HC.ocons true y)
    let v : (β → Bool) → ℝ := fun y => f (QStab.HC.ocons false y)
    have hu_nn : ∀ y, 0 ≤ u y := fun y => hf _
    have hv_nn : ∀ y, 0 ≤ v y := fun y => hf _
    have hTu_nn : ∀ y, 0 ≤ QStab.T ρ u y := T_nonneg hρ0.le hρ1 hu_nn
    have hTv_nn : ∀ y, 0 ≤ QStab.T ρ v y := T_nonneg hρ0.le hρ1 hv_nn
    have hT_true : ∀ y, QStab.T ρ f (QStab.HC.ocons true y) =
        (1 + ρ) / 2 * QStab.T ρ u y + (1 - ρ) / 2 * QStab.T ρ v y := by
      intro y
      rw [QStab.HC.T_option]
      have h1 : (fun z => (f (QStab.HC.ocons true z) + f (QStab.HC.ocons false z)) / 2) =
          fun z => (1 / 2 : ℝ) * u z + (1 / 2 : ℝ) * v z := funext fun z => by simp only [u, v]; ring
      have h2 : (fun z => (f (QStab.HC.ocons true z) - f (QStab.HC.ocons false z)) / 2) =
          fun z => (1 / 2 : ℝ) * u z + (-(1 / 2 : ℝ)) * v z := funext fun z => by simp only [u, v]; ring
      rw [h1, h2, QStab.T_add, QStab.T_add]
      simp_rw [QStab.T_smul]
      simp only [QStab.sgn, if_true]; ring
    have hT_false : ∀ y, QStab.T ρ f (QStab.HC.ocons false y) =
        (1 - ρ) / 2 * QStab.T ρ u y + (1 + ρ) / 2 * QStab.T ρ v y := by
      intro y
      rw [QStab.HC.T_option]
      have h1 : (fun z => (f (QStab.HC.ocons true z) + f (QStab.HC.ocons false z)) / 2) =
          fun z => (1 / 2 : ℝ) * u z + (1 / 2 : ℝ) * v z := funext fun z => by simp only [u, v]; ring
      have h2 : (fun z => (f (QStab.HC.ocons true z) - f (QStab.HC.ocons false z)) / 2) =
          fun z => (1 / 2 : ℝ) * u z + (-(1 / 2 : ℝ)) * v z := funext fun z => by simp only [u, v]; ring
      rw [h1, h2, QStab.T_add, QStab.T_add]
      simp_rw [QStab.T_smul]
      simp only [QStab.sgn, Bool.false_eq_true, if_false]; ring
    set r : ℝ := q / p
    have hr1 : 1 ≤ r := (one_le_div hp0).mpr hpq
    have hr0 : 0 < r := by linarith
    -- Pointwise 2-point Bonami–Beckner raised to power `q`:
    have hpt : ∀ y, (QStab.T ρ f (QStab.HC.ocons true y) ^ q +
        QStab.T ρ f (QStab.HC.ocons false y) ^ q) / 2 ≤
        ((QStab.T ρ u y ^ p + QStab.T ρ v y ^ p) / 2) ^ r := by
      intro y
      rw [hT_true y, hT_false y]
      have h2pt := two_point_bonami_beckner hp hq hρ0 hρ1 hrel (hTu_nn y) (hTv_nn y)
      have hnn1 : 0 ≤ (((1 + ρ) / 2 * QStab.T ρ u y + (1 - ρ) / 2 * QStab.T ρ v y) ^ q +
          ((1 - ρ) / 2 * QStab.T ρ u y + (1 + ρ) / 2 * QStab.T ρ v y) ^ q) / 2 := by
        have ha : 0 ≤ (1 + ρ) / 2 * QStab.T ρ u y + (1 - ρ) / 2 * QStab.T ρ v y := by
          have : 0 ≤ 1 - ρ := by linarith
          positivity [hTu_nn y, hTv_nn y]
        have hb : 0 ≤ (1 - ρ) / 2 * QStab.T ρ u y + (1 + ρ) / 2 * QStab.T ρ v y := by
          have : 0 ≤ 1 - ρ := by linarith
          positivity [hTu_nn y, hTv_nn y]
        exact div_nonneg (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) (by norm_num)
      have hnn2 : 0 ≤ (QStab.T ρ u y ^ p + QStab.T ρ v y ^ p) / 2 :=
        div_nonneg (add_nonneg (Real.rpow_nonneg (hTu_nn y) _) (Real.rpow_nonneg (hTv_nn y) _)) (by norm_num)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn1 _) h2pt hq0.le
      rw [← Real.rpow_mul hnn1, one_div_mul_cancel hq0.ne', Real.rpow_one,
          ← Real.rpow_mul hnn2, one_div_mul_eq_div] at hpow
      exact hpow
    -- Average over `y` and apply Minkowski in `L^r` (`r = q/p ≥ 1`).
    have hE_q : QStab.E (fun x => QStab.T ρ f x ^ q) ≤
        QStab.E (fun y => ((QStab.T ρ u y ^ p / 2) + (QStab.T ρ v y ^ p / 2)) ^ r) := by
      rw [QStab.HC.E_option, QStab.HC.E_half_add]
      refine QStab.E_mono fun y => ?_
      have h := hpt y
      rwa [show (QStab.T ρ u y ^ p + QStab.T ρ v y ^ p) / 2 =
        QStab.T ρ u y ^ p / 2 + QStab.T ρ v y ^ p / 2 by ring] at h
    have hmink := E_minkowski_rpow hr1
      (U := fun y => QStab.T ρ u y ^ p / 2) (V := fun y => QStab.T ρ v y ^ p / 2)
      (fun y => div_nonneg (Real.rpow_nonneg (hTu_nn y) _) (by norm_num))
      (fun y => div_nonneg (Real.rpow_nonneg (hTv_nn y) _) (by norm_num))
    have hU_term : QStab.E (fun y => (QStab.T ρ u y ^ p / 2) ^ r) ^ (1 / r) =
        QStab.E (fun y => QStab.T ρ u y ^ q) ^ (p / q) / 2 := by
      have hrew : (fun y => (QStab.T ρ u y ^ p / 2) ^ r) =
          fun y => (2 ^ r)⁻¹ * QStab.T ρ u y ^ q := funext fun y => by
        rw [Real.div_rpow (Real.rpow_nonneg (hTu_nn y) _) (by norm_num),
            ← Real.rpow_mul (hTu_nn y), mul_div_cancel₀ q hp0.ne', div_eq_inv_mul]
      rw [hrew, QStab.E_smul,
          Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))
            (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hTu_nn y) _),
          Real.inv_rpow (Real.rpow_nonneg (by norm_num) _),
          ← Real.rpow_mul (by norm_num), mul_one_div_cancel hr0.ne', Real.rpow_one,
          show 1 / r = p / q by simp only [r]; field_simp [hp0.ne', hq0.ne'],
          inv_mul_eq_div]
    have hV_term : QStab.E (fun y => (QStab.T ρ v y ^ p / 2) ^ r) ^ (1 / r) =
        QStab.E (fun y => QStab.T ρ v y ^ q) ^ (p / q) / 2 := by
      have hrew : (fun y => (QStab.T ρ v y ^ p / 2) ^ r) =
          fun y => (2 ^ r)⁻¹ * QStab.T ρ v y ^ q := funext fun y => by
        rw [Real.div_rpow (Real.rpow_nonneg (hTv_nn y) _) (by norm_num),
            ← Real.rpow_mul (hTv_nn y), mul_div_cancel₀ q hp0.ne', div_eq_inv_mul]
      rw [hrew, QStab.E_smul,
          Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))
            (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hTv_nn y) _),
          Real.inv_rpow (Real.rpow_nonneg (by norm_num) _),
          ← Real.rpow_mul (by norm_num), mul_one_div_cancel hr0.ne', Real.rpow_one,
          show 1 / r = p / q by simp only [r]; field_simp [hp0.ne', hq0.ne'],
          inv_mul_eq_div]
    -- Apply induction hypothesis to `u` and `v` (raised to power `p`).
    have hIH_u : QStab.E (fun y => QStab.T ρ u y ^ q) ^ (p / q) ≤ QStab.E (fun y => u y ^ p) := by
      have h1 := ih u hu_nn
      have hnn := QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hTu_nn y) q
      have hnn' := QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hu_nn y) p
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 hp0.le
      rwa [← Real.rpow_mul hnn, one_div_mul_eq_div,
           ← Real.rpow_mul hnn', one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    have hIH_v : QStab.E (fun y => QStab.T ρ v y ^ q) ^ (p / q) ≤ QStab.E (fun y => v y ^ p) := by
      have h1 := ih v hv_nn
      have hnn := QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hTv_nn y) q
      have hnn' := QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hv_nn y) p
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 hp0.le
      rwa [← Real.rpow_mul hnn, one_div_mul_eq_div,
           ← Real.rpow_mul hnn', one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    have hEf_nn : 0 ≤ QStab.E (fun x => QStab.T ρ f x ^ q) :=
      QStab.HC.E_nonneg_of fun x => Real.rpow_nonneg (T_nonneg hρ0.le hρ1 hf x) _
    have hstep : QStab.E (fun x => QStab.T ρ f x ^ q) ^ (p / q) ≤ QStab.E (fun x => f x ^ p) := by
      calc QStab.E (fun x => QStab.T ρ f x ^ q) ^ (p / q)
          = QStab.E (fun x => QStab.T ρ f x ^ q) ^ (1 / r) := by
            congr 1; simp only [r]; field_simp [hp0.ne', hq0.ne']
        _ ≤ QStab.E (fun y => ((QStab.T ρ u y ^ p / 2) + (QStab.T ρ v y ^ p / 2)) ^ r) ^ (1 / r) :=
            Real.rpow_le_rpow hEf_nn hE_q (by positivity)
        _ ≤ QStab.E (fun y => QStab.T ρ u y ^ q) ^ (p / q) / 2 +
            QStab.E (fun y => QStab.T ρ v y ^ q) ^ (p / q) / 2 := by
            rw [← hU_term, ← hV_term]; exact hmink
        _ ≤ QStab.E (fun y => u y ^ p) / 2 + QStab.E (fun y => v y ^ p) / 2 := by linarith
        _ = QStab.E (fun x => f x ^ p) := by rw [QStab.HC.E_option]; ring
    have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hEf_nn _) hstep (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul hEf_nn, show p / q * (1 / p) = 1 / q by field_simp [hp0.ne', hq0.ne']] at hfinal

/-- **Forward Indicator Bonami–Beckner Hypercontractivity**:
For any `{0, 1}`-valued indicator `A : (Fin N → Bool) → ℝ` with `E[A] = δ`, any integer `k ≥ 2`,
and any `ρ ∈ (0, 1]`:
  `E[(T_ρ A)^k] ≤ δ^{k / (1 + (k - 1) ρ²)}`. -/
theorem bonami_beckner_indicator {N : ℕ} {A : (Fin N → Bool) → ℝ}
    (hA : ∀ x, A x = 0 ∨ A x = 1) {k : ℕ} (hk : 2 ≤ k)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    QStab.E (fun x => QStab.T ρ A x ^ k) ≤
      QStab.E A ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * ρ ^ 2)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq : (1 : ℝ) < (k : ℝ) := by linarith
  set p : ℝ := 1 + ((k : ℝ) - 1) * ρ ^ 2
  have hp : 1 < p := by
    have : 0 < ((k : ℝ) - 1) * ρ ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hρ0)
    simp only [p]; linarith
  have hpq : p ≤ (k : ℝ) := by
    have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
    simp only [p]; nlinarith
  have hrel : ρ ^ 2 = (p - 1) / ((k : ℝ) - 1) := by
    simp only [p]; field_simp [(by linarith : (k : ℝ) - 1 ≠ 0)]; ring
  have hAnn : ∀ x, 0 ≤ A x := fun x => by
    rcases hA x with h | h
    · rw [h]
    · rw [h]; norm_num
  have hAp : (fun x => A x ^ p) = A := funext fun x => by
    rcases hA x with h | h
    · rw [h, Real.zero_rpow (by linarith)]
    · rw [h, Real.one_rpow]
  have hbb := bonami_beckner_nonneg hp hpq hρ0 hρ1 hrel (Fin N) A hAnn
  rw [hAp] at hbb
  have hTk : (fun x => QStab.T ρ A x ^ (k : ℝ)) = fun x => QStab.T ρ A x ^ k :=
    funext fun x => Real.rpow_natCast _ k
  rw [hTk] at hbb
  have hE_nn : 0 ≤ QStab.E (fun x => QStab.T ρ A x ^ k) :=
    QStab.HC.E_nonneg_of fun x => pow_nonneg (T_nonneg hρ0.le hρ1 hAnn x) k
  have hEA_nn : 0 ≤ QStab.E A := QStab.HC.E_nonneg_of hAnn
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hE_nn _) hbb (by linarith : (0 : ℝ) ≤ (k : ℝ))
  rw [← Real.rpow_mul hE_nn, one_div_mul_cancel (by linarith : (k : ℝ) ≠ 0), Real.rpow_one,
      ← Real.rpow_mul hEA_nn, one_div_mul_eq_div] at hpow
  exact hpow

end YuQ9.Exterior
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuQ9.Exterior.Claim4ScalarDataA0

open YuQ9.Ell.PolySOSEval

private def b0_c0 : List (List Int) := [[-543158, -75923, 859435, -89285, -409636, 346983, 264173, -762949, 313647, 370891, 456784, 1363666, -956152, -821746, -1016638, 65935, 1322505, -838357, -989377, -206061, 29081, -481990, -505061], [1066495, 544810, 470426, 542325, 665824, -829161, 413729, 257160, -112600, 205059, -826768, -1051257, 374396, 564737, 0, 63214, 140970, 648392, 665985, -193413, -281686, 686788, -49357], [895497, 436222, -113025, 637769, 381169, -272287, -68231, 0, -39378, -952672, -1118494, 225612, -509600, 134023, 0, -50591, 64974, 909280, 800649, -80831, -608015, 307891, -187862], [0, 50792, -467292, -277692, 228529, -257816, -59792, 0, 14756, -881440, 59414, 936378, -838112, -198249, 0, -285628, -260057, 112530, 246254, -556134, -313824, -297535, -79608], [0, -16850, 182252, 126800, -96622, 128087, 7572, 0, -5623, 318174, -51134, -354448, 325774, 56749, 0, 125923, 118958, 0, -67443, 242683, 97144, 102725, 28245], [0, -9667, -25706, 26931, -39230, 44715, -32455, 0, 7586, -86507, -54031, 63478, -39646, -16743, 0, 0, 3077, 0, -10310, 30700, 11519, -5976, -7592], [0, -2872, 11284, 6587, -4065, 2249, 6940, 0, -32683, 26392, 0, -50234, 34145, 19708, 0, 0, -4637, 0, 644, 19901, 17187, 18827, 10992], [0, 6496, 4534, -40449, 29092, -54240, 21115, 0, 0, 18738, 0, -14181, -8792, 4150, 0, 0, -606, 0, 19191, -41660, -17899, -2163, 1962]]
private def b0_c1 : List (List Int) := [[0, 45524, 18977, 0, 28309, -16199, 28126, 0, 0, 30191, 0, -39066, 18228, 10106, 0, 0, 98, 0, 7597, -6976, -10854, 11312, 313], [0, 0, -45577, 0, -69378, 23779, -37541, 0, 0, -19948, 0, 1947, 5087, -2131, 0, 0, -9244, 0, 2843, 71626, 30284, 7195, 11771], [0, 0, 15010, 0, -2184, -394, 1919, 0, 0, -5678, 0, 18021, -29875, -1185, 0, 0, 9542, 0, -30270, 0, 14830, 2719, -14978], [0, 0, -7141, 0, -20380, 3925, -4698, 0, 0, -17798, 0, 40048, -44675, -18585, 0, 0, 9513, 0, 0, 0, 4932, -5458, -23906], [0, 0, -32283, 0, -7115, 13157, -20693, 0, 0, -70010, 0, 66543, -67340, -16725, 0, 0, 0, 0, 0, 0, -5825, -17168, -7845], [0, 0, 12459, 0, 24299, -4942, 4656, 0, 0, 11632, 0, -51604, 68731, 5844, 0, 0, 0, 0, 0, 0, 2489, 1327, 0], [0, 0, -12575, 0, -3962, 7943, -13104, 0, 0, -42850, 0, 47701, 0, -15351, 0, 0, 0, 0, 0, 0, -12757, -10409, 0], [0, 0, -21823, 0, -29491, 2601, -3693, 0, 0, -36601, 0, 0, 0, 5830, 0, 0, 0, 0, 0, 0, 21260, 11686, 0]]
private def b0_c2 : List (List Int) := [[0, 0, 7518, 0, 9373, -11785, 17072, 0, 0, 0, 0, 0, 0, 7758, 0, 0, 0, 0, 0, 0, 23760, 32669, 0], [0, 0, -11536, 0, -4451, 20043, -29891, 0, 0, 0, 0, 0, 0, -14312, 0, 0, 0, 0, 0, 0, 15216, 0, 0], [0, 0, 28196, 0, -9211, 0, 63, 0, 0, 0, 0, 0, 0, 12880, 0, 0, 0, 0, 0, 0, 12565, 0, 0], [0, 0, 9135, 0, 0, 0, 644, 0, 0, 0, 0, 0, 0, -32517, 0, 0, 0, 0, 0, 0, -32973, 0, 0]]
private def blk0 : PolySOSBlockKron := {
  mult := []
  basis := [(0, 0, 2, 0), (1, 0, 2, 0), (2, 0, 2, 0), (0, 1, 2, 0), (1, 1, 2, 0), (0, 2, 2, 0), (0, 0, 4, 0), (0, 0, 1, 1), (1, 0, 1, 1), (2, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1), (0, 2, 1, 1), (0, 0, 3, 1), (0, 0, 0, 2), (1, 0, 0, 2), (2, 0, 0, 2), (0, 1, 0, 2), (1, 1, 0, 2), (0, 2, 0, 2), (0, 0, 2, 2), (0, 0, 1, 3), (0, 0, 0, 4)]
  inv := true
  cScale := 2
  cCols := b0_c0 ++ b0_c1 ++ b0_c2
  rScale := 1
  rDiag := [485012314, 380618588, 390849870, 646854662, 338408804, 411665706, 389339280, 273188318, 296333952, 301193160, 291721726, 411303690, 316624168, 314921574, 467346992, 671661658, 427507244, 538121554, 522761916, 397737010, 393458868, 284564018, 400621528]
  rOff := [(21, 22, -1431570), (6, 13, 6912520), (20, 21, -256382), (13, 20, 7678096), (7, 14, -23440374), (14, 15, -148797312), (0, 7, -64713054), (0, 3, -130121396), (15, 16, -58833658), (3, 5, -46404378), (18, 19, -3465556), (2, 4, 18640914), (10, 22, -18061406), (6, 8, -5144752), (16, 17, 98413792), (1, 5, -54002678), (9, 14, -14247022), (0, 12, -17396636), (10, 19, -2016364), (8, 20, -5613638), (10, 17, -28601418), (1, 8, -105702076), (11, 12, 45509620), (9, 11, -7447352)]
}

private def b1_c0 : List (List Int) := [[-561066, 629894, -392908, 30878, -942096, 1689411, -252618, -175085, 847222, 227859, -244278, 449466, -236593, -749631, 982540, 1226127, -422817, -2608449, 244645, 2832856, -2877339, -2432852, -750134, 442771, -892171, 1340861, -879689, 1170980, -701612, -1018320, -1177181, -858103], [-238208, 1572559, 3003025, 682620, -1783008, -948147, 2733371, -517162, -2480859, 930822, 905774, 300819, 1202555, 0, 453509, 713632, 216167, -265600, -1374620, -953927, 1436070, 1189762, 262322, 365355, 1062402, -1275624, 91222, -1682427, 1528269, 400100, 501049, -309617], [0, 648015, 2044766, 665450, -307731, 659518, 1995980, -991629, -349536, -660875, 211841, 842624, 166390, 0, 253767, 1028800, 660509, -968104, -598089, 844614, -2065575, -1778957, -840045, 459045, 839470, -67733, -387456, 405532, -855065, -434189, -173428, -1165981], [0, 196771, -745046, -274371, -346207, -267780, -746577, 338169, -254147, 644333, 89403, -203151, 194369, 0, 296138, -331378, -549314, 0, 78224, -187393, 973138, 834685, 422511, -19443, -544966, 23447, 84850, -398703, 721588, 170828, -31566, 477528], [0, 286, 2495, 891, 1285, 962, 2446, -1222, 23, -2358, -14771, -31775, -14115, 0, 0, 1311, 1114, 0, -393, 465, -3515, -3097, -1446, -13009, -6931, 15773, -5041, 10690, -3625, -8684, -9756, -5698], [0, -530, -1604, -432, 0, 24, -1501, 519, 724, 503, -7945, -24286, -8269, 0, 0, -542, -460, 0, 574, 269, 503, 432, 317, 2126, 3589, 13849, 18848, -13914, 1540, 2132, 3516, 24656], [0, 0, -60, -19, 0, 47, -52, 86, 61, 82, 10428, 19624, 7722, 0, 0, -40, -30, 0, 21, -28, 113, 71, 90, 10223, -12906, 19983, -10872, -9427, -1946, -9676, -6471, 3992], [0, 0, -86, -5, 0, 186, -78, 90, 196, 85, 11308, 4398, 13329, 0, 0, -22, -10, 0, 62, 68, 0, -19, -54, -3963, 16695, -5256, -14218, -16307, -10043, -344, -5993, 308]]
private def b1_c1 : List (List Int) := [[0, 0, -58, -46, 0, 17, -54, 20, 31, 22, -585, 10654, 3010, 0, 0, -27, -24, 0, 0, 8, 0, 10, -14, 12614, 6730, 10988, 11323, -11617, 10326, -200, -5404, -22237], [0, 0, 22, 6, 0, -20, 27, -10, -26, -11, 6188, 2907, 6224, 0, 0, 0, 0, 0, 0, 3, 0, 0, 2, -10654, -17222, 13018, -578, 1153, -3433, 15652, 9310, 7037], [0, 0, 12, -17, 0, -50, 18, -21, -48, -20, -8382, -12729, -7480, 0, 0, 0, -3, 0, 0, 2, 0, 9, 17, -12765, -15871, -9109, -3637, -21287, 17672, 0, 2245, 7838], [0, 0, 6, 2, 0, -25, 6, 0, -34, -4, -2974, 23581, -350, 0, 0, 0, -3, 0, 0, 0, 0, 0, -1, 137, -2563, -3759, 550, 4646, 1779, 0, -8578, 12537], [0, 0, 4, 4, 0, 0, 0, 0, 3, -1, 5159, -26492, 5123, 0, 0, 0, -1, 0, 0, 1, 0, -8, 10, 7541, -7823, -3320, 1981, 1554, 27774, 0, -2350, 14120], [0, 0, 0, 8, 0, 0, 1, 0, 5, 2, 92, -4215, 1104, 0, 0, 0, 3, 0, 0, 6, 0, 5, 1, 14379, -13411, -7899, 13332, -4369, -16037, 0, -4330, -8849]]
private def blk1 : PolySOSBlockKron := {
  mult := []
  basis := [(0, 0, 1, 0), (1, 0, 1, 0), (2, 0, 1, 0), (3, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (2, 1, 1, 0), (0, 2, 1, 0), (1, 2, 1, 0), (0, 3, 1, 0), (0, 0, 3, 0), (1, 0, 3, 0), (0, 1, 3, 0), (0, 0, 0, 1), (1, 0, 0, 1), (2, 0, 0, 1), (3, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (2, 1, 0, 1), (0, 2, 0, 1), (1, 2, 0, 1), (0, 3, 0, 1), (0, 0, 2, 1), (1, 0, 2, 1), (0, 1, 2, 1), (0, 0, 1, 2), (1, 0, 1, 2), (0, 1, 1, 2), (0, 0, 0, 3), (1, 0, 0, 3), (0, 1, 0, 3)]
  inv := true
  cScale := 2
  cCols := b1_c0 ++ b1_c1
  rScale := 1
  rDiag := [494679982, 452665176, 446742932, 397731314, 342955886, 305880328, 446958312, 398001660, 428719358, 431331136, 434943598, 373599758, 456595274, 491212424, 344974568, 420036750, 399364418, 468809448, 261398188, 444579934, 444082978, 445686612, 401033044, 381210250, 363129524, 314270976, 446718328, 338327506, 387004622, 442987140, 384685944, 395309382]
  rOff := [(0, 13, 88322082), (13, 17, -14167674), (13, 14, 5330004), (0, 4, 5449812), (0, 1, -14661362), (20, 22, 4546564), (15, 16, -23549506), (7, 9, -14206828), (2, 3, 8893282), (21, 22, 7380564), (9, 22, 968362), (16, 19, 5675780), (3, 16, -120888), (8, 9, 23354842), (3, 6, 13448880), (29, 30, -22293938), (10, 12, -35177588), (4, 13, -23663058), (0, 14, -20155208), (14, 17, -5857692), (17, 20, 23226278), (14, 15, 47194690), (1, 4, 2960140), (4, 7, 42638592), (1, 2, 27304396), (20, 21, 51989432), (7, 22, 30652026), (15, 19, 2703540), (2, 16, 42521754), (5, 9, 15024386), (3, 5, 67249282), (19, 21, -18883202), (8, 22, 40020558), (6, 16, 38425054), (6, 8, -29521158), (26, 29, -22884514), (10, 23, 20817528), (7, 13, -19517766), (0, 15, -30378466), (17, 18, 12371088), (14, 18, 24268464), (4, 5, 33051126), (1, 5, 14866224), (18, 20, 14902078), (15, 18, 9360124), (9, 17, -1807108), (2, 15, 20437538), (5, 7, 4878482), (1, 6, 27210310), (18, 21, -21607062), (18, 19, -24849674), (5, 8, -22938320), (2, 8, -24737130), (6, 22, 15187404), (3, 21, 55010116), (5, 13, -20124872), (4, 20, 49834818), (0, 16, 46009728), (8, 20, 20528380), (2, 19, 71897466), (6, 21, -35505594), (23, 26, 36929568), (28, 31, 121122), (11, 24, 16117030), (7, 14, 2367920), (0, 19, -17844444), (8, 17, -33855980), (3, 17, -10179628), (9, 15, -111076736), (3, 20, -95685008), (27, 31, 8917800), (1, 21, -122231126), (25, 26, -50230594), (12, 30, -5054242)]
}

private def b2_c0 : List (List Int) := [[1950644, 1518592, -57030, 149143, 1263043, -1679364, -269120, -257489, -167452, -140444, 1678999, 1686295, -132496, -1142893, -213369, -1259445, 185344, 173696, -543932, 578159, -21780, 245478, -1037059, -99202, 160195], [-24321, 1125604, -23407, 365873, 1074243, 384466, -531467, -248718, -512181, 78133, 0, 1177926, 727934, 277309, 646537, -115, -407238, 287921, 1126431, 421548, -80158, 166745, 307724, 206073, 183561], [0, 1538121, -33304, 408552, 1455176, 404004, 151373, -408016, 159911, -272260, 0, 1557673, 960337, 159110, 735743, -169996, -223791, -101540, -50489, 291389, -164026, 444238, 80540, 270459, -523782], [0, 6665, 1127, 440, 5927, 355, 51659, -213575, 42547, -18294, 0, 12604, 13582, 0, 6499, -1560, -134731, 84396, 122741, 156667, -163352, 92394, -269567, -77949, -229375], [0, 4314, -1049, 1654, 4291, 1692, 27953, 149793, 34740, -11291, 0, 0, -4321, 0, -918, -867, 125098, -86274, -189136, -130986, 127708, -58842, 200839, 73147, 110827], [0, -1325, 333, -481, -1316, -501, -19317, -32016, -15784, 9233, 0, 0, 1375, 0, 225, 236, -15442, 23907, 58668, 35112, 0, 5816, -24810, -12111, -22093], [0, 157, -50, 0, 181, 39, 10099, -3231, 11019, 6957, 0, 0, -222, 0, 133, 11, 5145, 20212, 7747, 14783, 0, 11721, -5012, 5678, -6235], [0, 0, -1, 0, -4, -9, 24867, -1675, 21505, -9247, 0, 0, 2, 0, -28, -4, 33314, -6437, -2645, -7062, 0, 401, -12910, 2098, 7985]]
private def b2_c1 : List (List Int) := [[0, 0, 6, 0, 2, 1, -18731, 29429, -19721, 5131, 0, 0, 16, 0, -8, -5, 0, -6155, -14226, -7478, 0, -26918, 13687, -17887, 13147], [0, 0, -34, 0, 17, -19, 0, -2130, -5060, -1044, 0, 0, -2, 0, 12, 37, 0, 20203, 27016, 7544, 0, -4229, 21845, 12070, 6533], [0, 0, 31, 0, -18, 13, 0, 36793, 973, 3024, 0, 0, 32, 0, -71, 0, 0, -9560, 11964, -28978, 0, -23128, 28594, 6054, 34234], [0, 0, 13, 0, -9, 9, 0, -5685, 2365, -3142, 0, 0, -1, 0, 0, 0, 0, -2465, 5675, 23710, 0, 17033, 2456, -8714, -36177], [0, 0, 8, 0, -2, -3, 0, 14972, -3323, -10725, 0, 0, 0, 0, 0, 0, 0, 5838, -9044, -18820, 0, 24, -13901, -10974, -2968], [0, 0, 5, 0, 0, 2, 0, 15768, -797, -7573, 0, 0, 0, 0, 0, 0, 0, -3782, 6955, 16538, 0, -7633, 0, 20077, -4149]]
private def blk2 : PolySOSBlockKron := {
  mult := [.xpH, .xmH]
  basis := [(0, 0, 1, 0), (1, 0, 1, 0), (2, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 2, 1, 0), (0, 0, 2, 0), (1, 0, 2, 0), (0, 1, 2, 0), (0, 0, 3, 0), (0, 0, 0, 1), (1, 0, 0, 1), (2, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 2, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (0, 0, 2, 1), (0, 0, 0, 2), (1, 0, 0, 2), (0, 1, 0, 2), (0, 0, 1, 2), (0, 0, 0, 3)]
  inv := false
  cScale := 2
  cCols := b2_c0 ++ b2_c1
  rScale := 1
  rDiag := [400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000]
  rOff := [(6, 9, 23813748), (8, 9, -20878314), (0, 6, 50112877), (12, 21, 8663492), (21, 24, -9595626), (5, 8, -935003), (20, 24, -11511434), (1, 7, 15370853), (2, 17, 10243722), (10, 20, 17554130), (3, 6, -39708793), (9, 18, 7502780), (0, 16, -3677533), (11, 21, 16695414), (20, 23, 13126289), (3, 7, 47728291), (17, 23, -6455898), (10, 16, 3285233), (16, 19, 9586697), (7, 11, -2159288), (12, 22, -1050418), (11, 17, 30106340), (15, 22, 7042115), (18, 19, -16815894), (8, 14, 4507175), (10, 22, 70089234), (0, 18, 38193473), (7, 13, -15368416), (13, 16, -62981126), (4, 20, 41135829)]
}

private def blk3 : PolySOSBlockKron := {
  mult := [.xpH, .xpNH]
  basis := [(0, 0, 2, 0), (1, 0, 2, 0), (0, 1, 2, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (0, 0, 0, 2), (1, 0, 0, 2), (0, 1, 0, 2)]
  inv := true
  cScale := 2
  cCols := [[-686653, -12789, -634117, -211763, 411459, -144133, 495485, -5638, 529915], [-38283, -27320, -46043, -60041, 29897, 82746, 0, -46406, -69110], [22756, -34584, 5223, 0, 2982, 75366, 0, -64755, -135391], [0, -7905, -902, 0, 125, 21163, 0, -3401, 34534], [0, -8069, 1744, 0, -53648, 8291, 0, -39284, 0], [0, 4949, 2924, 0, -16975, 27298, 0, 0, 0], [0, -19945, -4975, 0, -24253, 0, 0, 0, 0], [0, 10420, -11736, 0, 0, 0, 0, 0, 0]]
  rScale := 1
  rDiag := [400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000]
  rOff := []
}

private def blk4 : PolySOSBlockKron := {
  mult := [.xmH, .xmNH]
  basis := [(0, 0, 2, 0), (1, 0, 2, 0), (0, 1, 2, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (0, 0, 0, 2), (1, 0, 0, 2), (0, 1, 0, 2)]
  inv := true
  cScale := 2
  cCols := [[361536, -333544, 402669, -93524, 280346, -429153, -128648, -145671, 117671], [-50348, 23910, -65290, 45123, -174287, 168081, 0, 3256, -39129], [-115126, 92109, -126813, 0, -143465, 145063, 0, 5468, -48660], [0, 3842, 21, 0, -38167, 17281, 0, 1153, -17835], [0, 3344, 2875, 0, -15967, 33656, 0, 671, 0], [0, -18854, -6610, 0, -87000, 56666, 0, 0, 0], [0, -31231, 4598, 0, -12287, 0, 0, 0, 0]]
  rScale := 1
  rDiag := [400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000]
  rOff := []
}

private def blk5 : PolySOSBlockKron := {
  mult := [.xpH, .xpNH]
  basis := [(0, 0, 1, 0), (1, 0, 1, 0), (2, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 2, 1, 0), (0, 0, 3, 0), (0, 0, 0, 1), (1, 0, 0, 1), (2, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 2, 0, 1), (0, 0, 2, 1), (0, 0, 1, 2), (0, 0, 0, 3)]
  inv := true
  cScale := 2
  cCols := [[1271904, -37873, -45403, 108925, -118703, -1080442, 343069, 1183878, 154506, -808011, -220140, -269303, -210279, 103795, -405880, -68773], [-18, 122, 26, -74, 123, -52, -20080, 0, 98, -30, -121, 84, -132, -18231, -1844, -3516], [0, -105, -36, 81, -116, 80, 3993, 0, -88, 5, 173, -101, 171, -22833, -8151, 18284], [0, 19, -13, 21, 16, 19, 10374, 0, 13, -7, 0, 3, -20, 2364, -21771, -13787]]
  rScale := 1
  rDiag := [400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000]
  rOff := []
}

private def blk6 : PolySOSBlockKron := {
  mult := [.xmH, .xmNH]
  basis := [(0, 0, 1, 0), (1, 0, 1, 0), (2, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 2, 1, 0), (0, 0, 3, 0), (0, 0, 0, 1), (1, 0, 0, 1), (2, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 2, 0, 1), (0, 0, 2, 1), (0, 0, 1, 2), (0, 0, 0, 3)]
  inv := true
  cScale := 2
  cCols := [[-484, -339, -46, -223, -285, 228, 8755, -451, -436, 2, -76, -79, 10, -10839, -23151, -258], [63, 222, 46, 66, 198, 12, -7752, 0, 159, 154, -62, -43, -13, 18598, -17503, -662], [0, 35, 4, 13, 18, 1, 11354, 0, 32, 25, 3, 1, -2, 23970, 5210, -456]]
  rScale := 1
  rDiag := [400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000]
  rOff := []
}

private def b7_c0 : List (List Int) := [[-2080384, 162434, 754127, -1740316, -207798, 262826, -359259, 31223, -249747, -454595, -1800654, -213624, 1437887, -599136, -346187, 128024, -493151, -347046, -313639, -745459, 162265, -75839, -20511, -508802, -231423], [-221727, -276736, 83883, -1632698, -587475, -1364622, 186689, 452681, 21308, 422321, 0, -134905, -154893, -667944, -545052, -11281, 228438, -1360681, -315946, -402627, -118403, -149195, 532106, -434199, 57340], [0, -584594, -863420, 921902, 281906, 342917, -323072, -581734, 793879, -351928, 0, -208869, -183694, 1219036, 1215484, -235067, -266205, -1035941, -526224, -11002, -158944, -118437, -149704, 136127, -376429], [0, -4009, -2956, 783, -3927, 1805, 179795, 119289, -27634, -19784, 0, -2092, -2049, 0, -705, 824, -74646, -131235, -171933, -94498, -130057, -160842, 125714, -139065, 93586], [0, -25, -44, -151, -36, -156, 54158, 48170, -3716, 10371, 0, 0, -20, 0, 24, 88, -22008, -5887, -20771, -13497, -47252, -49158, 24123, -14752, 42256], [0, 43, -89, -391, 113, -560, 20991, 26662, 8750, 4934, 0, 0, -14, 0, 73, -29, 4889, -20070, -8851, 5899, 0, -3827, 14221, -7133, 14893], [0, -68, -37, 0, -146, 37, 13002, 27267, 11754, 4791, 0, 0, -12, 0, -3, 43, 16273, 6449, -20333, 9930, 0, 2488, 903, 11103, 6705], [0, 0, 9, 0, -6, -7, -29475, 1981, 2649, 15711, 0, 0, 1, 0, 3, -22, -27334, 7083, -1013, 9428, 0, 739, 2289, -7741, -3577]]
private def b7_c1 : List (List Int) := [[0, 0, -6, 0, 2, 12, -23109, -16866, -5507, 6499, 0, 0, 0, 0, -4, 12, 0, -25753, 248, -17494, 0, 467, -2731, -10602, -11280], [0, 0, -18, 0, 28, -51, 0, -20093, 11683, -6235, 0, 0, -4, 0, 18, -130, 0, -11899, 3277, 3529, 0, -1062, -22942, 1368, -10097], [0, 0, -6, 0, -10, -6, 0, 8838, -6205, 4722, 0, 0, -14, 0, -27, 0, 0, 11243, -229, -6976, 0, -8857, -8355, 4735, 14147], [0, 0, -11, 0, -16, 13, 0, 13531, 2175, -5439, 0, 0, -7, 0, 0, 0, 0, 4925, 2335, 7357, 0, -9690, 16501, 6525, -4951], [0, 0, -19, 0, 12, -3, 0, 7129, -1499, -26769, 0, 0, 0, 0, 0, 0, 0, -7926, -1113, 4451, 0, 3908, -12129, 29981, -147], [0, 0, -4, 0, 5, 0, 0, 10334, 10748, -6382, 0, 0, 0, 0, 0, 0, 0, 5171, 8370, -12323, 0, 2595, 0, -10184, -3394], [0, 0, 9, 0, 27, -14, 0, 10596, -13134, 4241, 0, 0, 0, 0, 0, 0, 0, 889, 10649, 6645, 0, 0, 0, -12263, -15537]]
private def blk7 : PolySOSBlockKron := {
  mult := [.ypK, .ymK]
  basis := [(0, 0, 1, 0), (1, 0, 1, 0), (2, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 2, 1, 0), (0, 0, 2, 0), (1, 0, 2, 0), (0, 1, 2, 0), (0, 0, 3, 0), (0, 0, 0, 1), (1, 0, 0, 1), (2, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 2, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (0, 0, 2, 1), (0, 0, 0, 2), (1, 0, 0, 2), (0, 1, 0, 2), (0, 0, 1, 2), (0, 0, 0, 3)]
  inv := false
  cScale := 2
  cCols := b7_c0 ++ b7_c1
  rScale := 1
  rDiag := [400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000]
  rOff := [(20, 24, -2211624), (21, 24, 2515040), (10, 20, 8744051), (12, 21, -4081779), (5, 8, 3548467), (8, 9, -13898446), (13, 22, 12083191), (6, 9, 28121743), (15, 18, 8762844), (11, 20, 53821883), (0, 6, -395542), (10, 16, -26241366), (11, 22, 101822520), (6, 19, -29381882), (3, 8, 10973198), (18, 19, -4863697), (0, 16, 58659518), (16, 23, -5611889), (5, 7, -8358352), (3, 18, 32192725), (17, 23, -2898973), (2, 7, 11470453), (14, 17, 2622954), (1, 21, -12049751), (3, 7, -35529627), (13, 17, 4443808), (4, 16, -11605919)]
}

private def blk8 : PolySOSBlockKron := {
  mult := [.ypK, .ypNK]
  basis := [(0, 0, 2, 0), (1, 0, 2, 0), (0, 1, 2, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (0, 0, 0, 2), (1, 0, 0, 2), (0, 1, 0, 2)]
  inv := true
  cScale := 2
  cCols := [[746443, 402736, -632090, -99195, 92430, 270900, -703223, -716761, -497833], [-212005, 444873, 862525, -112730, 115170, 116825, 0, 13029, 269131], [29059, -155008, -234466, 0, -14966, -51444, 0, -3957, -69510], [0, 28695, 4167, 0, -8854, 15993, 0, -1883, -27013], [0, -17377, 29411, 0, 11469, -4977, 0, -2042, 0], [0, -31330, -29583, 0, 10511, -75505, 0, 0, 0], [0, -23956, -15466, 0, -37603, 0, 0, 0, 0]]
  rScale := 1
  rDiag := [400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000]
  rOff := []
}

private def blk9 : PolySOSBlockKron := {
  mult := [.ymK, .ymNK]
  basis := [(0, 0, 2, 0), (1, 0, 2, 0), (0, 1, 2, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (0, 0, 0, 2), (1, 0, 0, 2), (0, 1, 0, 2)]
  inv := true
  cScale := 2
  cCols := [[14565, 20692, 14919, -223751, -292678, 268776, -182240, -195442, 68493], [33408, 31514, 34194, 33735, 19609, 15296, 0, -878, -14037], [-31775, -3243, -32788, 0, -27525, 25759, 0, 7988, -18684], [0, -31613, 58, 0, 13107, -25289, 0, -13768, 35436], [0, 15838, 529, 0, 16049, -35036, 0, -7494, 0], [0, 22361, -243, 0, -37399, 65280, 0, 0, 0], [0, -23260, -415, 0, -24913, 0, 0, 0, 0]]
  rScale := 1
  rDiag := [400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000]
  rOff := []
}

private def blk10 : PolySOSBlockKron := {
  mult := [.ypK, .ypNK]
  basis := [(0, 0, 1, 0), (1, 0, 1, 0), (2, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 2, 1, 0), (0, 0, 3, 0), (0, 0, 0, 1), (1, 0, 0, 1), (2, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 2, 0, 1), (0, 0, 2, 1), (0, 0, 1, 2), (0, 0, 0, 3)]
  inv := true
  cScale := 2
  cCols := [[-737620, 7721, 97347, -74458, 91915, 590502, 98217, -698700, -109478, 534249, 103479, 164558, 80018, 201802, -45594, -190848], [-23, -124, -105, 22, -1, 34, -19338, 0, -63, -68, 93, 100, 45, 8300, 26212, -1089], [0, -47, -87, 31, -6, -4, -9939, 0, -16, -28, 73, 69, -11, -22875, 7922, 20657], [0, -11, 21, 1, -2, -19, -9729, 0, -12, 0, 0, -2, 0, -5993, -23415, -26831]]
  rScale := 1
  rDiag := [400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000]
  rOff := []
}

private def blk11 : PolySOSBlockKron := {
  mult := [.ymK, .ymNK]
  basis := [(0, 0, 1, 0), (1, 0, 1, 0), (2, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 2, 1, 0), (0, 0, 3, 0), (0, 0, 0, 1), (1, 0, 0, 1), (2, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 2, 0, 1), (0, 0, 2, 1), (0, 0, 1, 2), (0, 0, 0, 3)]
  inv := true
  cScale := 2
  cCols := [[-533, -28, 18, -475, -22, 37, -53, -525, -198, 280, -290, -205, -33, -10075, -4592, 21713], [62, 136, 12, -271, 111, -319, -1183, 0, -31, -42, -294, -244, -61, 28101, -8253, 9404], [0, -10, 1, -272, -23, -261, 827, 0, -62, -56, -204, -160, -58, -1822, -48794, -26694]]
  rScale := 1
  rDiag := [400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000, 400000000]
  rOff := []
}

def cert : PolySOSCertKron := {
  deg := 8
  bits := 58
  rNum := 17
  rDen := 25
  pDen := 100000000
  lhsScale := 80000
  pTerms := [(0, 0, 7439253), (0, 1, 15510967), (1, 0, 16346905), (0, 2, 8514534), (1, 1, 27832272), (2, 0, 10717573), (0, 3, 847033), (1, 2, 8280773), (2, 1, 11910840), (3, 0, 2329433), (0, 4, 1257116), (1, 3, -3389325), (2, 2, -2681369), (3, 1, -298356), (4, 0, 448241), (0, 5, 1908986), (1, 4, -343108), (2, 3, -3774542), (3, 2, -1661071), (4, 1, -1155942), (5, 0, 563743), (0, 6, 1386436), (1, 5, 993011), (2, 4, -2791806), (3, 3, 2654401), (4, 2, -1510302), (5, 1, -494549), (6, 0, 824233), (0, 7, 481129), (1, 6, 1491908), (2, 5, -2860152), (3, 4, -158394), (4, 3, 1125350), (5, 2, -2209319), (6, 1, 1006331), (7, 0, 359130), (0, 8, 51812), (1, 7, 411543), (2, 6, 70518), (3, 5, -1892259), (4, 4, 1091560), (5, 3, -1154088), (6, 2, 146908), (7, 1, 337348), (8, 0, 35092)]
  blocks := [blk0, blk1, blk2, blk3, blk4, blk5, blk6, blk7, blk8, blk9, blk10, blk11]
}

theorem cert_ok : checkPolySOSCertKron cert = true := by decide +kernel

def u1d_0 : PolyU1DCert := {
  muNum := 1, muDen := 2,
  tauNum := 17, tauDen := 20,
  uNum := 20071, uDen := 1000000,
  deg := 8, tree := (.split (.split .leaf (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)
}
theorem u1d_0_ok : checkPolyU1DKron cert u1d_0 = true := by decide +kernel

def u1d_1 : PolyU1DCert := {
  muNum := 1, muDen := 2,
  tauNum := 9, tauDen := 10,
  uNum := 9432, uDen := 1000000,
  deg := 8, tree := (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) .leaf)) .leaf) .leaf)
}
theorem u1d_1_ok : checkPolyU1DKron cert u1d_1 = true := by decide +kernel

def u1d_2 : PolyU1DCert := {
  muNum := 1, muDen := 2,
  tauNum := 19, tauDen := 20,
  uNum := 2997, uDen := 1000000,
  deg := 8, tree := (.split (.split (.split (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf)
}
theorem u1d_2_ok : checkPolyU1DKron cert u1d_2 = true := by decide +kernel

end YuQ9.Exterior.Claim4ScalarDataA0


