-- Prove2me | Definitions.hex_c4.hex_c7.Def_YuQ9_E703
-- name    : YuQ9_E703
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T01:03:03.765283+00:00
-- url     : https://prove2.me/theorems/c4c76f3b-d126-5028-b5b0-4119d70f0033

import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_61.hex_ed.Def_YuQ9_E700
import Definitions.hex_d9.hex_84.Def_YuQ9_E702
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Base97Eval`: Pure-`Init` Base97 / HC / RHC / Tail Evaluator & Dual Aggregator

Pure Lean 4 core (`Init` + `YuHalf.Cert.Ball96` + `YuQ9.Cert.Ball96Ext` only — **ZERO Mathlib
imports**). Re-exports `Base97EvalTails` and `Base97EvalRows` and adds the degree-10 Bernstein
`U_{r_0} - U_r` sparse dual expectation aggregator (`evalDualExpectGap`) and scalar gap checker
(`evalDualExpectGapSimple`).

Real-number soundness proofs live in `YuQ9/Cert/Base97SoundTails.lean`,
`YuQ9/Cert/Base97SoundRows.lean`, and `YuQ9/Cert/Base97Sound.lean`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.Base97Eval

open YuHalf.Cert

/-! ## 6. Degree-10 Bernstein `U_{r_0} - U_r` Sparse Dual Aggregator -/

/-- Flat degree-`≤ 10` univariate polynomial `c0 + c1 r + ... + c10 r^{10}` in `Ball96`. -/
structure Poly10B where
  c0  : B
  c1  : B
  c2  : B
  c3  : B
  c4  : B
  c5  : B
  c6  : B
  c7  : B
  c8  : B
  c9  : B
  c10 : B

namespace Poly10B

def zero : Poly10B :=
  ⟨B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero⟩

def const (x : B) : Poly10B :=
  ⟨x, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero⟩

def get (p : Poly10B) : Nat → B
  | 0 => p.c0 | 1 => p.c1 | 2 => p.c2 | 3 => p.c3 | 4 => p.c4 | 5 => p.c5
  | 6 => p.c6 | 7 => p.c7 | 8 => p.c8 | 9 => p.c9 | _ => p.c10

def add (p q : Poly10B) : Poly10B :=
  ⟨B.add p.c0 q.c0, B.add p.c1 q.c1, B.add p.c2 q.c2, B.add p.c3 q.c3, B.add p.c4 q.c4,
   B.add p.c5 q.c5, B.add p.c6 q.c6, B.add p.c7 q.c7, B.add p.c8 q.c8, B.add p.c9 q.c9,
   B.add p.c10 q.c10⟩

def scale (s : B) (p : Poly10B) : Poly10B :=
  ⟨B.mul s p.c0, B.mul s p.c1, B.mul s p.c2, B.mul s p.c3, B.mul s p.c4,
   B.mul s p.c5, B.mul s p.c6, B.mul s p.c7, B.mul s p.c8, B.mul s p.c9, B.mul s p.c10⟩

def addScaled (p : Poly10B) (s : B) (q : Poly10B) : Poly10B :=
  add p (scale s q)

/-- Exact polynomial `-F_9(r) = -(36 r² + 126 r⁴ + 84 r⁶ + 9 r⁸)`. -/
def negF9 : Poly10B :=
  ⟨B.zero, B.zero, B.ofInt (-36), B.zero, B.ofInt (-126), B.zero,
   B.ofInt (-84), B.zero, B.ofInt (-9), B.zero, B.zero⟩

/-- `r^k - r₀^k` as a `Poly10B` (`1 ≤ k ≤ 10`). -/
def powDiff (r0B : B) (k : Nat) : Poly10B :=
  let c0 := B.neg (B.powNat r0B k)
  match k with
  | 1 => ⟨c0, B.one, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero⟩
  | 2 => ⟨c0, B.zero, B.one, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero⟩
  | 3 => ⟨c0, B.zero, B.zero, B.one, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero⟩
  | 4 => ⟨c0, B.zero, B.zero, B.zero, B.one, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero⟩
  | 5 => ⟨c0, B.zero, B.zero, B.zero, B.zero, B.one, B.zero, B.zero, B.zero, B.zero, B.zero⟩
  | 6 => ⟨c0, B.zero, B.zero, B.zero, B.zero, B.zero, B.one, B.zero, B.zero, B.zero, B.zero⟩
  | 7 => ⟨c0, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.one, B.zero, B.zero, B.zero⟩
  | _ => ⟨c0, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.one⟩

/-- `r^a (1 - r^b) - r₀^a (1 - r₀^b) = (r^a - r₀^a) - (r^{a+b} - r₀^{a+b})`. -/
def prodPowDiff (r0B : B) (a b : Nat) : Poly10B :=
  add (powDiff r0B a) (scale B.negOne (powDiff r0B (Nat.add a b)))

end Poly10B

/-- `F_9(r) = 36 r² + 126 r⁴ + 84 r⁶ + 9 r⁸` in `Ball96`. -/
def f9Ball (rB : B) : B :=
  B.withStrict (B.sq rB) fun r2 =>
  B.mul r2 (B.add (B.ofInt 36)
    (B.mul r2 (B.add (B.ofInt 126)
      (B.mul r2 (B.add (B.ofInt 84) (B.mul (B.ofInt 9) r2))))))

/-- Degree-10 affine shift `affineShiftPoly 10 rLo rHi c j` in `Ball96`. -/
def affineShift10At (rLoB drB : B) (p : Poly10B) (j : Nat) : B :=
  let rec sumFrom (k : Nat) (acc : B) : B :=
    if Nat.blt k j then acc
    else
      let term := B.mul (B.mul (B.mul (p.get k) (B.ofInt (Int.ofNat (chooseNat k j))))
                               (B.powNat rLoB (Nat.sub k j)))
                        (B.powNat drB j)
      let acc' := B.add acc term
      match k with
      | 0 => acc'
      | k' + 1 => sumFrom k' acc'
  sumFrom 10 B.zero

/-- Full degree-10 affine shift `Poly10B`. -/
def affineShift10B (rLoB rHiB : B) (p : Poly10B) : Poly10B :=
  B.withStrict (B.sub rHiB rLoB) fun drB =>
  ⟨affineShift10At rLoB drB p 0, affineShift10At rLoB drB p 1, affineShift10At rLoB drB p 2,
   affineShift10At rLoB drB p 3, affineShift10At rLoB drB p 4, affineShift10At rLoB drB p 5,
   affineShift10At rLoB drB p 6, affineShift10At rLoB drB p 7, affineShift10At rLoB drB p 8,
   affineShift10At rLoB drB p 9, affineShift10At rLoB drB p 10⟩

/-- Degree-10 Bernstein coefficient `i ∈ 0..10` from already-shifted `q = affineShift10B rLoB rHiB p`. -/
def bernFromShift10At (q : Poly10B) (i : Nat) : B :=
  let rec sumDown (j : Nat) (acc : B) : B :=
    let ratio := B.ofRat (Int.ofNat (chooseNat i j)) (chooseNat 10 j)
    let acc' := B.add acc (B.mul (q.get j) ratio)
    match j with
    | 0 => acc'
    | j' + 1 => sumDown j' acc'
  sumDown i B.zero

/-- Degree-10 Bernstein coefficient `bernCoeff 10 rLoB rHiB p i` in `Ball96`. -/
def bernCoeff10B (rLoB rHiB : B) (p : Poly10B) : Poly10B :=
  let q := affineShift10B rLoB rHiB p
  ⟨bernFromShift10At q 0, bernFromShift10At q 1, bernFromShift10At q 2, bernFromShift10At q 3,
   bernFromShift10At q 4, bernFromShift10At q 5, bernFromShift10At q 6, bernFromShift10At q 7,
   bernFromShift10At q 8, bernFromShift10At q 9, bernFromShift10At q 10⟩

/-- Accumulator of the baseline `r`-polynomial `p0` and the 11 nontrivial source-moment
`r`-polynomials matching `YuQ9.Base97.BernsteinUr.SourceMoment`. -/
structure MomPolys10B where
  p0   : Poly10B
  pBet : Poly10B
  pV   : Poly10B
  pB2  : Poly10B
  pDb  : Poly10B
  pCa  : Poly10B
  pY4  : Poly10B
  pY6  : Poly10B
  pDy2 : Poly10B
  pDy4 : Poly10B
  pCy5 : Poly10B
  pCy3 : Poly10B

namespace MomPolys10B

def init (extraRhsB : B) : MomPolys10B :=
  { p0 := Poly10B.add Poly10B.negF9 (Poly10B.const extraRhsB)
    pBet := Poly10B.zero, pV := Poly10B.zero, pB2 := Poly10B.zero, pDb := Poly10B.zero
    pCa := Poly10B.zero, pY4 := Poly10B.zero, pY6 := Poly10B.zero, pDy2 := Poly10B.zero
    pDy4 := Poly10B.zero, pCy5 := Poly10B.zero, pCy3 := Poly10B.zero }

end MomPolys10B

/-- Exact degree-`≤ 5` polynomial `r ↦ RHS_i(r)` for active row `idx` in `Poly10B`. -/
def evalRowRhsPoly10 (bp : BoxParams) (idx : Nat) : Poly10B :=
  if bnot (isRowAllowed bp idx) then Poly10B.const ⟨0, 0, false⟩
  else if band (Nat.ble 7 idx) (Nat.ble idx 10) then
    let (b0, v0, sig) := mcCormickSpec bp idx
    let c := B.mul sig (B.mul b0 v0)
    ⟨c, B.zero, B.neg c, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero⟩
  else if bor (Nat.beq idx 11) (Nat.beq idx 16) then
    ⟨B.zero, B.zero, B.zero, B.zero, B.one, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 50 then
    let c := B.add (secPowB bp 3).2 (B.div (eaB bp) (B.ofInt 15))
    ⟨B.zero, B.zero, B.zero, c, B.zero, B.neg c, B.zero, B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 51 then
    let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
    let c := B.add (B.scalePow2 (B.powNat vm 3) 1) (B.div (eaB bp) (B.ofInt 15))
    ⟨B.zero, B.zero, B.zero, c, B.zero, B.neg c, B.zero, B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 52 then
    let eb := ebB bp
    let ebet := ebetaB bp
    let m0 := B.add (B.mul (B.mul B.six bp.bHiB) (secPowB bp 2).2) eb
    ⟨B.div ebet B.three, B.zero,
     B.div (B.add m0 (B.scalePow2 ebet 1)) B.three, B.zero,
     B.div (B.sub (B.neg m0) (B.mul B.three ebet)) B.three,
     B.zero, B.zero, B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 53 then
    let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
    let eb := ebB bp
    let ebet := ebetaB bp
    let m0 := B.add (B.mul (B.mul B.six bp.bLoB) (B.sq vm)) eb
    ⟨B.div ebet B.three, B.zero,
     B.div (B.add m0 (B.scalePow2 ebet 1)) B.three, B.zero,
     B.div (B.sub (B.neg m0) (B.mul B.three ebet)) B.three,
     B.zero, B.zero, B.zero, B.zero, B.zero, B.zero⟩
  else Poly10B.const (evalRowRhsAnchor bp idx)

/-- Accumulate equality `h_j` contribution (`evalEqRhs j` + `U_{r_0} - U_r` diff for `j ∈ {3, 4}`). -/
def addEqContrib10B (bp : BoxParams) (acc : MomPolys10B) (j : Nat) (w : B) : MomPolys10B :=
  let r0 := bp.r0B
  match j with
  | 0 => { acc with p0 := Poly10B.add acc.p0 (Poly10B.const w) }
  | 1 | 2 => acc
  | 3 => { acc with pV := Poly10B.addScaled acc.pV w (Poly10B.powDiff r0 1) }
  | 4 =>
    let inv3 := B.ofRat 1 3
    let w3 := B.mul w inv3
    { acc with
      pCy3 := Poly10B.addScaled acc.pCy3 w3 (Poly10B.powDiff r0 3)
      pY4  := Poly10B.addScaled acc.pY4  w3 (Poly10B.prodPowDiff r0 1 2) }
  | _ => { acc with p0 := Poly10B.const ⟨0, 0, false⟩ }

/-- Accumulate active row `idx` contribution (`w * RHS_idx(r)` + `w * (U_{r_0} - U_r)` diff). -/
def addRowContrib10B (bp : BoxParams) (acc : MomPolys10B) (idx : Nat) (w : B) : MomPolys10B :=
  let r0 := bp.r0B
  let acc := { acc with p0 := Poly10B.addScaled acc.p0 w (evalRowRhsPoly10 bp idx) }
  if bnot (isRowAllowed bp idx) then acc
  else if band (Nat.ble 7 idx) (Nat.ble idx 10) then
    let (b0, v0, sig) := mcCormickSpec bp idx
    let d2 := Poly10B.powDiff r0 2
    let ws := B.mul w sig
    { acc with
      pDy2 := Poly10B.addScaled acc.pDy2 (B.neg ws) d2
      pV   := Poly10B.addScaled acc.pV   (B.mul ws b0) d2
      pBet := Poly10B.addScaled acc.pBet (B.mul ws v0) d2 }
  else if Nat.beq idx 11 then
    { acc with
      pV   := Poly10B.addScaled acc.pV   w (Poly10B.prodPowDiff r0 2 2)
      pBet := Poly10B.addScaled acc.pBet (B.neg w) (Poly10B.powDiff r0 4) }
  else if Nat.beq idx 12 then
    { acc with
      pCa := Poly10B.addScaled acc.pCa w (Poly10B.powDiff r0 2)
      pV  := Poly10B.addScaled acc.pV  w (Poly10B.prodPowDiff r0 2 1) }
  else if Nat.beq idx 13 then
    let d1 := Poly10B.powDiff r0 1
    let bSum := B.add bp.bLoB bp.bHiB
    let bProd := B.mul bp.bLoB bp.bHiB
    { acc with
      pDb  := Poly10B.addScaled acc.pDb  w d1
      pBet := Poly10B.addScaled acc.pBet (B.neg (B.mul w bSum)) d1
      p0   := Poly10B.addScaled acc.p0   (B.mul w bProd) d1 }
  else if Nat.beq idx 14 then
    let d1 := Poly10B.powDiff r0 1
    let w4 := B.scalePow2 w (-2)
    let bSum := B.add bp.bLoB bp.bHiB
    let bProd := B.mul bp.bLoB bp.bHiB
    { acc with
      pDb  := Poly10B.addScaled acc.pDb  w4 d1
      pCa  := Poly10B.addScaled acc.pCa  w4 d1
      pBet := Poly10B.addScaled acc.pBet (B.neg (B.mul w4 bSum)) d1
      p0   := Poly10B.addScaled acc.p0   (B.mul w4 bProd) d1 }
  else if Nat.beq idx 15 then
    let d2 := Poly10B.powDiff r0 2
    let d3 := Poly10B.powDiff r0 3
    let d21 := Poly10B.prodPowDiff r0 2 1
    let bSum := B.add bp.bLoB bp.bHiB
    let bProd := B.mul bp.bLoB bp.bHiB
    { acc with
      pB2  := Poly10B.addScaled acc.pB2  (B.neg w) d2
      pCa  := Poly10B.addScaled acc.pCa  w d2
      pDb  := Poly10B.addScaled acc.pDb  w d3
      pV   := Poly10B.addScaled acc.pV   w d21
      pBet := Poly10B.addScaled acc.pBet (B.mul w bSum) d21
      p0   := Poly10B.addScaled acc.p0   (B.neg (B.mul w bProd)) d21 }
  else if Nat.beq idx 16 then
    let d2 := Poly10B.powDiff r0 2
    let d22 := Poly10B.prodPowDiff r0 2 2
    let bSum := B.add bp.bLoB bp.bHiB
    let bProd := B.mul bp.bLoB bp.bHiB
    { acc with
      pB2  := Poly10B.addScaled acc.pB2  (B.neg w) d2
      pV   := Poly10B.addScaled acc.pV   w d22
      pBet := Poly10B.addScaled acc.pBet (B.mul w bSum) d22
      p0   := Poly10B.addScaled acc.p0   (B.neg (B.mul w bProd)) d22 }
  else if band (Nat.ble 26 idx) (Nat.ble idx 33) then
    let (z, b0, v0) := coupledDY2Spec bp idx
    let d1 := Poly10B.powDiff r0 1
    let d31 := Poly10B.prodPowDiff r0 3 1
    let bSum := B.add bp.bLoB bp.bHiB
    let bProd := B.mul bp.bLoB bp.bHiB
    let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
    let z2 := B.sq z
    { acc with
      pDb  := Poly10B.addScaled acc.pDb  w d1
      pDy2 := Poly10B.addScaled acc.pDy2 (B.mul w (B.scalePow2 z 1)) d31
      pY4  := Poly10B.addScaled acc.pY4  (B.mul w z2) d31
      pV   := Poly10B.addScaled acc.pV   (B.neg (B.mul w (B.add (B.mul (B.scalePow2 z 1) b0)
                                                                (B.mul (B.scalePow2 z2 1) vm)))) d31
      pBet := Poly10B.addScaled (Poly10B.addScaled acc.pBet (B.neg (B.mul w bSum)) d1)
                                (B.neg (B.mul w (B.mul (B.scalePow2 z 1) v0))) d31
      p0   := Poly10B.addScaled (Poly10B.addScaled acc.p0 (B.mul w bProd) d1)
                                (B.mul w (B.add (B.mul (B.scalePow2 z 1) (B.mul b0 v0))
                                                (B.mul z2 (B.sq vm)))) d31 }
  else if band (Nat.ble 34 idx) (Nat.ble idx 37) then
    let z := coupledCY3Z idx
    let z2 := B.sq z
    let (s3, i3) := secPowB bp 3
    let d2 := Poly10B.powDiff r0 2
    let d21 := Poly10B.prodPowDiff r0 2 1
    let d51 := Poly10B.prodPowDiff r0 5 1
    { acc with
      pCa  := Poly10B.addScaled acc.pCa w d2
      pV   := Poly10B.addScaled (Poly10B.addScaled acc.pV w d21)
                                (B.mul w (B.mul (B.ofRat 3 2) (B.mul z2 s3))) d51
      pCy3 := Poly10B.addScaled acc.pCy3 (B.mul w (B.scalePow2 z 1)) d51
      pY4  := Poly10B.addScaled acc.pY4 (B.neg (B.mul w (B.add (B.scalePow2 z 1)
                                                               (B.mul (B.ofRat 9 4) (B.mul z2 bp.vLoB))))) d51
      pY6  := Poly10B.addScaled acc.pY6 (B.mul w (B.mul (B.ofRat 3 4) z2)) d51
      p0   := Poly10B.addScaled acc.p0  (B.mul w (B.mul (B.ofRat 3 2) (B.mul z2 i3))) d51 }
  else if Nat.beq idx 50 then
    let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
    let (s3, _) := secPowB bp 3
    let d5 := Poly10B.powDiff r0 5
    let dk := Poly10B.prodPowDiff r0 3 2
    let dq6 := Poly10B.add (Poly10B.scale B.two (Poly10B.powDiff r0 1))
                (Poly10B.add (Poly10B.scale (B.ofInt (-5)) (Poly10B.powDiff r0 3))
                             (Poly10B.scale B.three d5))
    { acc with
      pCy5 := Poly10B.addScaled acc.pCy5 (B.div w (B.ofInt 15)) d5
      pCy3 := Poly10B.addScaled acc.pCy3 (B.mul w (B.mul (B.ofRat 2 3) vm)) dk
      pY4  := Poly10B.addScaled acc.pY4  (B.neg (B.mul w (B.mul (B.ofRat 1 6) vm))) dk
      pY6  := Poly10B.addScaled acc.pY6  (B.div w (B.ofInt 30)) dq6
      pV   := Poly10B.addScaled acc.pV   (B.mul w s3) dk }
  else if Nat.beq idx 51 then
    let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
    let d5 := Poly10B.powDiff r0 5
    let dk := Poly10B.prodPowDiff r0 3 2
    let dq6 := Poly10B.add (Poly10B.scale B.two (Poly10B.powDiff r0 1))
                (Poly10B.add (Poly10B.scale (B.ofInt (-5)) (Poly10B.powDiff r0 3))
                             (Poly10B.scale B.three d5))
    { acc with
      pCy5 := Poly10B.addScaled acc.pCy5 (B.neg (B.div w (B.ofInt 15))) d5
      pCy3 := Poly10B.addScaled acc.pCy3 (B.neg (B.mul w (B.mul (B.ofRat 2 3) vm))) dk
      pY4  := Poly10B.addScaled acc.pY4  (B.mul w (B.mul (B.ofRat 1 6) vm)) dk
      pY6  := Poly10B.addScaled acc.pY6  (B.neg (B.div w (B.ofInt 30))) dq6
      pV   := Poly10B.addScaled acc.pV   (B.neg (B.mul w (B.mul B.three (B.sq vm)))) dk }
  else if Nat.beq idx 52 then
    let bm := B.scalePow2 (B.add bp.bLoB bp.bHiB) (-1)
    let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
    let (s2, _) := secPowB bp 2
    let d4 := Poly10B.powDiff r0 4
    let dk2 := Poly10B.prodPowDiff r0 2 2
    let dhs := Poly10B.add (Poly10B.scale (B.ofInt (-4)) (Poly10B.powDiff r0 2))
                           (Poly10B.scale B.three d4)
    { acc with
      pDy4 := Poly10B.addScaled acc.pDy4 (B.div w B.three) d4
      pDy2 := Poly10B.addScaled acc.pDy2 (B.mul w (B.scalePow2 vm 1)) dk2
      pY4  := Poly10B.addScaled acc.pY4  (B.div (B.mul w bm) B.three) dhs
      pV   := Poly10B.addScaled acc.pV   (B.mul w (B.scalePow2 (B.mul bp.bHiB s2) 1)) dk2 }
  else if Nat.beq idx 53 then
    let bm := B.scalePow2 (B.add bp.bLoB bp.bHiB) (-1)
    let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
    let d4 := Poly10B.powDiff r0 4
    let dk2 := Poly10B.prodPowDiff r0 2 2
    let dhs := Poly10B.add (Poly10B.scale (B.ofInt (-4)) (Poly10B.powDiff r0 2))
                           (Poly10B.scale B.three d4)
    { acc with
      pDy4 := Poly10B.addScaled acc.pDy4 (B.neg (B.div w B.three)) d4
      pDy2 := Poly10B.addScaled acc.pDy2 (B.neg (B.mul w (B.scalePow2 vm 1))) dk2
      pY4  := Poly10B.addScaled acc.pY4  (B.neg (B.div (B.mul w bm) B.three)) dhs
      pV   := Poly10B.addScaled acc.pV   (B.neg (B.mul w (B.mul B.four (B.mul bp.bLoB vm)))) dk2 }
  else if band (Nat.ble 58 idx) (Nat.ble idx 66) then
    let (z3, z5) := chaosZ3Z5 idx
    let z32 := B.sq z3
    let z52 := B.sq z5
    let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
    let (s3, i3) := secPowB bp 3
    let (s5, i5) := secPowB bp 5
    let ea := eaB bp
    let d2 := Poly10B.powDiff r0 2
    let d21 := Poly10B.prodPowDiff r0 2 1
    let d51 := Poly10B.prodPowDiff r0 5 1
    let d73 := Poly10B.prodPowDiff r0 7 3
    { acc with
      pCa  := Poly10B.addScaled acc.pCa w d2
      pV   := Poly10B.addScaled
                (Poly10B.addScaled (Poly10B.addScaled acc.pV w d21)
                  (B.mul w (B.mul (B.ofRat 3 2) (B.mul z32 s3))) d51)
                (B.mul w (B.add (B.mul (B.ofInt (-30)) (B.mul z5 s3))
                                (B.mul (B.ofInt 120) (B.mul z52 s5)))) d73
      pCy3 := Poly10B.addScaled
                (Poly10B.addScaled acc.pCy3 (B.mul w (B.scalePow2 z3 1)) d51)
                (B.mul w (B.mul (B.ofInt (-20)) (B.mul z5 vm))) d73
      pCy5 := Poly10B.addScaled acc.pCy5 (B.mul w (B.scalePow2 z5 1)) d73
      pY4  := Poly10B.addScaled
                (Poly10B.addScaled acc.pY4
                  (B.neg (B.mul w (B.add (B.scalePow2 z3 1)
                                         (B.mul (B.ofRat 9 4) (B.mul z32 bp.vLoB))))) d51)
                (B.mul w (B.mul B.five (B.mul z5 vm))) d73
      pY6  := Poly10B.addScaled
                (Poly10B.addScaled acc.pY6 (B.mul w (B.mul (B.ofRat 3 4) z32)) d51)
                (B.mul w (B.mul B.three z5)) d73
      p0   := Poly10B.addScaled
                (Poly10B.addScaled acc.p0 (B.mul w (B.mul (B.ofRat 3 2) (B.mul z32 i3))) d51)
                (B.mul w (B.add (B.sub (B.mul (B.ofInt (-30)) (B.mul z5 i3))
                                       (B.mul (B.scalePow2 z5 1) ea))
                                (B.mul (B.ofInt 120) (B.mul z52 i5)))) d73 }
  else acc

/-- Accumulate sparse equality list `h : List (Nat × Int × Nat)` (`j, num, den`). -/
def foldEqs10B (bp : BoxParams) : List (Nat × RatPair) → MomPolys10B → Bool × MomPolys10B
  | [], acc => (true, acc)
  | (j, q) :: rest, acc =>
    let okJ := band (Nat.ble j 4) (qValid q)
    if bnot okJ then (false, acc)
    else foldEqs10B bp rest (addEqContrib10B bp acc j (qToB q))

/-- Accumulate sparse nonnegative inequality list `lam : List (Nat × Int × Nat)` (`idx, num, den`).
Hard-rejects negative weights, invalid denominators, banned slots, and disallowed `W₁` slots! -/
def foldRows10B (bp : BoxParams) : List (Nat × RatPair) → MomPolys10B → Bool × MomPolys10B
  | [], acc => (true, acc)
  | (idx, q) :: rest, acc =>
    let okR := band (isRowAllowed bp idx) (qLe (0, 1) q)
    if bnot okR then (false, acc)
    else foldRows10B bp rest (addRowContrib10B bp acc idx (qToB q))

/-- Precomputed `(L_m, U_m)` moment bounds for the 11 nontrivial `SourceMoment`s matching
`YuQ9.Base97.BernsteinUr.SourceMoment.{loBound, hiBound}`. -/
structure MomBoundsB where
  loBet : B
  hiBet : B
  loV   : B
  hiV   : B
  loB2  : B
  hiB2  : B
  loDb  : B
  hiDb  : B
  loCa  : B
  hiCa  : B
  loY4  : B
  hiY4  : B
  loY6  : B
  hiY6  : B
  loDy2 : B
  hiDy2 : B
  loDy4 : B
  hiDy4 : B
  loCy5 : B
  hiCy5 : B
  loCy3 : B
  hiCy3 : B

def computeMomBoundsB (bp : BoxParams) : MomBoundsB :=
  let bLo2 := B.sq bp.bLoB
  let bHi2 := B.sq bp.bHiB
  let vLo2 := B.sq bp.vLoB
  let vHi2 := B.sq bp.vHiB
  let vLo3 := B.powNat bp.vLoB 3
  let vHi3 := B.powNat bp.vHiB 3
  let vt := B.min bp.vHiB (B.sub B.one bp.bLoB)
  let c3 := cap3B bp
  let e3 := err3B bp
  let d2 := d2capB bp
  let d4 := d4capB bp
  let c5 := cap5B bp
  let m4lo := B.max vLo2 (B.sub (B.mul B.three vLo2) (B.scalePow2 (B.mul bHi2 bp.vHiB) 1))
  { loBet := bp.bLoB, hiBet := bp.bHiB
    loV   := bp.vLoB, hiV   := bp.vHiB
    loB2  := bLo2, hiB2 := B.add bHi2 (B.mul (B.mul (B.sq bp.rHiB) bp.bHiB) (B.sub B.one bp.bHiB))
    loDb  := bLo2, hiDb := B.add bHi2 (B.mul (B.mul bp.rHiB bp.bHiB) (B.sub B.one bp.bHiB))
    loCa  := B.mul bp.rLoB bp.vLoB
    hiCa  := B.add (B.mul bp.rHiB vt) (B.mul (B.sq bp.rHiB) (B.sub (B.sub B.one bp.bLoB) vt))
    loY4  := m4lo, hiY4 := B.mul B.three vHi2
    loY6  := B.max vLo3 (B.sub (B.mul (B.ofInt 15) vLo3) (B.mul (B.ofInt 30) (B.mul bHi2 vHi2)))
    hiY6  := B.mul (B.ofInt 15) vHi3
    loDy2 := B.zero, hiDy2 := d2
    loDy4 := B.zero, hiDy4 := d4
    loCy5 := B.neg c5, hiCy5 := c5
    loCy3 := B.max (B.neg c3) (B.sub m4lo e3)
    hiCy3 := B.min c3 (B.add (B.mul B.three vHi2) e3) }

/-- Single moment contribution `max(coeff * lo, coeff * hi)`. -/
def momTermMax (c lo hi : B) : B :=
  B.max (B.mul c lo) (B.mul c hi)

/-- Check all 11 degree-10 Bernstein slots of `mp` are strictly `< 0` on `[rLo, rHi]`. -/
def checkBern10Neg (bp : BoxParams) (mp : MomPolys10B) : Bool :=
  let mb := computeMomBoundsB bp
  let b0   := bernCoeff10B bp.rLoB bp.rHiB mp.p0
  let bBet := bernCoeff10B bp.rLoB bp.rHiB mp.pBet
  let bV   := bernCoeff10B bp.rLoB bp.rHiB mp.pV
  let bB2  := bernCoeff10B bp.rLoB bp.rHiB mp.pB2
  let bDb  := bernCoeff10B bp.rLoB bp.rHiB mp.pDb
  let bCa  := bernCoeff10B bp.rLoB bp.rHiB mp.pCa
  let bY4  := bernCoeff10B bp.rLoB bp.rHiB mp.pY4
  let bY6  := bernCoeff10B bp.rLoB bp.rHiB mp.pY6
  let bDy2 := bernCoeff10B bp.rLoB bp.rHiB mp.pDy2
  let bDy4 := bernCoeff10B bp.rLoB bp.rHiB mp.pDy4
  let bCy5 := bernCoeff10B bp.rLoB bp.rHiB mp.pCy5
  let bCy3 := bernCoeff10B bp.rLoB bp.rHiB mp.pCy3
  let slot (i : Nat) : B :=
    B.add (b0.get i)
    (B.add (momTermMax (bBet.get i) mb.loBet mb.hiBet)
    (B.add (momTermMax (bV.get i)   mb.loV   mb.hiV)
    (B.add (momTermMax (bB2.get i)  mb.loB2  mb.hiB2)
    (B.add (momTermMax (bDb.get i)  mb.loDb  mb.hiDb)
    (B.add (momTermMax (bCa.get i)  mb.loCa  mb.hiCa)
    (B.add (momTermMax (bY4.get i)  mb.loY4  mb.hiY4)
    (B.add (momTermMax (bY6.get i)  mb.loY6  mb.hiY6)
    (B.add (momTermMax (bDy2.get i) mb.loDy2 mb.hiDy2)
    (B.add (momTermMax (bDy4.get i) mb.loDy4 mb.hiDy4)
    (B.add (momTermMax (bCy5.get i) mb.loCy5 mb.hiCy5)
           (momTermMax (bCy3.get i) mb.loCy3 mb.hiCy3)))))))))))
  band (B.negPred (slot 0))
  (band (B.negPred (slot 1))
  (band (B.negPred (slot 2))
  (band (B.negPred (slot 3))
  (band (B.negPred (slot 4))
  (band (B.negPred (slot 5))
  (band (B.negPred (slot 6))
  (band (B.negPred (slot 7))
  (band (B.negPred (slot 8))
  (band (B.negPred (slot 9))
        (B.negPred (slot 10)))))))))))

/-- **Full Degree-10 Bernstein Dual Expectation Gap Checker**:
Given box `bp`, sparse equality weights `eqs : List (Nat × RatPair)`, sparse nonnegative row
weights `lam : List (Nat × RatPair)` (active rows `0..114`), and optional extra `r`-uniform cut
RHS `extraRhsB : B` (from Fourier / Lorenz / EP3 / Weven / LowBeta cuts), checks that
`E[U_{r_0}] - F_9(r) < 0` uniformly for all `r ∈ [rLo, rHi]`! -/
def evalDualExpectGap (bp : BoxParams)
    (eqs : List (Nat × RatPair)) (lam : List (Nat × RatPair))
    (extraRhsB : B := B.zero) : Bool :=
  band bp.valid
    (match foldEqs10B bp eqs (MomPolys10B.init extraRhsB) with
     | (false, _) => false
     | (true, acc1) =>
       match foldRows10B bp lam acc1 with
       | (false, _) => false
       | (true, acc2) => checkBern10Neg bp acc2)

/-- Accumulate raw `r`-uniform scalar RHS sum `∑ λ_i * evalRowRhs bp i` for simple gap check. -/
def foldSimpleRhs (bp : BoxParams) : List (Nat × RatPair) → B → Bool × B
  | [], acc => (true, acc)
  | (idx, q) :: rest, acc =>
    let okR := band (isRowAllowed bp idx) (qLe (0, 1) q)
    if bnot okR then (false, acc)
    else foldSimpleRhs bp rest (B.add acc (B.mul (qToB q) (evalRowRhs bp idx)))

/-- Accumulate `h_0` constant term from sparse `eqs`. -/
def foldSimpleEqs : List (Nat × RatPair) → B → Bool × B
  | [], acc => (true, acc)
  | (j, q) :: rest, acc =>
    let okJ := band (Nat.ble j 4) (qValid q)
    if bnot okJ then (false, acc)
    else
      let acc' := bsel (Nat.beq j 0) (B.add acc (qToB q)) acc
      foldSimpleEqs rest acc'

/-- **Simple Scalar Dual Expectation Gap Checker**:
Checks `h₀ + ∑ λ_i * evalRowRhs(i) + extraRhsB + urCorrB < F_9(rLo)` strictly (convenient
when `rLo = rHi = r0` so `urCorrB = 0`, or with an externally bounded `U_{r_0} - U_r` correction). -/
def evalDualExpectGapSimple (bp : BoxParams)
    (eqs : List (Nat × RatPair)) (lam : List (Nat × RatPair))
    (extraRhsB : B := B.zero) (urCorrB : B := B.zero) : Bool :=
  band bp.valid
    (match foldSimpleEqs eqs (B.add extraRhsB urCorrB) with
     | (false, _) => false
     | (true, acc1) =>
       match foldSimpleRhs bp lam acc1 with
       | (false, _) => false
       | (true, totalRhs) => B.lt totalRhs (f9Ball bp.rLoB))

/-- Combined non-Fourier box exclusion check (disjunction of all 5 standard box exclusions:
`w1_range`, `source_parseval`, `island_khintchine`, `refined`, `stein97`). -/
def exclAnyOK (bp : BoxParams) : Bool :=
  bor (exclW1RangeOK bp)
    (bor (exclSourceParsevalOK bp)
      (bor (exclIslandKhintchineOK bp)
        (bor (exclRefinedOK bp) (exclStein97OK bp))))

end YuQ9.Cert.Base97Eval
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# `YuQ9.Cert.Part3DEval`: Universal 3D Partition Engine (Computational Core)

Pure Lean 4 core (`Init` only — **ZERO Mathlib imports**) so that large 3D partition trees,
root grids, and slab covers replayed with `decide +kernel` run at full GMP speed.

Provides:
* Strict zero-lambda Boolean combinators (`band`, `bor`, `bsel`) via `Bool.casesOn` and
  call-by-value WHNF helpers (`withNat`, `withInt`).
* Fast zero-allocation exact `Int` comparisons (`intBle`, `intBlt`, `intBeq`), bit-shift
  (`intShiftLeft`), and binary exponentiation (`intPow`).
* Exact rationals `QInt := (n : Int, d : Nat)` with positivity check `QInt.valid` (`0 < d`),
  exact order (`qLe`, `qLt`, `qEq`), exact arithmetic (`qAdd`, `qSub`, `qMul`, `qDiv`, `qNeg`,
  `qMid`, `qNorm`).
* 3D rational boxes `Box3D`, binary axis split trees `PartTree3D`, Cartesian root grids
  `RootGrid3D` (matching `exterior_w1_mid_cover.json`, `exterior_high_rho_cover.json`, and
  `q9_cover.json.gz`), contiguous `r`-slab forests `Slab3D`, and lightweight 1D interval lists
  `Interval1Q` for sharded cover assembly.

Real-number semantics and soundness theorems live in `YuQ9.Cert.Part3D`.
-/

set_option autoImplicit false

namespace YuQ9.Cert

/-! ## Strict Combinators and Fast GMP `Int` Primitives -/

/-- Short-circuiting Boolean conjunction via `Bool.casesOn` (kernel-friendly, zero lambdas). -/
def band (x y : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) x false
    (Bool.casesOn (motive := fun _ => Bool) y false true)

/-- Short-circuiting Boolean disjunction via `Bool.casesOn`. -/
def bor (x y : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) x
    (Bool.casesOn (motive := fun _ => Bool) y false true) true

/-- Conditional `if c then t else e` via `Bool.casesOn`. -/
def bsel {α : Type} (c : Bool) (t e : α) : α :=
  Bool.casesOn (motive := fun _ => α) c e t

/-- Force call-by-value WHNF reduction of `n : Nat` before calling `k`. -/
def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

/-- Force call-by-value WHNF reduction of `z : Int` before calling `k`. -/
def withInt {α : Type} (z : Int) (k : Int → α) : α :=
  match z with
  | Int.ofNat n => withNat n fun m => k (Int.ofNat m)
  | Int.negSucc n => withNat n fun m => k (Int.negSucc m)

/-- Exact `a ≤ b` on `Int` using only kernel `Nat.ble` (zero allocation). -/
def intBle (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

/-- Exact `a < b` on `Int` using only kernel `Nat.blt` (zero allocation). -/
def intBlt (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.blt m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.blt n m

/-- Exact `a = b` on `Int` using only kernel `Nat.beq` (zero allocation). -/
def intBeq (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

/-- Exact `z * 2 ^ s` on `Int` using a single GMP `Nat.shiftLeft`. -/
def intShiftLeft (z : Int) (s : Nat) : Int :=
  match z with
  | Int.ofNat n => Int.ofNat (Nat.shiftLeft n s)
  | Int.negSucc n => Int.negSucc (Nat.sub (Nat.shiftLeft (Nat.add n 1) s) 1)

/-- Exact division of `z : Int` by `g : Nat` when `0 < g` and `g ∣ z.natAbs`. -/
def intDivExact (z : Int) (g : Nat) : Int :=
  match z with
  | Int.ofNat a => Int.ofNat (Nat.div a g)
  | Int.negSucc a =>
    let q := Nat.div (Nat.add a 1) g
    bsel (Nat.beq q 0) (Int.ofNat 0) (Int.negSucc (Nat.sub q 1))

/-- Binary exponentiation `a ^ n` on `Int` via structural recursion on `n`?
Uses fuel-free squaring on `Nat` power of `2`? For pure structural recursion without `wf`,
we use a simple tail-recursive loop over the bits of `n` bounded by `n`, or direct structural
recursion for small exponents `n ≤ 20` (typical polynomial degrees). -/
def intPowAux : Nat → Int → Int → Int
  | 0, _, acc => acc
  | Nat.succ k, a, acc => intPowAux k a (Int.mul acc a)

/-- Exact integer power `a ^ n` (structural, tail-recursive, fast for polynomial degrees). -/
def intPow (a : Int) (n : Nat) : Int :=
  intPowAux n a (Int.ofNat 1)

/-- Least common multiple on `Nat` (pure `Init`, zero when either input is `0`). -/
def natLcm (a b : Nat) : Nat :=
  bsel (Nat.beq a 0) 0 (Nat.mul (Nat.div a (Nat.gcd a b)) b)

/-! ## Exact Rationals `QInt` -/

/-- Exact rational `n / d` (valid when `0 < d`). -/
structure QInt where
  n : Int
  d : Nat
  deriving Repr, DecidableEq

namespace QInt

/-- Denominator positivity check `0 < q.d`. -/
def valid (q : QInt) : Bool := Nat.blt 0 q.d

/-- Embed an integer `z` as `z / 1`. -/
def ofInt (z : Int) : QInt := ⟨z, 1⟩

/-- Embed a natural number `k` as `k / 1`. -/
def ofNat (k : Nat) : QInt := ⟨Int.ofNat k, 1⟩

/-- Rational `0`. -/
def zero : QInt := ⟨Int.ofNat 0, 1⟩

/-- Rational `1`. -/
def one : QInt := ⟨Int.ofNat 1, 1⟩

/-- Rational `1 / 2`. -/
def half : QInt := ⟨Int.ofNat 1, 2⟩

end QInt

/-- Reduce `q : QInt` by `gcd(|n|, d)` to prevent denominator growth across recursive splits. -/
def qNorm (q : QInt) : QInt :=
  let g := Nat.gcd q.n.natAbs q.d
  bsel (Nat.beq g 0) q ⟨intDivExact q.n g, Nat.div q.d g⟩

/-- Exact order `x ≤ y` (also checks `0 < x.d` and `0 < y.d`). -/
def qLe (x y : QInt) : Bool :=
  band x.valid (band y.valid (intBle (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d))))

/-- Exact strict order `x < y` (also checks `0 < x.d` and `0 < y.d`). -/
def qLt (x y : QInt) : Bool :=
  band x.valid (band y.valid (intBlt (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d))))

/-- Exact rational equality `x = y` (also checks `0 < x.d` and `0 < y.d`). -/
def qEq (x y : QInt) : Bool :=
  band x.valid (band y.valid (intBeq (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d))))

/-- Negation `-x`. -/
def qNeg (x : QInt) : QInt := ⟨Int.neg x.n, x.d⟩

/-- Exact rational sum `x + y`. -/
def qAdd (x y : QInt) : QInt :=
  ⟨Int.add (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d)), Nat.mul x.d y.d⟩

/-- Exact rational difference `x - y`. -/
def qSub (x y : QInt) : QInt :=
  ⟨Int.sub (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d)), Nat.mul x.d y.d⟩

/-- Exact rational product `x * y`. -/
def qMul (x y : QInt) : QInt :=
  ⟨Int.mul x.n y.n, Nat.mul x.d y.d⟩

/-- Exact rational quotient `x / y` (normalized sign so denominator is `> 0` whenever `y.n ≠ 0` and `x.d > 0`). -/
def qDiv (x y : QInt) : QInt :=
  match y.n with
  | Int.ofNat 0 => ⟨Int.ofNat 0, 0⟩
  | Int.ofNat (Nat.succ k) => ⟨Int.mul x.n (Int.ofNat y.d), Nat.mul x.d (Nat.succ k)⟩
  | Int.negSucc k => ⟨Int.neg (Int.mul x.n (Int.ofNat y.d)), Nat.mul x.d (Nat.add k 1)⟩

/-- Exact midpoint `(x + y) / 2` (reduced by `qNorm`). -/
def qMid (x y : QInt) : QInt :=
  qNorm ⟨Int.add (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d)),
    Nat.mul 2 (Nat.mul x.d y.d)⟩

/-- Normalized sum / difference / product / quotient (for repeated geometric splits). -/
def qAddN (x y : QInt) : QInt := qNorm (qAdd x y)
def qSubN (x y : QInt) : QInt := qNorm (qSub x y)
def qMulN (x y : QInt) : QInt := qNorm (qMul x y)
def qDivN (x y : QInt) : QInt := qNorm (qDiv x y)

/-! ## 3D Boxes and Binary Split Trees -/

/-- Exact rational 3D box `[rLo, rHi] × [bLo, bHi] × [vLo, vHi]`. -/
structure Box3D where
  rLo : QInt
  rHi : QInt
  bLo : QInt
  bHi : QInt
  vLo : QInt
  vHi : QInt
  deriving Repr, DecidableEq

/-- Check that all 6 endpoints have positive denominators and `lo ≤ hi` on every axis. -/
def boxValid (b : Box3D) : Bool :=
  band (qLe b.rLo b.rHi) (band (qLe b.bLo b.bHi) (qLe b.vLo b.vHi))

/-- Axis of a binary split on a 3D box. -/
inductive SplitAxis
  | axisR
  | axisB
  | axisV
  deriving Repr, DecidableEq

/-- Recursive binary split tree over a 3D box with leaf payload `α`. -/
inductive PartTree3D (α : Type)
  | leaf (payload : α)
  | split (axis : SplitAxis) (mid : QInt) (lo hi : PartTree3D α)
  deriving Repr

/-- Lower half of `box` when splitting along `axis` at `mid`. -/
def splitBoxLo (axis : SplitAxis) (mid : QInt) (box : Box3D) : Box3D :=
  match axis with
  | .axisR => ⟨box.rLo, mid, box.bLo, box.bHi, box.vLo, box.vHi⟩
  | .axisB => ⟨box.rLo, box.rHi, box.bLo, mid, box.vLo, box.vHi⟩
  | .axisV => ⟨box.rLo, box.rHi, box.bLo, box.bHi, box.vLo, mid⟩

/-- Upper half of `box` when splitting along `axis` at `mid`. -/
def splitBoxHi (axis : SplitAxis) (mid : QInt) (box : Box3D) : Box3D :=
  match axis with
  | .axisR => ⟨mid, box.rHi, box.bLo, box.bHi, box.vLo, box.vHi⟩
  | .axisB => ⟨box.rLo, box.rHi, mid, box.bHi, box.vLo, box.vHi⟩
  | .axisV => ⟨box.rLo, box.rHi, box.bLo, box.bHi, mid, box.vHi⟩

/-- Check that `mid` lies in `[lo, hi]` along `axis` (and has positive denominator). -/
def splitMidInBox (axis : SplitAxis) (mid : QInt) (box : Box3D) : Bool :=
  match axis with
  | .axisR => band (qLe box.rLo mid) (qLe mid box.rHi)
  | .axisB => band (qLe box.bLo mid) (qLe mid box.bHi)
  | .axisV => band (qLe box.vLo mid) (qLe mid box.vHi)

/-- Pure-`Init` structural checker for a binary 3D split tree.
Checks `splitMidInBox` at every internal split node and `leafOK` at every leaf. -/
def checkTree3D {α : Type} (leafOK : Box3D → α → Bool) : Box3D → PartTree3D α → Bool
  | box, .leaf payload => leafOK box payload
  | box, .split axis mid lo hi =>
    band (splitMidInBox axis mid box)
      (band (checkTree3D leafOK (splitBoxLo axis mid box) lo)
            (checkTree3D leafOK (splitBoxHi axis mid box) hi))

/-- Count leaves of a `PartTree3D` (utility for diagnostics/statistics). -/
def PartTree3D.leafCount {α : Type} : PartTree3D α → Nat
  | .leaf _ => 1
  | .split _ _ lo hi => Nat.add lo.leafCount hi.leafCount

/-! ## Root Grids, Contiguous Slab Forests, and Sharded Cover Checks -/

/-- A single root cell with explicit box and split tree. -/
structure RootCell3D (α : Type) where
  box : Box3D
  tree : PartTree3D α
  deriving Repr

/-- A 3D Cartesian grid of root cells specified by `R`-, `B`-, and `V`-breakpoint lists
`rPart`, `bPart`, `vPart` (each of length `≥ 2`), together with `(len rPart - 1) * (len bPart - 1) * (len vPart - 1)`
split trees in row-major `(R, B, V)` order (`R` outermost, `V` innermost).
Matches `exterior_w1_mid_cover.json`, `exterior_high_rho_cover.json`, and every slab of `q9_cover.json.gz`. -/
structure RootGrid3D (α : Type) where
  rPart : List QInt
  bPart : List QInt
  vPart : List QInt
  trees : List (PartTree3D α)
  deriving Repr

/-- Last element of a non-empty list of `QInt` (or `QInt.zero` if empty). -/
def lastQ : List QInt → QInt
  | [] => QInt.zero
  | [x] => x
  | _ :: xs => lastQ xs

/-- Check that a breakpoint list `ps` has length `≥ 2` and covers `[lo, hi]` (`p_0 ≤ lo` and `hi ≤ p_last`). -/
def checkPartEndpoints (lo hi : QInt) : List QInt → Bool
  | p0 :: p1 :: rest => band (qLe p0 lo) (qLe hi (lastQ (p1 :: rest)))
  | _ => false

/-- Linear lockstep checker over the `V`-breakpoints, consuming one tree per `V`-interval. -/
def checkGridV {α : Type} (leafOK : Box3D → α → Bool) (rLo rHi bLo bHi : QInt) :
    List QInt → List (PartTree3D α) → Option (List (PartTree3D α))
  | [_], ts => some ts
  | vLo :: vHi :: vs, t :: ts =>
    bsel (band (qLe vLo vHi) (checkTree3D leafOK ⟨rLo, rHi, bLo, bHi, vLo, vHi⟩ t))
      (checkGridV leafOK rLo rHi bLo bHi (vHi :: vs) ts)
      none
  | _, _ => none

/-- Linear lockstep checker over the `B`-breakpoints. -/
def checkGridB {α : Type} (leafOK : Box3D → α → Bool) (rLo rHi : QInt) (vPart : List QInt) :
    List QInt → List (PartTree3D α) → Option (List (PartTree3D α))
  | [_], ts => some ts
  | bLo :: bHi :: bs, ts =>
    bsel (qLe bLo bHi)
      (match checkGridV leafOK rLo rHi bLo bHi vPart ts with
       | some ts' => checkGridB leafOK rLo rHi vPart (bHi :: bs) ts'
       | none => none)
      none
  | _, _ => none

/-- Linear lockstep checker over the `R`-breakpoints. -/
def checkGridR {α : Type} (leafOK : Box3D → α → Bool) (bPart vPart : List QInt) :
    List QInt → List (PartTree3D α) → Option (List (PartTree3D α))
  | [_], ts => some ts
  | rLo :: rHi :: rs, ts =>
    bsel (qLe rLo rHi)
      (match checkGridB leafOK rLo rHi vPart bPart ts with
       | some ts' => checkGridR leafOK bPart vPart (rHi :: rs) ts'
       | none => none)
      none
  | _, _ => none

/-- Pure-`Init` checker for a Cartesian `RootGrid3D`:
verifies that `rPart`, `bPart`, `vPart` each cover the respective axis of `box`, every consecutive
breakpoint pair is nondecreasing, every grid cell's `PartTree3D` passes `checkTree3D leafOK`,
and `grid.trees` has the exact expected length (zero leftover trees). -/
def checkRootGrid3D {α : Type} (leafOK : Box3D → α → Bool) (box : Box3D) (grid : RootGrid3D α) : Bool :=
  band (checkPartEndpoints box.rLo box.rHi grid.rPart)
    (band (checkPartEndpoints box.bLo box.bHi grid.bPart)
      (band (checkPartEndpoints box.vLo box.vHi grid.vPart)
        (match checkGridR leafOK grid.bPart grid.vPart grid.rPart grid.trees with
         | some [] => true
         | _ => false)))

/-- A single `r`-slab covering `[rLo, rHi] × [bLo, bHi] × [vLo, vHi]` via a `RootGrid3D`. -/
structure Slab3D (α : Type) where
  rLo : QInt
  rHi : QInt
  grid : RootGrid3D α
  deriving Repr

/-- Helper checking that a list of slabs starts at or before `cur`, chains contiguously
(`s.rLo ≤ cur`, advancing `cur := s.rHi`), ends at or past `rEnd`, and certifies every slab grid. -/
def checkSlabChain {α : Type} (leafOK : Box3D → α → Bool) (bLo bHi vLo vHi : QInt) :
    QInt → QInt → List (Slab3D α) → Bool
  | cur, rEnd, [] => qLe rEnd cur
  | cur, rEnd, s :: rest =>
    band (qLe s.rLo cur)
      (band (qLe s.rLo s.rHi)
        (band (checkRootGrid3D leafOK ⟨s.rLo, s.rHi, bLo, bHi, vLo, vHi⟩ s.grid)
          (checkSlabChain leafOK bLo bHi vLo vHi s.rHi rEnd rest)))

/-- Pure-`Init` checker for a contiguous `r`-slab forest covering `domain : Box3D`. -/
def checkSlabCover3D {α : Type} (leafOK : Box3D → α → Bool) (domain : Box3D)
    (slabs : List (Slab3D α)) : Bool :=
  match slabs with
  | [] => false
  | s :: rest =>
    band (qLe s.rLo domain.rLo)
      (band (qLe s.rLo s.rHi)
        (band (checkRootGrid3D leafOK ⟨s.rLo, s.rHi, domain.bLo, domain.bHi, domain.vLo, domain.vHi⟩ s.grid)
          (checkSlabChain leafOK domain.bLo domain.bHi domain.vLo domain.vHi s.rHi domain.rHi rest)))

/-- Lightweight 1D rational interval `[lo, hi]` for sharded cover assembly. -/
structure Interval1Q where
  lo : QInt
  hi : QInt
  deriving Repr, DecidableEq

/-- Helper checking a contiguous chain of 1D intervals from `cur` to `hiEnd`. -/
def checkIntervals1DChain : QInt → QInt → List Interval1Q → Bool
  | cur, hiEnd, [] => qLe hiEnd cur
  | cur, hiEnd, iv :: rest =>
    band (qLe iv.lo cur) (band (qLe iv.lo iv.hi) (checkIntervals1DChain iv.hi hiEnd rest))

/-- Pure-`Init` checker that a non-empty list of 1D intervals covers `[loStart, hiEnd]` with zero gaps.
Used by `slabCover3D_sharded` so a master assembly file verifies contiguity of `S` independent
shards in milliseconds with zero re-evaluation of leaf payloads. -/
def checkIntervals1D (loStart hiEnd : QInt) : List Interval1Q → Bool
  | [] => false
  | iv :: rest =>
    band (qLe iv.lo loStart) (band (qLe iv.lo iv.hi) (checkIntervals1DChain iv.hi hiEnd rest))

end YuQ9.Cert
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.KronSOS`: Pure-`Init` GMP `LDL^T`, Kronecker Packing, Barycentric Bernstein & Putinar SOS Engine

Pure Lean 4 core (`Init` + `YuQ9.Cert.Part3DEval` only — **ZERO Mathlib imports**) so that all
exact polynomial-identity, matrix-PSD, barycentric triangle/prism Bernstein, and Putinar SOS
certificates compile and execute under `decide +kernel` at full GMP speed.

Four core capabilities (proved sound over `ℝ` in `YuQ9.Cert.KronSOSPolySound` and
`YuQ9.Cert.KronSOSSound`):
1. **Exact Integer `LDL^T` Positive-Semidefiniteness (`checkLDLt`, `checkLDLtLower`):**
   verifies `sQ * Q = L * diag(ds) * L^T` with `0 < sQ` and `∀ d ∈ ds, 0 ≤ d`.
2. **Exact Multivariate Polynomial Identity & Nonnegativity via Single-GMP-Integer Kronecker
   Packing (`checkPolyEqKron`, `checkNonnegKron`, `checkPosKron` + `*Auto` variants):**
   packs arbitrary `k`-variable integer polynomial expressions (`k = 1, 2, 3, 4, ...`) at
   `x_i = 2^{B · stride_i}` using O(1) GMP bit-shifts for sparse terms, checking equality in a
   single integer comparison and all-coefficients-nonneg in a single `Nat.land` bitmask op.
3. **Barycentric Affine Triangle & Prism Bernstein Positivity + Triangle-by-Line Splitting
   (`checkTriBernstein`, `checkPrismNonneg`, `checkPrismBernstein`, `checkTriTree`):**
   uses exact homogeneity dehomogenization (`w = 1`, `s = 1`) to reduce triangles to 2 Kronecker
   variables and prisms `T × [yLo, yHi]` / `T × [0, ∞)` to 3 Kronecker variables (zero loss of
   exactness on boundary edges/corners!), plus exact 2/3-triangle line-cutting and 2/4-way
   subdivision trees.
4. **Putinar / Preordering SOS Positivity (`checkPutinarSOS`, `checkPutinarFactoredSOS`):**
   combines `checkLDLt` + `checkPolyEqKron` (or direct factored weighted squares + `checkPolyEqKron`)
   to certify `d0 * P(x) = ∑_t (∏_{j ∈ idxs_t} g_j(x)) * σ_t(x)` on any semialgebraic set
   `K = {x : ∀ j, g_j(x) ≥ 0}`.
-/

set_option autoImplicit false

namespace YuQ9.Cert

/-! ## Part (a): Exact Integer `LDL^T` Positive-Semidefiniteness -/

/-- Check that every integer in a list is nonnegative (`≥ 0`). -/
def allNonneg : List Int → Bool
  | [] => true
  | d :: ds => band (intBle (Int.ofNat 0) d) (allNonneg ds)

/-- Tail-recursive weighted dot product `acc + ∑_k d_k * a_k * b_k`. -/
def weightedDotAux : List Int → List Int → List Int → Int → Int
  | d :: ds, a :: as, b :: bs, acc =>
    weightedDotAux ds as bs (Int.add acc (Int.mul d (Int.mul a b)))
  | _, _, _, acc => acc

/-- Weighted dot product `∑_k d_k * a_k * b_k`. -/
def weightedDot (ds a b : List Int) : Int :=
  weightedDotAux ds a b (Int.ofNat 0)

/-- Check one full row `qRow` of `sQ * Q` against `weightedDot ds lRow l2` for every `l2 ∈ Lall`. -/
def checkLDLtRow (sQ : Int) (ds lRow : List Int) : List Int → List (List Int) → Bool
  | [], [] => true
  | q :: qs, l2 :: ls =>
    band (intBeq (Int.mul sQ q) (weightedDot ds lRow l2))
      (checkLDLtRow sQ ds lRow qs ls)
  | _, _ => false

/-- Check all rows of `sQ * Q = L * diag(ds) * L^T` in lockstep (also enforces `Q` is `m × m`). -/
def checkLDLtRows (sQ : Int) (ds : List Int) (Lall : List (List Int)) :
    List (List Int) → List (List Int) → Bool
  | [], [] => true
  | qRow :: qRows, lRow :: lRows =>
    band (checkLDLtRow sQ ds lRow qRow Lall)
      (checkLDLtRows sQ ds Lall qRows lRows)
  | _, _ => false

/-- **Exact Integer `LDL^T` Positive-Semidefiniteness Checker (`checkLDLt`):**
given positive scale `sQ > 0`, `m × m` integer matrix `Q`, `m`-row factor matrix `L`
(lower-triangular rows `[L_{i,0}, ..., L_{i,i}]` or full `m × r` rows), and nonnegative weights
`ds` (`∀ d ∈ ds, 0 ≤ d`), verifies `sQ * Q = L * diag(ds) * L^T` (which simultaneously proves
symmetry and positive semidefiniteness of `Q`). -/
def checkLDLt (sQ : Nat) (Q L : List (List Int)) (ds : List Int) : Bool :=
  band (Nat.blt 0 sQ)
    (band (allNonneg ds)
      (checkLDLtRows (Int.ofNat sQ) ds L Q L))

/-- Lower-triangular row checker: checks the first `cnt` entries `q_0, ..., q_{cnt-1}` of row `i`
against `L[0], ..., L[cnt-1]`. -/
def checkLDLtLowerRow (sQ : Int) (ds lRow : List Int) : Nat → List Int → List (List Int) → Bool
  | 0, [], _ => true
  | Nat.succ k, q :: qs, l2 :: ls =>
    band (intBeq (Int.mul sQ q) (weightedDot ds lRow l2))
      (checkLDLtLowerRow sQ ds lRow k qs ls)
  | _, _, _ => false

/-- Lower-triangular matrix checker (row `idx` of `QLower` has length `idx + 1`). -/
def checkLDLtLowerRows (sQ : Int) (ds : List Int) (Lall : List (List Int)) :
    Nat → List (List Int) → List (List Int) → Bool
  | _, [], [] => true
  | idx, qRow :: qRows, lRow :: lRows =>
    band (checkLDLtLowerRow sQ ds lRow (Nat.add idx 1) qRow Lall)
      (checkLDLtLowerRows sQ ds Lall (Nat.add idx 1) qRows lRows)
  | _, _, _ => false

/-- **Lower-Triangular `LDL^T` Checker (`checkLDLtLower`, 2× fewer dot products):**
verifies `sQ * QLower[i][j] = ∑_k ds[k] * L[i][k] * L[j][k]` for all `0 ≤ j ≤ i < m`. -/
def checkLDLtLower (sQ : Nat) (QLower L : List (List Int)) (ds : List Int) : Bool :=
  band (Nat.blt 0 sQ)
    (band (allNonneg ds)
      (checkLDLtLowerRows (Int.ofNat sQ) ds L 0 QLower L))

/-! ## Part (b): Multivariate Polynomial Expressions & Single-GMP-Integer Kronecker Packing -/

/-- Multivariate integer polynomial expression AST supporting arbitrary `k` variables and
fast sparse monomial tables. -/
inductive PolyExpr
  | const (c : Int)
  | var (idx : Nat)
  | neg (e : PolyExpr)
  | add (e1 e2 : PolyExpr)
  | sub (e1 e2 : PolyExpr)
  | mul (e1 e2 : PolyExpr)
  | pow (e : PolyExpr) (n : Nat)
  | sparse (terms : List (Int × List Nat))
  deriving Repr

/-- Check that every term in a sparse polynomial has exponent list length `≤ k`. -/
def sparseInRange (k : Nat) : List (Int × List Nat) → Bool
  | [] => true
  | (_, exps) :: ts => band (Nat.ble exps.length k) (sparseInRange k ts)

/-- Check that all variable indices in `e` are `< k` (and sparse exponent lists have length `≤ k`). -/
def varsInRange (k : Nat) : PolyExpr → Bool
  | .const _ => true
  | .var idx => Nat.blt idx k
  | .neg e => varsInRange k e
  | .add e1 e2 => band (varsInRange k e1) (varsInRange k e2)
  | .sub e1 e2 => band (varsInRange k e1) (varsInRange k e2)
  | .mul e1 e2 => band (varsInRange k e1) (varsInRange k e2)
  | .pow e _ => varsInRange k e
  | .sparse ts => sparseInRange k ts

/-- Vector of `k` zeros. -/
def zerosN : Nat → List Nat
  | 0 => []
  | Nat.succ k => 0 :: zerosN k

/-- Unit vector of length `k` with `1` at position `idx` and `0` elsewhere. -/
def unitDeg : Nat → Nat → List Nat
  | 0, _ => []
  | Nat.succ k, 0 => 1 :: zerosN k
  | Nat.succ k, Nat.succ i => 0 :: unitDeg k i

/-- Pointwise `max` of two degree vectors. -/
def vecMax : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Nat.max x y :: vecMax xs ys

/-- Pointwise `+` of two degree vectors. -/
def vecAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Nat.add x y :: vecAdd xs ys

/-- Pointwise scaling `n * v` of a degree vector. -/
def vecScale (n : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => Nat.mul n x :: vecScale n xs

/-- Pad/truncate an exponent list to exact length `k` (padding with `0`). -/
def padExps : Nat → List Nat → List Nat
  | 0, _ => []
  | Nat.succ k, [] => 0 :: padExps k []
  | Nat.succ k, e :: es => e :: padExps k es

/-- Partial degree bounds for a sparse monomial list (exact length `k`). -/
def sparseDegBounds (k : Nat) : List (Int × List Nat) → List Nat → List Nat
  | [], acc => acc
  | (_, exps) :: ts, acc => sparseDegBounds k ts (vecMax acc (padExps k exps))

/-- Syntactic partial degree bounds `[d_0, ..., d_{k-1}]` for `e : PolyExpr` (always length `k`). -/
def degBounds (k : Nat) : PolyExpr → List Nat
  | .const _ => zerosN k
  | .var idx => unitDeg k idx
  | .neg e => degBounds k e
  | .add e1 e2 => vecMax (degBounds k e1) (degBounds k e2)
  | .sub e1 e2 => vecMax (degBounds k e1) (degBounds k e2)
  | .mul e1 e2 => vecAdd (degBounds k e1) (degBounds k e2)
  | .pow e n => vecScale n (degBounds k e)
  | .sparse ts => sparseDegBounds k ts (zerosN k)

/-- Compute Kronecker strides `[1, d_0 + 1, (d_0 + 1)(d_1 + 1), ...]` from partial degree bounds. -/
def mkStridesAux (stride : Nat) : List Nat → List Nat
  | [] => []
  | d :: ds => stride :: mkStridesAux (Nat.mul stride (Nat.add d 1)) ds

def mkStrides (dims : List Nat) : List Nat :=
  mkStridesAux 1 dims

/-- Total number of Kronecker slots `∏ (d_i + 1)`. -/
def prodDims : List Nat → Nat
  | [] => 1
  | d :: ds => Nat.mul (Nat.add d 1) (prodDims ds)

/-- Dot product `∑ e_i * stride_i` computing the slot index of a monomial. -/
def dotSlot : List Nat → List Nat → Nat
  | e :: es, s :: ss => Nat.add (Nat.mul e s) (dotSlot es ss)
  | _, _ => 0

/-- `L_1`-norm majorant accumulator for sparse monomial tables. -/
def sparseMajAux : List (Int × List Nat) → Nat → Nat
  | [], acc => acc
  | (c, _) :: ts, acc => sparseMajAux ts (Nat.add acc c.natAbs)

/-- Exact `L_1`-norm upper bound (`maj`) on every coefficient of `e`. -/
def evalMaj : PolyExpr → Nat
  | .const c => c.natAbs
  | .var _ => 1
  | .neg e => evalMaj e
  | .add e1 e2 => Nat.add (evalMaj e1) (evalMaj e2)
  | .sub e1 e2 => Nat.add (evalMaj e1) (evalMaj e2)
  | .mul e1 e2 => Nat.mul (evalMaj e1) (evalMaj e2)
  | .pow e n => Nat.pow (evalMaj e) n
  | .sparse ts => sparseMajAux ts 0

/-- Fast integer power with specialized `0, 1, 2` fast paths (for SOS squares `q^2`). -/
def intPowFast (a : Int) : Nat → Int
  | 0 => Int.ofNat 1
  | 1 => a
  | 2 => Int.mul a a
  | Nat.succ (Nat.succ k) => intPowAux (Nat.succ k) a a

/-- Lookup `idx`-th element of `List Nat` with default `0` (pure structural recursion). -/
def getNatD : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, Nat.succ i => getNatD xs i

/-- Tail-recursive Kronecker evaluation of a sparse polynomial using O(1) GMP bit-shifts. -/
def evalSparseKronAux (B : Nat) (strides : List Nat) : List (Int × List Nat) → Int → Int
  | [], acc => acc
  | (c, exps) :: ts, acc =>
    evalSparseKronAux B strides ts
      (Int.add acc (intShiftLeft c (Nat.mul B (dotSlot exps strides))))

/-- **Kronecker Packed Evaluator (`evalKronInt`):**
evaluates `e : PolyExpr` at `x_i = 2^{B · strides[i]}` using GMP bit-shifts for variables and
sparse monomials and GMP `Int.mul` for composite products. -/
def evalKronInt (B : Nat) (strides : List Nat) : PolyExpr → Int
  | .const c => c
  | .var idx => Int.ofNat (Nat.shiftLeft 1 (Nat.mul B (getNatD strides idx)))
  | .neg e => Int.neg (evalKronInt B strides e)
  | .add e1 e2 => Int.add (evalKronInt B strides e1) (evalKronInt B strides e2)
  | .sub e1 e2 => Int.sub (evalKronInt B strides e1) (evalKronInt B strides e2)
  | .mul e1 e2 => Int.mul (evalKronInt B strides e1) (evalKronInt B strides e2)
  | .pow e n => intPowFast (evalKronInt B strides e) n
  | .sparse ts => evalSparseKronAux B strides ts (Int.ofNat 0)

/-- All-ones base-`2^B` mask `ONE = ∑_{j < K} 2^{B j} = (2^{B K} - 1) / (2^B - 1)`. -/
def onesMask (B K : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul B K)) 1) (Nat.sub (Nat.shiftLeft 1 B) 1)

/-- Top-bit mask `TOP = ONE * 2^{B - 1}` testing bit `B - 1` of every base-`2^B` digit below `K`. -/
def topMask (B K : Nat) : Nat :=
  Nat.shiftLeft (onesMask B K) (Nat.sub B 1)

/-- Automatic slot bit-width heuristic for equality (`2 * maj < 2^B`). -/
def autoBitsEq (maj : Nat) : Nat :=
  Nat.add (Nat.log2 (Nat.mul 2 maj)) 2

/-- Automatic slot bit-width heuristic for sign/nonneg (`4 * maj < 2^B`, `1 ≤ B`). -/
def autoBitsSign (maj : Nat) : Nat :=
  Nat.add (Nat.log2 (Nat.mul 4 maj)) 2

/-- **Exact Multivariate Polynomial Identity Checker via Single-GMP-Integer Kronecker Packing
(`checkPolyEqKron`):**
checks `2 * (maj p + maj q) < 2^B` and `evalKronInt B strides p = evalKronInt B strides q`.
Soundness (`checkPolyEqKron_sound`): proves `p` and `q` are identical as formal polynomials in
`ℤ[X_0, ..., X_{k-1}]`, hence `∀ x : Fin k → ℝ, evalReal k p x = evalReal k q x`. -/
def checkPolyEqKron (k B : Nat) (p q : PolyExpr) : Bool :=
  band (varsInRange k p)
    (band (varsInRange k q)
      (let dims := vecMax (degBounds k p) (degBounds k q)
       let strides := mkStrides dims
       let maj := Nat.add (evalMaj p) (evalMaj q)
       band (Nat.blt (Nat.mul 2 maj) (Nat.shiftLeft 1 B))
         (intBeq (evalKronInt B strides p) (evalKronInt B strides q))))

/-- Automatic-`B` polynomial identity checker. -/
def checkPolyEqKronAuto (k : Nat) (p q : PolyExpr) : Bool :=
  let B := autoBitsEq (Nat.add (evalMaj p) (evalMaj q))
  checkPolyEqKron k B p q

/-- **Kronecker All-Coefficients-Nonneg Checker (`checkNonnegKron`):**
checks `1 ≤ B`, `4 * maj < 2^B`, `Z ≥ 0`, and `Nat.land Z.toNat TOP = 0` in ONE GMP bitmask op.
Soundness (`checkNonnegKron_sound`): proves EVERY coefficient `c_α ≥ 0` in `ℤ[X_0, ..., X_{k-1}]`,
hence `∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ evalReal k e x`. -/
def checkNonnegKron (k B : Nat) (e : PolyExpr) : Bool :=
  band (varsInRange k e)
    (band (Nat.ble 1 B)
      (let dims := degBounds k e
       let strides := mkStrides dims
       let totalSlots := prodDims dims
       let maj := evalMaj e
       band (Nat.blt (Nat.mul 4 maj) (Nat.shiftLeft 1 B))
         (match evalKronInt B strides e with
          | Int.ofNat z => Nat.beq (Nat.land z (topMask B totalSlots)) 0
          | Int.negSucc _ => false)))

/-- Automatic-`B` all-coefficients-nonneg checker. -/
def checkNonnegKronAuto (k : Nat) (e : PolyExpr) : Bool :=
  let B := autoBitsSign (evalMaj e)
  checkNonnegKron k B e

/-- **Kronecker All-Coefficients-Strictly-Positive Checker (`checkPosKron`):**
checks `Z - ONE ≥ 0` and `Nat.land (Z - ONE).toNat TOP = 0`, proving every slot coefficient `c_α ≥ 1`
for all multi-indices `α ≤ degBounds k e`. -/
def checkPosKron (k B : Nat) (e : PolyExpr) : Bool :=
  band (varsInRange k e)
    (band (Nat.ble 1 B)
      (let dims := degBounds k e
       let strides := mkStrides dims
       let totalSlots := prodDims dims
       let maj := evalMaj e
       let one := onesMask B totalSlots
       band (Nat.blt (Nat.mul 4 maj) (Nat.shiftLeft 1 B))
         (match Int.sub (evalKronInt B strides e) (Int.ofNat one) with
          | Int.ofNat z => Nat.beq (Nat.land z (topMask B totalSlots)) 0
          | Int.negSucc _ => false)))

/-- Automatic-`B` all-coefficients-strictly-positive checker. -/
def checkPosKronAuto (k : Nat) (e : PolyExpr) : Bool :=
  let B := autoBitsSign (evalMaj e)
  checkPosKron k B e

/-! ## Part (c): Barycentric Affine Triangle & Prism Bernstein + Triangle-by-Line Splitting -/

/-- Exact rational 2D point `(a, b)`. -/
structure Pt2Q where
  a : QInt
  b : QInt
  deriving Repr, DecidableEq

/-- Exact rational 2D triangle `conv(v0, v1, v2)`. -/
structure Tri2Q where
  v0 : Pt2Q
  v1 : Pt2Q
  v2 : Pt2Q
  deriving Repr, DecidableEq

/-- Exact rational affine line `ca * a + cb * b + c0 = 0`. -/
structure Line2Q where
  ca : QInt
  cb : QInt
  c0 : QInt
  deriving Repr, DecidableEq

/-- Fundamental domain triangle `{(a, b) : |a| + b ≤ 1, b ≥ 0}` with vertices `(-1, 0), (1, 0), (0, 1)`. -/
def fundTri : Tri2Q :=
  ⟨⟨⟨Int.negSucc 0, 1⟩, ⟨Int.ofNat 0, 1⟩⟩,
   ⟨⟨Int.ofNat 1, 1⟩, ⟨Int.ofNat 0, 1⟩⟩,
   ⟨⟨Int.ofNat 0, 1⟩, ⟨Int.ofNat 1, 1⟩⟩⟩

def ptValid (p : Pt2Q) : Bool := band p.a.valid p.b.valid
def triValid (T : Tri2Q) : Bool := band (ptValid T.v0) (band (ptValid T.v1) (ptValid T.v2))
def lineValid (L : Line2Q) : Bool := band L.ca.valid (band L.cb.valid L.c0.valid)

/-- Evaluate affine functional `L(p) = ca * p.a + cb * p.b + c0`. -/
def lineEvalQ (L : Line2Q) (p : Pt2Q) : QInt :=
  qAdd (qAdd (qMul L.ca p.a) (qMul L.cb p.b)) L.c0

/-- Check `L(a, b) ≥ 0` on all of triangle `T` by verifying `L(v_i) ≥ 0` at all 3 vertices. -/
def checkTriLineSignGe (L : Line2Q) (T : Tri2Q) : Bool :=
  band (lineValid L)
    (band (triValid T)
      (band (qLe QInt.zero (lineEvalQ L T.v0))
        (band (qLe QInt.zero (lineEvalQ L T.v1))
              (qLe QInt.zero (lineEvalQ L T.v2)))))

/-- Check `L(a, b) ≤ 0` on all of triangle `T` by verifying `L(v_i) ≤ 0` at all 3 vertices. -/
def checkTriLineSignLe (L : Line2Q) (T : Tri2Q) : Bool :=
  band (lineValid L)
    (band (triValid T)
      (band (qLe (lineEvalQ L T.v0) QInt.zero)
        (band (qLe (lineEvalQ L T.v1) QInt.zero)
              (qLe (lineEvalQ L T.v2) QInt.zero))))

/-- Common positive denominator `M` of the 6 vertex coordinates of `T`. -/
def triDenom (T : Tri2Q) : Nat :=
  natLcm (natLcm T.v0.a.d T.v0.b.d)
    (natLcm (natLcm T.v1.a.d T.v1.b.d) (natLcm T.v2.a.d T.v2.b.d))

/-- Integer numerator `M * q` when `q.d ∣ M`. -/
def scaleCoord (M : Nat) (q : QInt) : Int :=
  Int.mul q.n (Int.ofNat (Nat.div M q.d))

/-- Align two homogeneous expressions of degrees `d1, d2` using scale factor `S` (degree 1). -/
def alignHomog (S : PolyExpr) (d1 : Nat) (h1 : PolyExpr) (d2 : Nat) (h2 : PolyExpr)
    (comb : PolyExpr → PolyExpr → PolyExpr) : Nat × PolyExpr :=
  bsel (Nat.ble d1 d2)
    (bsel (Nat.beq d1 d2) (d1, comb h1 h2)
      (d2, comb (.mul h1 (.pow S (Nat.sub d2 d1))) h2))
    (d1, comb h1 (.mul h2 (.pow S (Nat.sub d1 d2))))

/-- Max `(a, b)` total degree `e_0 + e_1` across a sparse monomial list. -/
def sparseMaxDegAB : List (Int × List Nat) → Nat → Nat
  | [], acc => acc
  | (_, exps) :: ts, acc =>
    sparseMaxDegAB ts (Nat.max acc (Nat.add (getNatD exps 0) (getNatD exps 1)))

/-- Homogenize a sparse 2-var `(a, b)` polynomial to exact degree `D` using `Ua, Ub, S`. -/
def homogSparseTri (Ua Ub S : PolyExpr) (D : Nat) : List (Int × List Nat) → PolyExpr
  | [] => .const (Int.ofNat 0)
  | (c, exps) :: ts =>
    let ea := getNatD exps 0
    let eb := getNatD exps 1
    let rem := Nat.sub D (Nat.add ea eb)
    let term := .mul (.const c) (.mul (.pow Ua ea) (.mul (.pow Ub eb) (.pow S rem)))
    match ts with
    | [] => term
    | _ => .add term (homogSparseTri Ua Ub S D ts)

/-- Homogenize a 2-var `(a, b)` `PolyExpr` into `(deg, H(u, v))` (dehomogenized at `w = 1`). -/
def homogTriAux (Ua Ub S : PolyExpr) : PolyExpr → Nat × PolyExpr
  | .const c => (0, .const c)
  | .var 0 => (1, Ua)
  | .var 1 => (1, Ub)
  | .var _ => (0, .const (Int.ofNat 0))
  | .neg e =>
    let p := homogTriAux Ua Ub S e
    (p.1, .neg p.2)
  | .add e1 e2 =>
    let p1 := homogTriAux Ua Ub S e1
    let p2 := homogTriAux Ua Ub S e2
    alignHomog S p1.1 p1.2 p2.1 p2.2 PolyExpr.add
  | .sub e1 e2 =>
    let p1 := homogTriAux Ua Ub S e1
    let p2 := homogTriAux Ua Ub S e2
    alignHomog S p1.1 p1.2 p2.1 p2.2 PolyExpr.sub
  | .mul e1 e2 =>
    let p1 := homogTriAux Ua Ub S e1
    let p2 := homogTriAux Ua Ub S e2
    (Nat.add p1.1 p2.1, .mul p1.2 p2.2)
  | .pow e n =>
    let p := homogTriAux Ua Ub S e
    (Nat.mul p.1 n, .pow p.2 n)
  | .sparse ts =>
    let D := sparseMaxDegAB ts 0
    (D, homogSparseTri Ua Ub S D ts)

/-- Build the degree-`(D + elev)` barycentric Bernstein polynomial `H(u, v)` (at `w = 1`)
for `e(a, b)` on triangle `T`. -/
def homogTriExpr (T : Tri2Q) (elev : Nat) (e : PolyExpr) : PolyExpr :=
  let M := triDenom T
  let Ua := PolyExpr.sparse [(scaleCoord M T.v0.a, [1, 0]), (scaleCoord M T.v1.a, [0, 1]), (scaleCoord M T.v2.a, [0, 0])]
  let Ub := PolyExpr.sparse [(scaleCoord M T.v0.b, [1, 0]), (scaleCoord M T.v1.b, [0, 1]), (scaleCoord M T.v2.b, [0, 0])]
  let S  := PolyExpr.sparse [(Int.ofNat M, [1, 0]), (Int.ofNat M, [0, 1]), (Int.ofNat M, [0, 0])]
  let H  := (homogTriAux Ua Ub S e).2
  match elev with
  | 0 => H
  | _ =>
    let S1 := PolyExpr.sparse [(Int.ofNat 1, [1, 0]), (Int.ofNat 1, [0, 1]), (Int.ofNat 1, [0, 0])]
    .mul H (.pow S1 elev)

/-- **Barycentric Affine Triangle Bernstein Positivity Checker (`checkTriBernstein`):**
verifies `e(a, b) ≥ 0` on all of `conv(v0, v1, v2)` via 2-variable Kronecker all-nonneg check
on the exact homogenized Bézier polynomial (with optional degree elevation `elev`). -/
def checkTriBernstein (B elev : Nat) (T : Tri2Q) (e : PolyExpr) : Bool :=
  band (triValid T)
    (band (varsInRange 2 e)
      (checkNonnegKron 2 B (homogTriExpr T elev e)))

/-- Automatic-`B` barycentric triangle Bernstein checker. -/
def checkTriBernsteinAuto (elev : Nat) (T : Tri2Q) (e : PolyExpr) : Bool :=
  band (triValid T)
    (band (varsInRange 2 e)
      (checkNonnegKronAuto 2 (homogTriExpr T elev e)))

/-- Homogenize a sparse 3-var `(a, b, y)` polynomial for unbounded prism `T × [0, ∞)` (keeps `y` as var `2`). -/
def homogSparsePrismUnb (Ua Ub S : PolyExpr) (D : Nat) : List (Int × List Nat) → PolyExpr
  | [] => .const (Int.ofNat 0)
  | (c, exps) :: ts =>
    let ea := getNatD exps 0
    let eb := getNatD exps 1
    let ey := getNatD exps 2
    let rem := Nat.sub D (Nat.add ea eb)
    let term := .mul (.const c)
      (.mul (.pow Ua ea) (.mul (.pow Ub eb) (.mul (.pow S rem) (.pow (.var 2) ey))))
    match ts with
    | [] => term
    | _ => .add term (homogSparsePrismUnb Ua Ub S D ts)

/-- Homogenize a 3-var `(a, b, y)` `PolyExpr` on `T × [0, ∞)` into `(degAB, H(u, v, y))` (at `w = 1`). -/
def homogPrismUnbAux (Ua Ub S : PolyExpr) : PolyExpr → Nat × PolyExpr
  | .const c => (0, .const c)
  | .var 0 => (1, Ua)
  | .var 1 => (1, Ub)
  | .var 2 => (0, .var 2)
  | .var _ => (0, .const (Int.ofNat 0))
  | .neg e =>
    let p := homogPrismUnbAux Ua Ub S e
    (p.1, .neg p.2)
  | .add e1 e2 =>
    let p1 := homogPrismUnbAux Ua Ub S e1
    let p2 := homogPrismUnbAux Ua Ub S e2
    alignHomog S p1.1 p1.2 p2.1 p2.2 PolyExpr.add
  | .sub e1 e2 =>
    let p1 := homogPrismUnbAux Ua Ub S e1
    let p2 := homogPrismUnbAux Ua Ub S e2
    alignHomog S p1.1 p1.2 p2.1 p2.2 PolyExpr.sub
  | .mul e1 e2 =>
    let p1 := homogPrismUnbAux Ua Ub S e1
    let p2 := homogPrismUnbAux Ua Ub S e2
    (Nat.add p1.1 p2.1, .mul p1.2 p2.2)
  | .pow e n =>
    let p := homogPrismUnbAux Ua Ub S e
    (Nat.mul p.1 n, .pow p.2 n)
  | .sparse ts =>
    let D := sparseMaxDegAB ts 0
    (D, homogSparsePrismUnb Ua Ub S D ts)

/-- Build the 3-var `(u, v, y)` barycentric-power polynomial for `e(a, b, y)` on `T × [0, ∞)`. -/
def homogPrismNonnegExpr (T : Tri2Q) (elev : Nat) (e : PolyExpr) : PolyExpr :=
  let M := triDenom T
  let Ua := PolyExpr.sparse [(scaleCoord M T.v0.a, [1, 0, 0]), (scaleCoord M T.v1.a, [0, 1, 0]), (scaleCoord M T.v2.a, [0, 0, 0])]
  let Ub := PolyExpr.sparse [(scaleCoord M T.v0.b, [1, 0, 0]), (scaleCoord M T.v1.b, [0, 1, 0]), (scaleCoord M T.v2.b, [0, 0, 0])]
  let S  := PolyExpr.sparse [(Int.ofNat M, [1, 0, 0]), (Int.ofNat M, [0, 1, 0]), (Int.ofNat M, [0, 0, 0])]
  let H  := (homogPrismUnbAux Ua Ub S e).2
  match elev with
  | 0 => H
  | _ =>
    let S1 := PolyExpr.sparse [(Int.ofNat 1, [1, 0, 0]), (Int.ofNat 1, [0, 1, 0]), (Int.ofNat 1, [0, 0, 0])]
    .mul H (.pow S1 elev)

/-- **Unbounded Triangular Prism Positivity Checker (`checkPrismNonneg`):**
verifies `e(a, b, y) ≥ 0` for all `(a, b) ∈ T` and all `y ≥ 0` via 3-variable Kronecker check. -/
def checkPrismNonneg (B elev : Nat) (T : Tri2Q) (e : PolyExpr) : Bool :=
  band (triValid T)
    (band (varsInRange 3 e)
      (checkNonnegKron 3 B (homogPrismNonnegExpr T elev e)))

/-- Automatic-`B` unbounded prism positivity checker. -/
def checkPrismNonnegAuto (elev : Nat) (T : Tri2Q) (e : PolyExpr) : Bool :=
  band (triValid T)
    (band (varsInRange 3 e)
      (checkNonnegKronAuto 3 (homogPrismNonnegExpr T elev e)))

/-- Max `y`-degree `e_2` across a sparse monomial list. -/
def sparseMaxDegY : List (Int × List Nat) → Nat → Nat
  | [], acc => acc
  | (_, exps) :: ts, acc => sparseMaxDegY ts (Nat.max acc (getNatD exps 2))

/-- Align two bi-homogeneous expressions of bi-degrees `(da1, dy1)` and `(da2, dy2)`. -/
def alignBiHomog (Sab Sy : PolyExpr) (da1 dy1 : Nat) (h1 : PolyExpr)
    (da2 dy2 : Nat) (h2 : PolyExpr) (comb : PolyExpr → PolyExpr → PolyExpr) :
    Nat × Nat × PolyExpr :=
  let da := Nat.max da1 da2
  let dy := Nat.max dy1 dy2
  let h1a := bsel (Nat.beq da1 da) h1 (.mul h1 (.pow Sab (Nat.sub da da1)))
  let h1b := bsel (Nat.beq dy1 dy) h1a (.mul h1a (.pow Sy (Nat.sub dy dy1)))
  let h2a := bsel (Nat.beq da2 da) h2 (.mul h2 (.pow Sab (Nat.sub da da2)))
  let h2b := bsel (Nat.beq dy2 dy) h2a (.mul h2a (.pow Sy (Nat.sub dy dy2)))
  (da, dy, comb h1b h2b)

/-- Bi-homogenize a sparse 3-var `(a, b, y)` polynomial for compact prism `T × [yLo, yHi]`. -/
def homogSparsePrism (Ua Ub Sab Uy Sy : PolyExpr) (Dab Dy : Nat) : List (Int × List Nat) → PolyExpr
  | [] => .const (Int.ofNat 0)
  | (c, exps) :: ts =>
    let ea := getNatD exps 0
    let eb := getNatD exps 1
    let ey := getNatD exps 2
    let remAB := Nat.sub Dab (Nat.add ea eb)
    let remY := Nat.sub Dy ey
    let term := .mul (.const c)
      (.mul (.pow Ua ea) (.mul (.pow Ub eb) (.mul (.pow Sab remAB)
        (.mul (.pow Uy ey) (.pow Sy remY)))))
    match ts with
    | [] => term
    | _ => .add term (homogSparsePrism Ua Ub Sab Uy Sy Dab Dy ts)

/-- Bi-homogenize a 3-var `(a, b, y)` `PolyExpr` into `(dab, dy, H(u, v, t))` (at `w = 1, s = 1`). -/
def homogPrismAux (Ua Ub Sab Uy Sy : PolyExpr) : PolyExpr → Nat × Nat × PolyExpr
  | .const c => (0, 0, .const c)
  | .var 0 => (1, 0, Ua)
  | .var 1 => (1, 0, Ub)
  | .var 2 => (0, 1, Uy)
  | .var _ => (0, 0, .const (Int.ofNat 0))
  | .neg e =>
    let p := homogPrismAux Ua Ub Sab Uy Sy e
    (p.1, p.2.1, .neg p.2.2)
  | .add e1 e2 =>
    let p1 := homogPrismAux Ua Ub Sab Uy Sy e1
    let p2 := homogPrismAux Ua Ub Sab Uy Sy e2
    alignBiHomog Sab Sy p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2 PolyExpr.add
  | .sub e1 e2 =>
    let p1 := homogPrismAux Ua Ub Sab Uy Sy e1
    let p2 := homogPrismAux Ua Ub Sab Uy Sy e2
    alignBiHomog Sab Sy p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2 PolyExpr.sub
  | .mul e1 e2 =>
    let p1 := homogPrismAux Ua Ub Sab Uy Sy e1
    let p2 := homogPrismAux Ua Ub Sab Uy Sy e2
    (Nat.add p1.1 p2.1, Nat.add p1.2.1 p2.2.1, .mul p1.2.2 p2.2.2)
  | .pow e n =>
    let p := homogPrismAux Ua Ub Sab Uy Sy e
    (Nat.mul p.1 n, Nat.mul p.2.1 n, .pow p.2.2 n)
  | .sparse ts =>
    let Dab := sparseMaxDegAB ts 0
    let Dy := sparseMaxDegY ts 0
    (Dab, Dy, homogSparsePrism Ua Ub Sab Uy Sy Dab Dy ts)

/-- Build the 3-var `(u, v, t)` bi-homogeneous Bernstein polynomial (at `w = 1, s = 1`) for
`e(a, b, y)` on compact prism `T × [yLo, yHi]`. -/
def homogPrismExpr (T : Tri2Q) (yLo yHi : QInt) (elevAB elevY : Nat) (e : PolyExpr) : PolyExpr :=
  let Mab := triDenom T
  let My := natLcm yLo.d yHi.d
  let Ua  := PolyExpr.sparse [(scaleCoord Mab T.v0.a, [1, 0, 0]), (scaleCoord Mab T.v1.a, [0, 1, 0]), (scaleCoord Mab T.v2.a, [0, 0, 0])]
  let Ub  := PolyExpr.sparse [(scaleCoord Mab T.v0.b, [1, 0, 0]), (scaleCoord Mab T.v1.b, [0, 1, 0]), (scaleCoord Mab T.v2.b, [0, 0, 0])]
  let Sab := PolyExpr.sparse [(Int.ofNat Mab, [1, 0, 0]), (Int.ofNat Mab, [0, 1, 0]), (Int.ofNat Mab, [0, 0, 0])]
  let Uy  := PolyExpr.sparse [(scaleCoord My yLo, [0, 0, 0]), (scaleCoord My yHi, [0, 0, 1])]
  let Sy  := PolyExpr.sparse [(Int.ofNat My, [0, 0, 0]), (Int.ofNat My, [0, 0, 1])]
  let H0  := (homogPrismAux Ua Ub Sab Uy Sy e).2.2
  let H1  := match elevAB with
    | 0 => H0
    | _ =>
      let S1ab := PolyExpr.sparse [(Int.ofNat 1, [1, 0, 0]), (Int.ofNat 1, [0, 1, 0]), (Int.ofNat 1, [0, 0, 0])]
      .mul H0 (.pow S1ab elevAB)
  match elevY with
  | 0 => H1
  | _ =>
    let S1y := PolyExpr.sparse [(Int.ofNat 1, [0, 0, 0]), (Int.ofNat 1, [0, 0, 1])]
    .mul H1 (.pow S1y elevY)

/-- **Compact Triangular Prism Bernstein Positivity Checker (`checkPrismBernstein`):**
verifies `e(a, b, y) ≥ 0` on `conv(v0, v1, v2) × [yLo, yHi]` via 3-variable Kronecker check
(zero boundary loss on `w = 0` or `y = yHi`). -/
def checkPrismBernstein (B elevAB elevY : Nat) (T : Tri2Q) (yLo yHi : QInt) (e : PolyExpr) : Bool :=
  band (triValid T)
    (band (qLe yLo yHi)
      (band (varsInRange 3 e)
        (checkNonnegKron 3 B (homogPrismExpr T yLo yHi elevAB elevY e))))

/-- Automatic-`B` compact prism Bernstein checker. -/
def checkPrismBernsteinAuto (elevAB elevY : Nat) (T : Tri2Q) (yLo yHi : QInt) (e : PolyExpr) : Bool :=
  band (triValid T)
    (band (qLe yLo yHi)
      (band (varsInRange 3 e)
        (checkNonnegKronAuto 3 (homogPrismExpr T yLo yHi elevAB elevY e))))

/-! ### Triangle Subdivision & Triangle-by-Line Splitting Trees -/

/-- Edge selector for a triangle `Δ(v0, v1, v2)`. -/
inductive EdgeIdx
  | e01
  | e12
  | e20
  deriving Repr, DecidableEq

/-- Recursive triangle subdivision & exact line-cutting tree (zero convex-hull machinery needed!).
Every internal node partitions `Δ(v0, v1, v2)` into 2, 3, or 4 exact rational sub-triangles:
* `splitEdge edge t lo hi`: cuts edge at `(1 - t) v_a + t v_b` (`0 ≤ t ≤ 1`, e.g. `t = 1/2` midpoint).
* `splitMid4 t0 t1 t2 tMid`: 4-way congruent midpoint subdivision.
* `splitLine2 line t1 t2`: exact 2-triangle cut by `line = 0` when 1 vertex lies on `line` and 2 on opposite sides.
* `splitLine3 line tAlone tQuad1 tQuad2`: exact 3-triangle cut by `line = 0` (1 triangle on the lone-vertex side
  + 2 triangles triangulating the quadrilateral on the opposite side). -/
inductive TriTree (α : Type)
  | leaf (payload : α)
  | splitEdge (edge : EdgeIdx) (t : QInt) (tLo tHi : TriTree α)
  | splitMid4 (t0 t1 t2 tMid : TriTree α)
  | splitLine2 (line : Line2Q) (t1 t2 : TriTree α)
  | splitLine3 (line : Line2Q) (tAlone tQuad1 tQuad2 : TriTree α)
  deriving Repr

/-- Midpoint of two rational points (reduced). -/
def midPtQ (p q : Pt2Q) : Pt2Q :=
  ⟨qMid p.a q.a, qMid p.b q.b⟩

/-- Convex interpolation `(1 - t) p + t q` (reduced). -/
def interpEdgePt (p q : Pt2Q) (t : QInt) : Pt2Q :=
  let omt := qSubN QInt.one t
  ⟨qAddN (qMulN omt p.a) (qMulN t q.a), qAddN (qMulN omt p.b) (qMulN t q.b)⟩

/-- Exact rational intersection `(sq * p - sp * q) / (sq - sp)` of line `L = 0` with segment `pq`. -/
def interpLinePt (p q : Pt2Q) (sp sq : QInt) : Pt2Q :=
  let den := qSubN sq sp
  ⟨qDivN (qSubN (qMulN sq p.a) (qMulN sp q.a)) den,
   qDivN (qSubN (qMulN sq p.b) (qMulN sp q.b)) den⟩

/-- Check whether `x` and `y` have strictly opposite signs. -/
def oppSigns (x y : QInt) : Bool :=
  bor (band (qLt x QInt.zero) (qLt QInt.zero y))
      (band (qLt QInt.zero x) (qLt y QInt.zero))

/-- Pure-`Init` checker for a `TriTree`: verifies all split conditions, computes exact child
triangles, and checks `leafOK` at every leaf triangle. -/
def checkTriTree {α : Type} (leafOK : Tri2Q → α → Bool) : Tri2Q → TriTree α → Bool
  | T, .leaf payload => band (triValid T) (leafOK T payload)
  | T, .splitEdge edge t tLo tHi =>
    band (triValid T)
      (band (band (qLe QInt.zero t) (qLe t QInt.one))
        (match edge with
         | .e01 =>
           let m := interpEdgePt T.v0 T.v1 t
           band (checkTriTree leafOK ⟨T.v0, m, T.v2⟩ tLo)
                (checkTriTree leafOK ⟨m, T.v1, T.v2⟩ tHi)
         | .e12 =>
           let m := interpEdgePt T.v1 T.v2 t
           band (checkTriTree leafOK ⟨T.v0, T.v1, m⟩ tLo)
                (checkTriTree leafOK ⟨T.v0, m, T.v2⟩ tHi)
         | .e20 =>
           let m := interpEdgePt T.v2 T.v0 t
           band (checkTriTree leafOK ⟨T.v1, T.v2, m⟩ tLo)
                (checkTriTree leafOK ⟨T.v1, m, T.v0⟩ tHi)))
  | T, .splitMid4 t0 t1 t2 tMid =>
    band (triValid T)
      (let m01 := midPtQ T.v0 T.v1
       let m12 := midPtQ T.v1 T.v2
       let m20 := midPtQ T.v2 T.v0
       band (checkTriTree leafOK ⟨T.v0, m01, m20⟩ t0)
         (band (checkTriTree leafOK ⟨T.v1, m12, m01⟩ t1)
           (band (checkTriTree leafOK ⟨T.v2, m20, m12⟩ t2)
                 (checkTriTree leafOK ⟨m01, m12, m20⟩ tMid))))
  | T, .splitLine2 L t1 t2 =>
    band (triValid T)
      (band (lineValid L)
        (let s0 := lineEvalQ L T.v0
         let s1 := lineEvalQ L T.v1
         let s2 := lineEvalQ L T.v2
         bsel (band (qEq s0 QInt.zero) (oppSigns s1 s2))
           (let m := interpLinePt T.v1 T.v2 s1 s2
            band (checkTriTree leafOK ⟨T.v0, T.v1, m⟩ t1)
                 (checkTriTree leafOK ⟨T.v0, m, T.v2⟩ t2))
           (bsel (band (qEq s1 QInt.zero) (oppSigns s2 s0))
             (let m := interpLinePt T.v2 T.v0 s2 s0
              band (checkTriTree leafOK ⟨T.v1, T.v2, m⟩ t1)
                   (checkTriTree leafOK ⟨T.v1, m, T.v0⟩ t2))
             (bsel (band (qEq s2 QInt.zero) (oppSigns s0 s1))
               (let m := interpLinePt T.v0 T.v1 s0 s1
                band (checkTriTree leafOK ⟨T.v2, T.v0, m⟩ t1)
                     (checkTriTree leafOK ⟨T.v2, m, T.v1⟩ t2))
               false))))
  | T, .splitLine3 L tAlone tQuad1 tQuad2 =>
    band (triValid T)
      (band (lineValid L)
        (let s0 := lineEvalQ L T.v0
         let s1 := lineEvalQ L T.v1
         let s2 := lineEvalQ L T.v2
         bsel (band (oppSigns s0 s1) (oppSigns s0 s2))
           (let m1 := interpLinePt T.v0 T.v1 s0 s1
            let m2 := interpLinePt T.v0 T.v2 s0 s2
            band (checkTriTree leafOK ⟨T.v0, m1, m2⟩ tAlone)
              (band (checkTriTree leafOK ⟨m1, T.v1, T.v2⟩ tQuad1)
                    (checkTriTree leafOK ⟨m1, T.v2, m2⟩ tQuad2)))
           (bsel (band (oppSigns s1 s2) (oppSigns s1 s0))
             (let m1 := interpLinePt T.v1 T.v2 s1 s2
              let m2 := interpLinePt T.v1 T.v0 s1 s0
              band (checkTriTree leafOK ⟨T.v1, m1, m2⟩ tAlone)
                (band (checkTriTree leafOK ⟨m1, T.v2, T.v0⟩ tQuad1)
                      (checkTriTree leafOK ⟨m1, T.v0, m2⟩ tQuad2)))
             (bsel (band (oppSigns s2 s0) (oppSigns s2 s1))
               (let m1 := interpLinePt T.v2 T.v0 s2 s0
                let m2 := interpLinePt T.v2 T.v1 s2 s1
                band (checkTriTree leafOK ⟨T.v2, m1, m2⟩ tAlone)
                  (band (checkTriTree leafOK ⟨m1, T.v0, T.v1⟩ tQuad1)
                        (checkTriTree leafOK ⟨m1, T.v1, m2⟩ tQuad2)))
               false))))

/-! ## Part (d): Putinar / Preordering SOS Positivity on Semialgebraic Sets -/

/-- A Gram-matrix SOS witness `v(x)^T Q v(x)` certified PSD via `sQ * Q = L * diag(ds) * L^T`. -/
structure GramSOSCert where
  basis : List PolyExpr
  Q : List (List Int)
  sQ : Nat
  L : List (List Int)
  ds : List Int
  deriving Repr

/-- One term `(∏_{j ∈ gIdxs} g_j(x)) * (v(x)^T Q v(x))` of a Putinar/preordering certificate. -/
structure PutinarTerm where
  gIdxs : List Nat
  gram : GramSOSCert
  deriving Repr

/-- Complete Putinar/preordering SOS certificate for `d0 * P(x) = ∑_t (∏ g_j) * (v_t^T Q_t v_t)`.
Set `B = 0` for automatic Kronecker bit-width selection, or explicit `B ≥ 1`. -/
structure PutinarCert where
  d0 : Nat
  B : Nat
  terms : List PutinarTerm
  deriving Repr

/-- Lookup `idx`-th element of `List PolyExpr` with default `const 0`. -/
def getExprD : List PolyExpr → Nat → PolyExpr
  | [], _ => .const (Int.ofNat 0)
  | e :: _, 0 => e
  | _ :: es, Nat.succ i => getExprD es i

/-- Check that every index in `idxs` is `< bound`. -/
def allLt (bound : Nat) : List Nat → Bool
  | [] => true
  | i :: is => band (Nat.blt i bound) (allLt bound is)

/-- Product `∏_{j ∈ idxs} gs[j]` as a `PolyExpr` (`[]` gives `const 1`). -/
def prodConstraints (gs : List PolyExpr) : List Nat → PolyExpr
  | [] => .const (Int.ofNat 1)
  | [j] => getExprD gs j
  | j :: js => .mul (getExprD gs j) (prodConstraints gs js)

/-- Build `∑_j q_j * v_j` for one row `qRow` and basis `vs`. -/
def linFormExpr : List Int → List PolyExpr → PolyExpr
  | [], _ => .const (Int.ofNat 0)
  | _, [] => .const (Int.ofNat 0)
  | [q], v :: _ => .mul (.const q) v
  | q :: qs, v :: vs => .add (.mul (.const q) v) (linFormExpr qs vs)

/-- Build the quadratic form `v^T Q v = ∑_i v_i * (∑_j Q_{i,j} v_j)` as a `PolyExpr`. -/
def quadFormExprAux (vsAll : List PolyExpr) : List (List Int) → List PolyExpr → PolyExpr
  | [], _ => .const (Int.ofNat 0)
  | _, [] => .const (Int.ofNat 0)
  | [qRow], v :: _ => .mul v (linFormExpr qRow vsAll)
  | qRow :: qRows, v :: vs =>
    .add (.mul v (linFormExpr qRow vsAll)) (quadFormExprAux vsAll qRows vs)

def quadFormExpr (Q : List (List Int)) (vs : List PolyExpr) : PolyExpr :=
  quadFormExprAux vs Q vs

/-- Check all Gram-matrix `LDL^T` certificates and index bounds in a Putinar term list. -/
def checkPutinarTerms (gsLen : Nat) : List PutinarTerm → Bool
  | [] => true
  | t :: ts =>
    band (allLt gsLen t.gIdxs)
      (band (Nat.beq t.gram.basis.length t.gram.L.length)
        (band (checkLDLt t.gram.sQ t.gram.Q t.gram.L t.gram.ds)
              (checkPutinarTerms gsLen ts)))

/-- Build the RHS polynomial `∑_t (∏_{j ∈ t.gIdxs} g_j) * (v_t^T Q_t v_t)`. -/
def buildPutinarRHS (gs : List PolyExpr) : List PutinarTerm → PolyExpr
  | [] => .const (Int.ofNat 0)
  | [t] => .mul (prodConstraints gs t.gIdxs) (quadFormExpr t.gram.Q t.gram.basis)
  | t :: ts =>
    .add (.mul (prodConstraints gs t.gIdxs) (quadFormExpr t.gram.Q t.gram.basis))
         (buildPutinarRHS gs ts)

/-- **Putinar / Preordering Gram-SOS Positivity Checker (`checkPutinarSOS`):**
combines `checkLDLt` (verifying every Gram matrix `Q_t` is PSD via `LDL^T`) and `checkPolyEqKron`
(verifying `d0 * P(x) = ∑_t (∏_{j ∈ idxs_t} g_j(x)) * (v_t(x)^T Q_t v_t(x))`), proving
`∀ x ∈ {x : ∀ g ∈ gs, g(x) ≥ 0}, P(x) ≥ 0`. -/
def checkPutinarSOS (k : Nat) (P : PolyExpr) (gs : List PolyExpr) (cert : PutinarCert) : Bool :=
  band (Nat.blt 0 cert.d0)
    (band (checkPutinarTerms gs.length cert.terms)
      (let lhs := PolyExpr.mul (.const (Int.ofNat cert.d0)) P
       let rhs := buildPutinarRHS gs cert.terms
       bsel (Nat.beq cert.B 0)
         (checkPolyEqKronAuto k lhs rhs)
         (checkPolyEqKron k cert.B lhs rhs)))

/-- Factored weighted-SOS term `(∏_{j ∈ gIdxs} g_j) * (∑ (d, q) ∈ squares, d * q^2)` (`d ≥ 0`).
Directly encodes the `LDL^T`-factored form `∑_r d_r * (L^T v)_r^2` without materializing `Q`,
giving an `O(m)` speedup in Kronecker evaluation! -/
structure WeightedSOSTerm where
  gIdxs : List Nat
  squares : List (Int × PolyExpr)
  deriving Repr

/-- Complete factored Putinar SOS certificate. -/
structure FactoredPutinarCert where
  d0 : Nat
  B : Nat
  terms : List WeightedSOSTerm
  deriving Repr

/-- Check all weights `d ≥ 0` in a list of weighted squares. -/
def checkSquaresNonneg : List (Int × PolyExpr) → Bool
  | [] => true
  | (d, _) :: ss => band (intBle (Int.ofNat 0) d) (checkSquaresNonneg ss)

/-- Build `∑ (d, q) ∈ squares, d * q^2` as a `PolyExpr`. -/
def buildSquaresExpr : List (Int × PolyExpr) → PolyExpr
  | [] => .const (Int.ofNat 0)
  | [(d, q)] => .mul (.const d) (.pow q 2)
  | (d, q) :: ss => .add (.mul (.const d) (.pow q 2)) (buildSquaresExpr ss)

/-- Check all factored terms have valid constraint indices and nonnegative weights. -/
def checkFactoredTerms (gsLen : Nat) : List WeightedSOSTerm → Bool
  | [] => true
  | t :: ts =>
    band (allLt gsLen t.gIdxs)
      (band (checkSquaresNonneg t.squares)
            (checkFactoredTerms gsLen ts))

/-- Build RHS `∑_t (∏ g_j) * (∑ d_r * q_r^2)` for factored Putinar SOS. -/
def buildFactoredRHS (gs : List PolyExpr) : List WeightedSOSTerm → PolyExpr
  | [] => .const (Int.ofNat 0)
  | [t] => .mul (prodConstraints gs t.gIdxs) (buildSquaresExpr t.squares)
  | t :: ts =>
    .add (.mul (prodConstraints gs t.gIdxs) (buildSquaresExpr t.squares))
         (buildFactoredRHS gs ts)

/-- **Factored Putinar SOS Positivity Checker (`checkPutinarFactoredSOS`):**
verifies `d0 * P(x) = ∑_t (∏_{j ∈ idxs_t} g_j(x)) * (∑_r d_{t,r} * q_{t,r}(x)^2)` (`0 < d0`,
`d_{t,r} ≥ 0`) in a single Kronecker evaluation. -/
def checkPutinarFactoredSOS (k : Nat) (P : PolyExpr) (gs : List PolyExpr)
    (cert : FactoredPutinarCert) : Bool :=
  band (Nat.blt 0 cert.d0)
    (band (checkFactoredTerms gs.length cert.terms)
      (let lhs := PolyExpr.mul (.const (Int.ofNat cert.d0)) P
       let rhs := buildFactoredRHS gs cert.terms
       bsel (Nat.beq cert.B 0)
         (checkPolyEqKronAuto k lhs rhs)
         (checkPolyEqKron k cert.B lhs rhs)))

end YuQ9.Cert


