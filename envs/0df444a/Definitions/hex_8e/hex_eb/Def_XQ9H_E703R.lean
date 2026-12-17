-- Prove2me | Definitions.hex_8e.hex_eb.Def_XQ9H_E703R
-- name    : XQ9H_E703R
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T18:39:35.550497+00:00
-- url     : https://prove2.me/theorems/8eeb7faf-a0a4-5fcb-8c64-c52b9488d3f8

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


