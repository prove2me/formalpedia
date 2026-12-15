-- Prove2me | Definitions.hex_db.hex_a3.Def_YuQ9_E705
-- name    : YuQ9_E705
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T01:05:19.60229+00:00
-- url     : https://prove2.me/theorems/dba3612a-884d-5104-9303-753de3e823fe

import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_61.hex_ed.Def_YuQ9_E700
import Definitions.hex_c4.hex_c7.Def_YuQ9_E703
import Definitions.hex_86.hex_fd.Def_YuQ9_E704
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.LeafPolyBridgeEval`: Pure-`Init` Dual-to-`Poly3DSpec` Coefficient Bridge & Leaf Checker

Pure Lean 4 computational kernel (`Init` + `Ball96` + `Ball96Ext` + `Part3DEval` + `Base97Eval` +
`Poly3DDefs` ONLY — **ZERO Mathlib imports**) bridging:
- `YuQ9.Cert.Base97Eval` dual inequalities (`h₀..h₄`, active Base97/HC/RHC rows `0..114`),
- Fourier–Khintchine rows (`98, 115..132`) referencing a finite `FourierCutEntry` table,
- Even-degree spectral rows (`weven`), Eaton–Pinelis cubic tail cuts (`ep3`), and active Lorenz
  hinge cuts (`lorenz`),
- Minus the `q = 9` section objective `sectionObjF9(a, b, r₀)`,
against already-verified `YuQ9.Cert.Poly3D.Poly3DSpec` positivity certificates across all 3 source
states `c ∈ {-1, 0, +1}`.

## Key Structural Property (Verified on All Exterior & Interior Leaves)
Every non-constant polynomial monomial `(ia, ib) ≠ (0, 0)`, `a · y^k`, `b · y^k`, `y^k` (`k ≥ 1`),
every `ep3` cubic weight, every `rhc` radical weight, and every Lorenz hinge is **100% exact
rational** and checked by exact rational cross-multiplication (`Int` arithmetic, zero `y → ∞`
rounding error). Only the constant `(0, 0, 0)` term can contain irrational secants (`rpow` / `sqrt`
from rows `40..49, 58..66, 76..96, 99..110`), which is enclosed in `Ball96` and bridged exactly by
the reflection-invariant affine cut `δ_const + δ_d · d` whose expectation shift
`δ_const + max(δ_d B_lo, δ_d B_hi)` cancels the `powupper`/`powlower` secant slope difference to
`< 10⁻²¹` and is folded directly into `Base97Eval.evalDualExpectGap`.

Real-number soundness proofs live in `YuQ9/Cert/LeafPolyBridge.lean`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.LeafPolyBridge

open YuHalf.Cert
open YuQ9.Cert (QInt Box3D PartTree3D RootGrid3D qNorm qAdd qSub qMul qDiv qNeg
  qAddN qSubN qMulN qDivN intBle intBlt intBeq)
open YuQ9.Cert.Base97Eval (RatPair BoxParams SrcState)
open YuQ9.Cert.Poly3D (Poly3DSpec LineI HingeSpec Ep3Spec RhcSpec RatQ)

/-! ## 1. Exact `QInt` / `RatPair` Helpers -/

/-- Short-circuiting Boolean conjunction (kernel-friendly). -/
def band (x y : Bool) : Bool := YuQ9.Cert.band x y

/-- Short-circuiting Boolean disjunction. -/
def bor (x y : Bool) : Bool := YuQ9.Cert.bor x y

/-- Conditional via `Bool.casesOn`. -/
def bsel {α : Type} (c : Bool) (t e : α) : α := YuQ9.Cert.bsel c t e

/-- Boolean negation. -/
def bnot (x : Bool) : Bool := bsel x false true

/-- Convert `RatPair` (`Int × Nat`) to `QInt`. -/
def rpToQ (q : RatPair) : QInt := ⟨q.1, q.2⟩

/-- Convert `QInt` to `RatPair`. -/
def qToRP (q : QInt) : RatPair := (q.n, q.d)

/-- Convert `RatQ` (`Poly3D`) to `QInt`. -/
def ratQToQ (q : RatQ) : QInt := ⟨q.num, q.den⟩

/-- Convert `Box3D` to `BoxParams` with default upper anchor `r0 := rHi`. -/
def boxToParams (box : Box3D) (allowW1Range allowW1Ge25 : Bool) : BoxParams :=
  BoxParams.mkDefault
    (qToRP box.rLo) (qToRP box.rHi)
    (qToRP box.bLo) (qToRP box.bHi)
    (qToRP box.vLo) (qToRP box.vHi)
    allowW1Range allowW1Ge25

/-- Exact rational equality of two `Box3D` boxes. -/
def boxEq (b1 b2 : Box3D) : Bool :=
  band (YuQ9.Cert.qEq b1.rLo b2.rLo)
  (band (YuQ9.Cert.qEq b1.rHi b2.rHi)
  (band (YuQ9.Cert.qEq b1.bLo b2.bLo)
  (band (YuQ9.Cert.qEq b1.bHi b2.bHi)
  (band (YuQ9.Cert.qEq b1.vLo b2.vLo)
        (YuQ9.Cert.qEq b1.vHi b2.vHi)))))

/-- Exact normalized power `q ^ n` on `QInt` (for small polynomial exponents `n ≤ 12`). -/
def qPow (q : QInt) : Nat → QInt
  | 0 => QInt.one
  | 1 => qNorm q
  | n + 1 => qMulN q (qPow q n)

/-- Exact integer `c` of `SrcState` (`-1, 0, 1`). -/
def srcCQ : SrcState → QInt
  | .neg1 => QInt.ofInt (-1)
  | .zero => QInt.zero
  | .pos1 => QInt.one

/-- Exact integer `d = 1 - c^2` of `SrcState` (`0, 1, 0`). -/
def srcDQ : SrcState → QInt
  | .neg1 => QInt.zero
  | .zero => QInt.one
  | .pos1 => QInt.zero

/-- Exact rational secant slope of `v ↦ v^j` on `[vLo, vHi]` matching `CoreRows.secSlope`. -/
def qSecSlope (vLo vHi : QInt) (j : Nat) : QInt :=
  bsel (YuQ9.Cert.qEq vLo vHi)
    (qMulN (QInt.ofNat j) (qPow vLo (Nat.sub j 1)))
    (qDivN (qSubN (qPow vHi j) (qPow vLo j)) (qSubN vHi vLo))

/-- Exact rational secant intercept of `v ↦ v^j` on `[vLo, vHi]` matching `CoreRows.secInt`. -/
def qSecInt (vLo vHi : QInt) (j : Nat) : QInt :=
  bsel (YuQ9.Cert.qEq vLo vHi)
    (qMulN (QInt.ofInt (Int.sub 1 (Int.ofNat j))) (qPow vLo j))
    (qSubN (qPow vLo j) (qMulN (qSecSlope vLo vHi j) vLo))

/-- Convert `QInt` to `Ball96` via `B.ofRat`. -/
def qIntToB (q : QInt) : B :=
  bsel q.valid (B.ofRat q.n q.d) ⟨0, 0, false⟩

/-- Safe list indexing (`Option`). -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-! ## 2. Exact Separable Non-Constant Polynomial + `Ball96` Constant Accumulator -/

/-- Exact rational non-constant monomials of `F(a, b) + a A(y) + b B(y) + C(y)`,
exact rational `√·`-RHC channel weights, and `Ball96` enclosure of the constant `(0, 0, 0)` term. -/
structure DualPolyAcc where
  fTerms : List (Nat × Nat × QInt)
  aTerms : List (Nat × QInt)
  bTerms : List (Nat × QInt)
  cTerms : List (Nat × QInt)
  c00B   : B
  wU     : QInt := QInt.zero
  wB     : QInt := QInt.zero
  wOB    : QInt := QInt.zero
  wV     : QInt := QInt.zero

namespace DualPolyAcc

def zero : DualPolyAcc :=
  ⟨[], [], [], [], B.zero, QInt.zero, QInt.zero, QInt.zero, QInt.zero⟩

def invalid : DualPolyAcc :=
  ⟨[], [], [], [], ⟨0, 0, false⟩, QInt.zero, QInt.zero, QInt.zero, QInt.zero⟩

def scaleBiQ (w : QInt) : List (Nat × Nat × QInt) → List (Nat × Nat × QInt)
  | [] => []
  | (ia, ib, q) :: rest => (ia, ib, qMulN w q) :: scaleBiQ w rest

def scaleUniQ (w : QInt) : List (Nat × QInt) → List (Nat × QInt)
  | [] => []
  | (iy, q) :: rest => (iy, qMulN w q) :: scaleUniQ w rest

def addQSkipZero (a b : QInt) : QInt :=
  bsel (intBeq b.n 0) a (bsel (intBeq a.n 0) b (qAddN a b))

/-- Accumulate `w * row` into `acc` (preserving all monomials verbatim). -/
def addScaled (w : QInt) (wB : B) (acc row : DualPolyAcc) : DualPolyAcc :=
  { fTerms := List.append (scaleBiQ w row.fTerms) acc.fTerms
    aTerms := List.append (scaleUniQ w row.aTerms) acc.aTerms
    bTerms := List.append (scaleUniQ w row.bTerms) acc.bTerms
    cTerms := List.append (scaleUniQ w row.cTerms) acc.cTerms
    c00B   := B.add acc.c00B (B.mul wB row.c00B)
    wU     := addQSkipZero acc.wU (bsel (intBeq row.wU.n 0) QInt.zero (qMulN w row.wU))
    wB     := addQSkipZero acc.wB (bsel (intBeq row.wB.n 0) QInt.zero (qMulN w row.wB))
    wOB    := addQSkipZero acc.wOB (bsel (intBeq row.wOB.n 0) QInt.zero (qMulN w row.wOB))
    wV     := addQSkipZero acc.wV (bsel (intBeq row.wV.n 0) QInt.zero (qMulN w row.wV)) }

end DualPolyAcc

/-! ## 3. Exact Rational Expansions: `-sectionObjF9`, HC Binomials, `h₀..h₄`, and Rows `0..114` -/

/-- Exact non-constant polynomial expansion of `-sectionObjF9(a, b, r0) = -(F₉(a + r0 b) + F₉(a - r0 b)) / 2`. -/
def negSectionObjF9Poly (r0 : QInt) : DualPolyAcc :=
  let r2 := qPow r0 2
  let r4 := qPow r2 2
  let r6 := qMulN r4 r2
  let r8 := qPow r4 2
  { fTerms :=
      [(2, 0, QInt.ofInt (-36)),
       (0, 2, qMulN (QInt.ofInt (-36)) r2),
       (4, 0, QInt.ofInt (-126)),
       (2, 2, qMulN (QInt.ofInt (-756)) r2),
       (0, 4, qMulN (QInt.ofInt (-126)) r4),
       (6, 0, QInt.ofInt (-84)),
       (4, 2, qMulN (QInt.ofInt (-1260)) r2),
       (2, 4, qMulN (QInt.ofInt (-1260)) r4),
       (0, 6, qMulN (QInt.ofInt (-84)) r6),
       (8, 0, QInt.ofInt (-9)),
       (6, 2, qMulN (QInt.ofInt (-252)) r2),
       (4, 4, qMulN (QInt.ofInt (-630)) r4),
       (2, 6, qMulN (QInt.ofInt (-252)) r6),
       (0, 8, qMulN (QInt.ofInt (-9)) r8)]
    aTerms := [], bTerms := [], cTerms := []
    c00B := B.zero }

/-- Exact non-constant terms of `(1 + s b)^m` (`l = 1..m`; the `l = 0` constant `1` goes to `c00B`). -/
def binomOnePlusQ (m : Nat) (negSign : Bool) : List (Nat × Nat × QInt) :=
  let rec go (l : Nat) : List (Nat × Nat × QInt) :=
    match l with
    | 0 => []
    | l' + 1 =>
      let cNat := Base97Eval.chooseNat m (l' + 1)
      let cInt : Int := bsel (band negSign (Nat.beq (Nat.mod (l' + 1) 2) 1))
                             (Int.neg (Int.ofNat cNat)) (Int.ofNat cNat)
      (0, l' + 1, QInt.ofInt cInt) :: go l'
  go m

/-- Exact non-constant terms of `2^{-k} ∑ C(k, 2j) a^{2j} (1 ± b)^{k - 2j}` (skipping `(0, 0)` which is `2^{-k}`). -/
def hcUVPolyQ (k : Nat) (negB : Bool) : List (Nat × Nat × QInt) :=
  let den := Nat.pow 2 k
  let rec goJ (j : Nat) : List (Nat × Nat × QInt) :=
    let twoJ := Nat.mul 2 j
    let rem := Nat.sub k twoJ
    let cJ := Base97Eval.chooseNat k twoJ
    let rec goL (l : Nat) : List (Nat × Nat × QInt) :=
      let cNat := Nat.mul cJ (Base97Eval.chooseNat rem l)
      let cInt : Int := bsel (band negB (Nat.beq (Nat.mod l 2) 1))
                             (Int.neg (Int.ofNat cNat)) (Int.ofNat cNat)
      let isConst := band (Nat.beq twoJ 0) (Nat.beq l 0)
      let tail := match l with | 0 => [] | l' + 1 => goL l'
      bsel isConst tail ((twoJ, l, qNorm ⟨cInt, den⟩) :: tail)
    let cur := goL rem
    match j with
    | 0 => cur
    | j' + 1 => List.append cur (goJ j')
  goJ (Nat.div k 2)

/-- Exact non-constant terms of `(f₁^k + (1 - f₁)^k + f₂^k + (1 - f₂)^k) / 4` (skipping `(0, 0)` which is `2^{-k}`). -/
def hcFPolyQ (k : Nat) (r0 : QInt) : List (Nat × Nat × QInt) :=
  let den := Nat.pow 2 k
  let r02 := qPow r0 2
  let rec goM (m : Nat) : List (Nat × Nat × QInt) :=
    let twoM := Nat.mul 2 m
    let cM := Base97Eval.chooseNat k twoM
    let rec goL (l : Nat) : List (Nat × Nat × QInt) :=
      let twoL := Nat.mul 2 l
      let cNat := Nat.mul cM (Base97Eval.chooseNat twoM twoL)
      let isConst := band (Nat.beq twoM 0) (Nat.beq twoL 0)
      let tail := match l with | 0 => [] | l' + 1 => goL l'
      let coeff := qMulN (qNorm ⟨Int.ofNat cNat, den⟩) (qPow r02 l)
      bsel isConst tail ((Nat.sub twoM twoL, twoL, coeff) :: tail)
    let cur := goL m
    match m with
    | 0 => cur
    | m' + 1 => List.append cur (goM m')
  goM (Nat.div k 2)

/-- Exact separable polynomial + `Ball96` constant of equality `h_j` (`j ∈ 0..4`) at `r = bp.r0`. -/
def eqExactPoly (bp : BoxParams) (j : Nat) (st : SrcState) : DualPolyAcc :=
  let cQ := srcCQ st
  let dB := st.dB
  let r0Q := rpToQ bp.r0
  match j with
  | 0 => { fTerms := [], aTerms := [], bTerms := [], cTerms := [], c00B := B.one }
  | 1 => { fTerms := [(0, 1, QInt.one)], aTerms := [], bTerms := [], cTerms := [], c00B := B.neg dB }
  | 2 => { fTerms := [], aTerms := [], bTerms := [],
           cTerms := [(1, cQ), (2, QInt.ofInt (-1))], c00B := B.zero }
  | 3 => { fTerms := [], aTerms := [(1, QInt.one)], bTerms := [],
           cTerms := [(2, qNeg r0Q)], c00B := B.zero }
  | 4 =>
    let r02 := qPow r0Q 2
    let r03 := qMulN r02 r0Q
    let inv3 : QInt := ⟨1, 3⟩
    { fTerms := []
      aTerms := [(3, inv3)]
      bTerms := []
      cTerms := [(3, qMulN (qNeg (qMulN r03 cQ)) inv3),
                 (4, qMulN (qNeg (qMulN r0Q (qSubN QInt.one r02))) inv3)]
      c00B := B.zero }
  | _ => DualPolyAcc.invalid

/-- Exact helper: `(B0, V0, σ)` in `QInt` for McCormick Rows `7..10`. -/
def mcCormickQ (bp : BoxParams) (idx : Nat) : QInt × QInt × QInt :=
  match idx with
  | 7 => (rpToQ bp.bLo, rpToQ bp.vLo, QInt.one)
  | 8 => (rpToQ bp.bHi, rpToQ bp.vHi, QInt.one)
  | 9 => (rpToQ bp.bLo, rpToQ bp.vHi, QInt.ofInt (-1))
  | _ => (rpToQ bp.bHi, rpToQ bp.vLo, QInt.ofInt (-1))

/-- Exact helper: `(z, B0, V0)` in `QInt` for coupled `(d, Y²)` Rows `26..33`. -/
def coupledDY2Q (bp : BoxParams) (idx : Nat) : QInt × QInt × QInt :=
  match idx with
  | 26 => (QInt.half,        rpToQ bp.bLo, rpToQ bp.vLo)
  | 27 => (QInt.half,        rpToQ bp.bHi, rpToQ bp.vHi)
  | 28 => (QInt.one,         rpToQ bp.bLo, rpToQ bp.vLo)
  | 29 => (QInt.one,         rpToQ bp.bHi, rpToQ bp.vHi)
  | 30 => (QInt.ofInt 2,     rpToQ bp.bLo, rpToQ bp.vLo)
  | 31 => (QInt.ofInt 2,     rpToQ bp.bHi, rpToQ bp.vHi)
  | 32 => (QInt.ofInt (-1),  rpToQ bp.bLo, rpToQ bp.vHi)
  | _  => (QInt.ofInt (-1),  rpToQ bp.bHi, rpToQ bp.vLo)

/-- Exact helper: `z` in `QInt` for coupled `(c, Y³)` Rows `34..37`. -/
def coupledCY3Q : Nat → QInt
  | 34 => ⟨1, 8⟩
  | 35 => ⟨1, 4⟩
  | 36 => QInt.half
  | _  => QInt.one

/-- Exact helper: `(z3, z5)` in `QInt` for chaos Rows `58..66`. -/
def chaosZ3Z5Q (idx : Nat) : QInt × QInt :=
  let off := Nat.sub idx 58
  let z3 : QInt := match Nat.div off 3 with | 0 => ⟨1, 8⟩ | 1 => ⟨1, 4⟩ | _ => QInt.half
  let z5 : QInt := match Nat.mod off 3 with | 0 => ⟨-1, 32⟩ | 1 => ⟨-1, 16⟩ | _ => ⟨-1, 8⟩
  (z3, z5)

/-- Exact separable non-constant polynomial + `Ball96` constant term of active Base97 / HC / RHC
row `idx ∈ [0..114]` anchored at `r = bp.r0`, matching `Base97Sound.rowPolyReal` verbatim. -/
def rowExactPoly (bp : BoxParams) (idx : Nat) (st : SrcState) : DualPolyAcc :=
  if bnot (Base97Eval.isRowAllowed bp idx) then DualPolyAcc.invalid
  else
  let cQ := srcCQ st; let dQ := srcDQ st
  let dB := st.dB
  let r0Q := rpToQ bp.r0; let r0B := bp.r0B
  let bLoQ := rpToQ bp.bLo; let bHiQ := rpToQ bp.bHi
  let vLoQ := rpToQ bp.vLo; let vHiQ := rpToQ bp.vHi
  let bSumQ := qAddN bLoQ bHiQ
  let bmQ := qMulN QInt.half bSumQ
  let vmQ := qMulN QInt.half (qAddN vLoQ vHiQ)
  let bSumB := B.add bp.bLoB bp.bHiB
  let bmB := B.scalePow2 bSumB (-1)
  let vmB := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
  let cbB := B.sub (B.mul bSumB dB) (B.mul bp.bLoB bp.bHiB)
  if Nat.beq idx 0 then { fTerms := [], aTerms := [], bTerms := [], cTerms := [], c00B := dB }
  else if Nat.beq idx 1 then { fTerms := [], aTerms := [], bTerms := [], cTerms := [], c00B := B.neg dB }
  else if Nat.beq idx 2 then { fTerms := [], aTerms := [], bTerms := [], cTerms := [(2, QInt.one)], c00B := B.zero }
  else if Nat.beq idx 3 then { fTerms := [], aTerms := [], bTerms := [], cTerms := [(2, QInt.ofInt (-1))], c00B := B.zero }
  else if Nat.beq idx 4 then { fTerms := [], aTerms := [], bTerms := [], cTerms := [(2, QInt.one)], c00B := dB }
  else if Nat.beq idx 5 then
    { fTerms := [], aTerms := [], bTerms := [], cTerms := [(2, QInt.one)],
      c00B := B.mul (B.scalePow2 bmB 1) dB }
  else if Nat.beq idx 6 then
    { fTerms := [], aTerms := [], bTerms := [], cTerms := [(2, QInt.ofInt (-1))],
      c00B := B.neg (B.mul bSumB dB) }
  else if Nat.ble idx 10 then
    let (b0Q, _, sigQ) := mcCormickQ bp idx
    let (_, v0B, sigB) := Base97Eval.mcCormickSpec bp idx
    let r02Q := qPow r0Q 2
    let omQ := qSubN QInt.one r02Q
    let omB := B.sub B.one (B.sq r0B)
    { fTerms := [], aTerms := []
      bTerms := [(2, qNeg sigQ)]
      cTerms := [(2, qMulN sigQ (qAddN (qMulN r02Q dQ) (qMulN omQ b0Q)))]
      c00B := B.mul sigB (B.mul omB (B.mul v0B dB)) }
  else if Nat.beq idx 11 then
    let r02Q := qPow r0Q 2
    let r04B := B.sq (B.sq r0B)
    { fTerms := [(2, 0, QInt.one)], aTerms := [], bTerms := []
      cTerms := [(2, qNeg (qMulN r02Q (qSubN QInt.one r02Q)))]
      c00B := B.mul r04B dB }
  else if Nat.beq idx 12 then
    let r02Q := qPow r0Q 2
    { fTerms := [(2, 0, QInt.one), (1, 0, qNeg (qMulN r02Q cQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, qNeg (qMulN r02Q (qSubN QInt.one r0Q)))]
      c00B := B.zero }
  else if Nat.beq idx 13 then
    { fTerms := [(0, 2, QInt.one), (0, 1, qNeg (qMulN r0Q dQ))]
      aTerms := [], bTerms := [], cTerms := []
      c00B := B.neg (B.mul (B.sub B.one r0B) cbB) }
  else if Nat.beq idx 14 then
    let qtr : QInt := ⟨1, 4⟩
    let odQ := qSubN QInt.one dQ
    let omB := B.sub B.one r0B
    let odB := B.sub B.one dB
    let c0B := B.scalePow2
      (B.sub (B.sub B.one (B.mul r0B odB))
             (B.mul omB (B.add (B.sub B.one (B.scalePow2 dB 1)) cbB))) (-2)
    { fTerms := [(2, 0, qtr), (1, 0, qMulN qtr (qNeg (qMulN r0Q cQ))),
                 (0, 2, qtr), (0, 1, qMulN qtr (qAddN (QInt.ofInt (-2)) (qMulN r0Q odQ)))]
      aTerms := [], bTerms := [], cTerms := [], c00B := c0B }
  else if Nat.beq idx 15 then
    let r02Q := qPow r0Q 2; let r03Q := qMulN r02Q r0Q
    let kQ := qMulN r02Q (qSubN QInt.one r0Q)
    let kB := B.mul (B.sq r0B) (B.sub B.one r0B)
    { fTerms := [(2, 0, QInt.one), (0, 2, r02Q), (1, 0, qNeg (qMulN r02Q cQ)),
                 (0, 1, qNeg (qMulN r03Q dQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, qNeg kQ)]
      c00B := B.neg (B.mul kB cbB) }
  else if Nat.beq idx 16 then
    let r02Q := qPow r0Q 2
    let kQ := qMulN r02Q (qSubN QInt.one r02Q)
    let kB := B.mul (B.sq r0B) (B.sub B.one (B.sq r0B))
    { fTerms := [(2, 0, QInt.one), (0, 2, r02Q)]
      aTerms := [], bTerms := []
      cTerms := [(2, qNeg kQ)]
      c00B := B.neg (B.mul kB cbB) }
  else if Nat.ble idx 21 then
    let j := Nat.sub idx 15
    let sQ := qSecSlope vLoQ vHiQ j
    let invDf : QInt := ⟨1, Base97Eval.dfactOddNat j⟩
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, qNeg sQ), (Nat.mul 2 j, invDf)]
      c00B := B.zero }
  else if Nat.beq idx 22 then
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, qSubN (qMulN (QInt.ofInt 6) vmQ) (qMulN (QInt.ofInt 2) (qPow bHiQ 2))),
                 (4, QInt.ofInt (-1))]
      c00B := B.zero }
  else if Nat.beq idx 23 then
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, qMulN (QInt.ofInt 2) vmQ), (4, QInt.ofInt (-1))]
      c00B := B.zero }
  else if Nat.beq idx 24 then
    let s3Q := qSecSlope vLoQ vHiQ 3
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, qNeg (qMulN (QInt.ofInt 2) s3Q)), (4, vLoQ), (6, ⟨-1, 15⟩)]
      c00B := B.zero }
  else if Nat.beq idx 25 then
    let s2Q := qSecSlope vLoQ vHiQ 2
    let c2Q := qSubN (qMulN (QInt.ofInt 6) (qPow vmQ 2))
                     (qMulN (qMulN ⟨8, 5⟩ (qPow bHiQ 2)) s2Q)
    let c4Q := qDivN (qSubN (qMulN (QInt.ofInt 8) (qPow bLoQ 2))
                            (qMulN (QInt.ofInt 15) vHiQ)) (QInt.ofInt 15)
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, c2Q), (4, c4Q), (6, ⟨1, 15⟩)]
      c00B := B.zero }
  else if Nat.ble idx 33 then
    let (zQ, b0Q, _) := coupledDY2Q bp idx
    let (zB, b0B, v0B) := Base97Eval.coupledDY2Spec bp idx
    let kQ := qMulN (qPow r0Q 3) (qSubN QInt.one r0Q)
    let kB := B.mul (B.powNat r0B 3) (B.sub B.one r0B)
    let z2Q := qPow zQ 2
    let z2B := B.sq zB
    let c0B := B.sub (B.neg (B.mul (B.sub B.one r0B) cbB))
                     (B.mul kB (B.add (B.mul (B.scalePow2 zB 1) (B.sub (B.mul b0B v0B) (B.mul v0B dB)))
                                      (B.mul z2B (B.sq vmB))))
    let c2Q := qNeg (qMulN kQ (qSubN (qMulN (qMulN (QInt.ofInt 2) zQ) (qSubN dQ b0Q))
                                     (qMulN (qMulN (QInt.ofInt 2) z2Q) vmQ)))
    let c4Q := qNeg (qMulN kQ z2Q)
    { fTerms := [(0, 2, QInt.one), (0, 1, qNeg (qMulN r0Q dQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, c2Q), (4, c4Q)]
      c00B := c0B }
  else if Nat.ble idx 37 then
    let zQ := coupledCY3Q idx
    let zB := Base97Eval.coupledCY3Z idx
    let r02Q := qPow r0Q 2
    let kQ := qMulN (qPow r0Q 5) (qSubN QInt.one r0Q)
    let kB := B.mul (B.powNat r0B 5) (B.sub B.one r0B)
    let z2Q := qPow zQ 2
    let z2B := B.sq zB
    let s3Q := qSecSlope vLoQ vHiQ 3
    let (_, i3B) := Base97Eval.secPowB bp 3
    let c0B := B.neg (B.mul (B.mul kB z2B) (B.mul (B.ofRat 3 2) i3B))
    let c2Q := qSubN (qNeg (qMulN r02Q (qSubN QInt.one r0Q)))
                     (qMulN (qMulN kQ z2Q) (qMulN ⟨3, 2⟩ s3Q))
    let c3Q := qNeg (qMulN kQ (qMulN (qMulN (QInt.ofInt 2) zQ) cQ))
    let c4Q := qMulN kQ (qAddN (qMulN (QInt.ofInt 2) zQ) (qMulN z2Q (qMulN ⟨9, 4⟩ vLoQ)))
    let c6Q := qNeg (qMulN (qMulN kQ z2Q) ⟨3, 4⟩)
    { fTerms := [(2, 0, QInt.one), (1, 0, qNeg (qMulN r02Q cQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, c2Q), (3, c3Q), (4, c4Q), (6, c6Q)]
      c00B := c0B }
  else if Nat.ble idx 49 then
    let off := Nat.sub idx 40
    let k := Base97Eval.hc40K (Nat.div off 2)
    let eB := Base97Eval.hcExpB bp k
    if Nat.beq (Nat.mod off 2) 0 then
      let vLoB := Base97Eval.rpow01Ball (B.scalePow2 (B.sub B.one bp.bLoB) (-1)) eB
      let vHiB := Base97Eval.rpow01Ball (B.scalePow2 (B.sub B.one bp.bHiB) (-1)) eB
      let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
      { fTerms := hcUVPolyQ k true
        aTerms := [], bTerms := [], cTerms := []
        c00B := B.sub (B.ofRat 1 (Nat.pow 2 k)) (B.mul mB dB) }
    else
      let vLoB := Base97Eval.rpow01Ball bp.bLoB eB
      let vHiB := Base97Eval.rpow01Ball bp.bHiB eB
      let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
      { fTerms := [(0, k, QInt.one)]
        aTerms := [], bTerms := [], cTerms := []
        c00B := B.neg (B.mul mB dB) }
  else if Nat.beq idx 50 then
    let r02Q := qPow r0Q 2; let r03Q := qMulN r02Q r0Q; let r05Q := qMulN r03Q r02Q
    let om2Q := qSubN QInt.one r02Q
    let kQ := qMulN r03Q om2Q
    let inv15 : QInt := ⟨1, 15⟩
    let s3Q := qSecSlope vLoQ vHiQ 3
    let c2Q := qNeg (qMulN kQ s3Q)
    let c3Q := qMulN inv15 (qNeg (qMulN (qMulN (QInt.ofInt 10) kQ) (qMulN vmQ cQ)))
    let c4Q := qMulN inv15 (qMulN (qMulN ⟨5, 2⟩ kQ) vmQ)
    let c5Q := qMulN inv15 (qNeg (qMulN r05Q cQ))
    let c6Q := qMulN inv15 (qNeg (qMulN QInt.half (qMulN (qMulN r0Q om2Q)
                 (qSubN (QInt.ofInt 2) (qMulN (QInt.ofInt 3) r02Q)))))
    { fTerms := [], aTerms := [(5, inv15)], bTerms := []
      cTerms := [(2, c2Q), (3, c3Q), (4, c4Q), (5, c5Q), (6, c6Q)]
      c00B := B.zero }
  else if Nat.beq idx 51 then
    let r02Q := qPow r0Q 2; let r03Q := qMulN r02Q r0Q; let r05Q := qMulN r03Q r02Q
    let om2Q := qSubN QInt.one r02Q
    let kQ := qMulN r03Q om2Q
    let inv15 : QInt := ⟨1, 15⟩
    let c2Q := qMulN (QInt.ofInt 3) (qMulN kQ (qPow vmQ 2))
    let c3Q := qMulN inv15 (qMulN (qMulN (QInt.ofInt 10) kQ) (qMulN vmQ cQ))
    let c4Q := qMulN inv15 (qNeg (qMulN (qMulN ⟨5, 2⟩ kQ) vmQ))
    let c5Q := qMulN inv15 (qMulN r05Q cQ)
    let c6Q := qMulN inv15 (qMulN QInt.half (qMulN (qMulN r0Q om2Q)
                 (qSubN (QInt.ofInt 2) (qMulN (QInt.ofInt 3) r02Q))))
    { fTerms := [], aTerms := [(5, qNeg inv15)], bTerms := []
      cTerms := [(2, c2Q), (3, c3Q), (4, c4Q), (5, c5Q), (6, c6Q)]
      c00B := B.zero }
  else if Nat.beq idx 52 then
    let r02Q := qPow r0Q 2; let r04Q := qPow r02Q 2
    let om2Q := qSubN QInt.one r02Q
    let k2Q := qMulN r02Q om2Q
    let hsQ := qMulN om2Q (qSubN QInt.one (qMulN (QInt.ofInt 3) r02Q))
    let inv3 : QInt := ⟨1, 3⟩
    let s2Q := qSecSlope vLoQ vHiQ 2
    let c2Q := qMulN inv3 (qSubN (qNeg (qMulN (QInt.ofInt 6) (qMulN k2Q (qMulN vmQ dQ))))
                                 (qMulN (QInt.ofInt 6) (qMulN k2Q (qMulN bHiQ s2Q))))
    let c4Q := qMulN inv3 (qSubN (qNeg (qMulN r04Q dQ)) (qMulN bmQ hsQ))
    { fTerms := [], aTerms := [], bTerms := [(4, inv3)]
      cTerms := [(2, c2Q), (4, c4Q)]
      c00B := B.zero }
  else if Nat.beq idx 53 then
    let r02Q := qPow r0Q 2; let r04Q := qPow r02Q 2
    let om2Q := qSubN QInt.one r02Q
    let k2Q := qMulN r02Q om2Q
    let hsQ := qMulN om2Q (qSubN QInt.one (qMulN (QInt.ofInt 3) r02Q))
    let inv3 : QInt := ⟨1, 3⟩
    let c2Q := qMulN inv3 (qAddN (qMulN (QInt.ofInt 6) (qMulN k2Q (qMulN vmQ dQ)))
                                 (qMulN (QInt.ofInt 12) (qMulN k2Q (qMulN bLoQ vmQ))))
    let c4Q := qMulN inv3 (qAddN (qMulN r04Q dQ) (qMulN bmQ hsQ))
    { fTerms := [], aTerms := [], bTerms := [(4, qNeg inv3)]
      cTerms := [(2, c2Q), (4, c4Q)]
      c00B := B.zero }
  else if Nat.beq idx 54 then
    let s2Q := qSecSlope vLoQ vHiQ 2
    let c2Q := qSubN (qMulN (QInt.ofInt 3) (qPow vmQ 2))
                     (qMulN (QInt.ofInt 2) (qMulN (qPow bHiQ 2) s2Q))
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, c2Q), (6, ⟨-1, 15⟩)]
      c00B := B.zero }
  else if Nat.ble idx 57 then
    let j := Nat.sub idx 51
    let cj := Base97Eval.chooseNat j 2
    let sjm1 := qSecSlope vLoQ vHiQ (Nat.sub j 1)
    let c2Q := qSubN (qMulN (QInt.ofNat j) (qPow vmQ (Nat.sub j 1)))
                     (qMulN (QInt.ofNat cj) (qMulN (qPow bHiQ 2) sjm1))
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, c2Q), (Nat.mul 2 j, ⟨-1, Base97Eval.dfactOddNat j⟩)]
      c00B := B.zero }
  else if Nat.ble idx 66 then
    let (z3Q, z5Q) := chaosZ3Z5Q idx
    let (z3B, z5B) := Base97Eval.chaosZ3Z5 idx
    let r02Q := qPow r0Q 2; let r03Q := qMulN r02Q r0Q
    let k3Q := qMulN (qPow r0Q 5) (qSubN QInt.one r0Q)
    let k5Q := qMulN (qPow r0Q 7) (qSubN QInt.one r03Q)
    let k3B := B.mul (B.powNat r0B 5) (B.sub B.one r0B)
    let k5B := B.mul (B.powNat r0B 7) (B.sub B.one (B.powNat r0B 3))
    let z32Q := qPow z3Q 2; let z52Q := qPow z5Q 2
    let z32B := B.sq z3B; let z52B := B.sq z5B
    let s3Q := qSecSlope vLoQ vHiQ 3
    let s5Q := qSecSlope vLoQ vHiQ 5
    let (_, i3B) := Base97Eval.secPowB bp 3
    let (_, i5B) := Base97Eval.secPowB bp 5
    let eaB := Base97Eval.eaB bp
    let c0B := B.add (B.neg (B.mul (B.mul k3B z32B) (B.mul (B.ofRat 3 2) i3B)))
                     (B.mul k5B (B.sub (B.add (B.mul (B.ofInt 30) (B.mul z5B i3B))
                                              (B.mul (B.scalePow2 z5B 1) eaB))
                                       (B.mul (B.ofInt 120) (B.mul z52B i5B))))
    let c2Q := qAddN (qSubN (qNeg (qMulN r02Q (qSubN QInt.one r0Q)))
                            (qMulN (qMulN k3Q z32Q) (qMulN ⟨3, 2⟩ s3Q)))
                     (qMulN k5Q (qSubN (qMulN (QInt.ofInt 30) (qMulN z5Q s3Q))
                                       (qMulN (QInt.ofInt 120) (qMulN z52Q s5Q))))
    let c3Q := qAddN (qNeg (qMulN k3Q (qMulN (qMulN (QInt.ofInt 2) z3Q) cQ)))
                     (qMulN k5Q (qMulN (QInt.ofInt 20) (qMulN z5Q (qMulN vmQ cQ))))
    let c4Q := qSubN (qMulN k3Q (qAddN (qMulN (QInt.ofInt 2) z3Q) (qMulN z32Q (qMulN ⟨9, 4⟩ vLoQ))))
                     (qMulN k5Q (qMulN (QInt.ofInt 5) (qMulN z5Q vmQ)))
    let c5Q := qNeg (qMulN k5Q (qMulN (QInt.ofInt 2) (qMulN z5Q cQ)))
    let c6Q := qSubN (qNeg (qMulN (qMulN k3Q z32Q) ⟨3, 4⟩))
                     (qMulN k5Q (qMulN (QInt.ofInt 3) z5Q))
    { fTerms := [(2, 0, QInt.one), (1, 0, qNeg (qMulN r02Q cQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, c2Q), (3, c3Q), (4, c4Q), (5, c5Q), (6, c6Q)]
      c00B := c0B }
  else if Nat.ble idx 96 then
    let wMinB := Base97Eval.rowWMinB bp
    let bHi2B := B.sq bp.bHiB
    let c0B := Base97Eval.khintchineC0B bHi2B wMinB
    let (sRP, capB) :=
      if Nat.ble idx 82 then (Base97Eval.tsRat (Nat.sub idx 76), c0B)
      else if Nat.ble idx 89 then (Base97Eval.tsRat (Nat.sub idx 83), Base97Eval.khintchineRefCapB c0B)
      else (Base97Eval.tsRat (Nat.sub idx 90), Base97Eval.khintchineSteinCapB bHi2B wMinB c0B)
    let aQ := qSubN (qMulN ⟨3, 2⟩ (rpToQ sRP)) ⟨399, 500⟩
    let aB := B.sub (B.mul (B.ofRat 3 2) (Base97Eval.qToB sRP)) Base97Eval.kappaB
    let dCoeffB := B.sub aB capB
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(2, aQ)]
      c00B := B.mul (B.mul dCoeffB bSumB) dB }
  else if Nat.ble idx 102 then
    let eB := Base97Eval.rhcExpB bp
    if Nat.beq idx 99 then
      let vLoB := B.neg (Base97Eval.rpow01Ball (B.scalePow2 (B.sub B.one bp.bLoB) (-1)) eB)
      let vHiB := B.neg (Base97Eval.rpow01Ball (B.scalePow2 (B.sub B.one bp.bHiB) (-1)) eB)
      let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
      { fTerms := [], aTerms := [], bTerms := [], cTerms := []
        c00B := B.neg (B.mul mB dB), wU := QInt.one }
    else if Nat.beq idx 100 then
      let vLoB := B.neg (Base97Eval.rpow01Ball bp.bLoB eB)
      let vHiB := B.neg (Base97Eval.rpow01Ball bp.bHiB eB)
      let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
      { fTerms := [], aTerms := [], bTerms := [], cTerms := []
        c00B := B.neg (B.mul mB dB), wB := QInt.one }
    else if Nat.beq idx 101 then
      let vLoB := B.neg (Base97Eval.rpow01Ball (B.sub B.one bp.bLoB) eB)
      let vHiB := B.neg (Base97Eval.rpow01Ball (B.sub B.one bp.bHiB) eB)
      let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
      { fTerms := [], aTerms := [], bTerms := [], cTerms := []
        c00B := B.neg (B.mul mB dB), wOB := QInt.one }
    else
      let vLoB := B.neg (Base97Eval.rpow01Ball (B.scalePow2 (B.add B.one bp.bLoB) (-1)) eB)
      let vHiB := B.neg (Base97Eval.rpow01Ball (B.scalePow2 (B.add B.one bp.bHiB) (-1)) eB)
      let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
      { fTerms := [], aTerms := [], bTerms := [], cTerms := []
        c00B := B.neg (B.mul mB dB), wV := QInt.one }
  else if Nat.ble idx 106 then
    let k := Base97Eval.hcCompK (Nat.sub idx 103)
    let eB := Base97Eval.hcExpB bp k
    let vLoB := Base97Eval.rpow01Ball (B.sub B.one bp.bLoB) eB
    let vHiB := Base97Eval.rpow01Ball (B.sub B.one bp.bHiB) eB
    let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
    { fTerms := binomOnePlusQ k true
      aTerms := [], bTerms := [], cTerms := []
      c00B := B.sub B.one (B.mul mB dB) }
  else if Nat.ble idx 110 then
    let k := Base97Eval.hcCompK (Nat.sub idx 107)
    let eB := Base97Eval.hcExpB bp k
    let vLoB := Base97Eval.rpow01Ball (B.scalePow2 (B.add B.one bp.bLoB) (-1)) eB
    let vHiB := Base97Eval.rpow01Ball (B.scalePow2 (B.add B.one bp.bHiB) (-1)) eB
    let (mB, _) := Base97Eval.secLinB bp vLoB vHiB
    { fTerms := hcUVPolyQ k false
      aTerms := [], bTerms := [], cTerms := []
      c00B := B.sub (B.ofRat 1 (Nat.pow 2 k)) (B.mul mB dB) }
  else
    let k := Base97Eval.hcFullK (Nat.sub idx 111)
    { fTerms := hcFPolyQ k r0Q
      aTerms := [], bTerms := [], cTerms := []
      c00B := B.ofRat 1 (Nat.pow 2 k) }

/-! ## 4. Auxiliary Cut Specifications: Fourier (`98, 115..132`), `weven`, `ep3`, and `lorenz` -/

/-- Exact objective selector matching `YuQ9.Cert.FourierEval.FourierObj`. -/
inductive FourierObjKind where
  | w1d
  | coupled (m : RatPair)
  deriving Repr, DecidableEq

/-- One global 2D affine Fourier cut on `[bLo, bHi] × [vLo, vHi]`. -/
structure FourierCutEntry where
  bLo   : RatPair
  bHi   : RatPair
  vLo   : RatPair
  vHi   : RatPair
  obj   : FourierObjKind
  uGlob : RatPair
  gB    : RatPair
  gV    : RatPair
  deriving Repr, DecidableEq

/-- One `fourier_w1d` box exclusion entry on `[bLo, bHi] × [vLo, vHi]`. -/
structure FourierExclEntry where
  bLo : RatPair
  bHi : RatPair
  vLo : RatPair
  vHi : RatPair
  deriving Repr, DecidableEq

/-- One active Fourier row usage (`98, 115..132`) referencing `cutIdx` in the cover's cut table. -/
structure FourierRowUse where
  rowIdx : Nat
  w      : RatPair
  cutIdx : Nat
  deriving Repr

/-- The 5 coupled `(W₁(d), E[Y⁴])` slopes matching `exact_fourier_w1d.EY4_SLOPES`. -/
def ey4SlopeRP : Nat → RatPair
  | 0 => (2, 5)
  | 1 => (4, 5)
  | 2 => (7, 5)
  | 3 => (11, 5)
  | _ => (7, 2)

/-- Expected `FourierObjKind` for Fourier row index `rowIdx ∈ {98, 115..132}`. -/
def fourierRowExpectedObj (rowIdx : Nat) : Option FourierObjKind :=
  if bor (Nat.beq rowIdx 98) (bor (Nat.beq rowIdx 115) (Nat.beq rowIdx 116)) then
    some .w1d
  else if Nat.beq rowIdx 117 then
    some (.coupled (0, 1))
  else if band (Nat.ble 118 rowIdx) (Nat.ble rowIdx 132) then
    some (.coupled (ey4SlopeRP (Nat.div (Nat.sub rowIdx 118) 3)))
  else
    none

/-- Exact rational equality of two `FourierObjKind`s. -/
def fourierObjEq : FourierObjKind → FourierObjKind → Bool
  | .w1d, .w1d => true
  | .coupled m1, .coupled m2 => Base97Eval.qEq m1 m2
  | _, _ => false

/-- Validate a `FourierRowUse` against `bp` and `fTable`, returning the resolved `FourierCutEntry`. -/
def lookupFourierCut (bp : BoxParams) (fTable : List FourierCutEntry) (u : FourierRowUse) :
    Option FourierCutEntry :=
  match fourierRowExpectedObj u.rowIdx, listGet? fTable u.cutIdx with
  | some expObj, some e =>
    let ok :=
      band (Base97Eval.qLe (0, 1) u.w)
      (band (Base97Eval.qEq e.bLo bp.bLo)
      (band (Base97Eval.qEq e.bHi bp.bHi)
      (band (Base97Eval.qEq e.vLo bp.vLo)
      (band (Base97Eval.qEq e.vHi bp.vHi)
      (band (fourierObjEq e.obj expObj)
      (band (Base97Eval.qValid e.uGlob)
      (band (Base97Eval.qValid e.gB) (Base97Eval.qValid e.gV))))))))
    bsel ok (some e) none
  | _, _ => none

/-- Exact separable polynomial + `Ball96` constant of a validated Fourier row (`98, 115..132`). -/
def fourierRowExactPoly (bp : BoxParams) (rowIdx : Nat) (e : FourierCutEntry) (st : SrcState) :
    DualPolyAcc :=
  let dQ := srcDQ st; let dB := st.dB
  let r0Q := rpToQ bp.r0; let r02Q := qPow r0Q 2; let r04Q := qPow r02Q 2
  let bLoQ := rpToQ bp.bLo; let bHiQ := rpToQ bp.bHi
  let vLoQ := rpToQ bp.vLo; let vHiQ := rpToQ bp.vHi
  let bSumQ := qAddN bLoQ bHiQ
  let vSumQ := qAddN vLoQ vHiQ
  let gBQ := rpToQ e.gB; let gVQ := rpToQ e.gV
  let mWQ := qAddN (qMulN (qSubN QInt.one r04Q) bSumQ) r04Q
  let mTiltQ := qMulN (qSubN QInt.one r02Q) bSumQ
  let mDbQ := qAddN (qMulN (qSubN QInt.one r02Q) bSumQ) r02Q
  if Nat.beq rowIdx 98 then
    let cfac := qSubN r02Q r04Q
    let dCoeff := qAddN (qNeg mWQ) (qMulN cfac gBQ)
    { fTerms := [(0, 2, QInt.one)], aTerms := [], bTerms := []
      cTerms := [(2, qMulN cfac gVQ)]
      c00B := B.mul (qIntToB dCoeff) dB }
  else if Nat.beq rowIdx 115 then
    let cfac := qMulN r02Q (qSubN QInt.one r0Q)
    let dCoeff := qAddN (qNeg mTiltQ) (qMulN cfac gBQ)
    { fTerms := [(0, 2, QInt.one), (0, 1, qNeg (qMulN r02Q dQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, qMulN cfac gVQ)]
      c00B := B.mul (qIntToB dCoeff) dB }
  else if Nat.beq rowIdx 116 then
    let cfac := qSubN r0Q r02Q
    let dCoeff := qAddN (qNeg mDbQ) (qMulN cfac gBQ)
    { fTerms := [(0, 1, dQ)], aTerms := [], bTerms := []
      cTerms := [(2, qMulN cfac gVQ)]
      c00B := B.mul (qIntToB dCoeff) dB }
  else if Nat.beq rowIdx 117 then
    { fTerms := [], aTerms := [], bTerms := []
      cTerms := [(4, QInt.one), (2, qAddN (qMulN (QInt.ofInt (-3)) vSumQ) gVQ)]
      c00B := B.mul (qIntToB gBQ) dB }
  else
    let off0 := Nat.sub rowIdx 118
    let kS := Nat.div off0 3
    let sub := Nat.mod off0 3
    let mSQ := rpToQ (ey4SlopeRP kS)
    let y2Coeff := qAddN (qMulN (QInt.ofInt (-3)) vSumQ) gVQ
    if Nat.beq sub 0 then
      let α := qDivN (qMulN r02Q (qSubN QInt.one r0Q)) mSQ
      let dCoeff := qAddN (qNeg mTiltQ) (qMulN α gBQ)
      { fTerms := [(0, 2, QInt.one), (0, 1, qNeg (qMulN r02Q dQ))]
        aTerms := [], bTerms := []
        cTerms := [(4, α), (2, qMulN α y2Coeff)]
        c00B := B.mul (qIntToB dCoeff) dB }
    else if Nat.beq sub 1 then
      let α := qDivN (qSubN r02Q r04Q) mSQ
      let dCoeff := qAddN (qNeg mWQ) (qMulN α gBQ)
      { fTerms := [(0, 2, QInt.one)]
        aTerms := [], bTerms := []
        cTerms := [(4, α), (2, qMulN α y2Coeff)]
        c00B := B.mul (qIntToB dCoeff) dB }
    else
      let α := qDivN (qSubN r0Q r02Q) mSQ
      let dCoeff := qAddN (qNeg mDbQ) (qMulN α gBQ)
      { fTerms := [(0, 1, dQ)]
        aTerms := [], bTerms := []
        cTerms := [(4, α), (2, qMulN α y2Coeff)]
        c00B := B.mul (qIntToB dCoeff) dB }

/-- `Ball96` RHS upper bound of a validated Fourier row (`98, 115..132`) uniformly over `r ∈ [0, r0]`. -/
def fourierRowRhsB (bp : BoxParams) (rowIdx : Nat) (e : FourierCutEntry) : B :=
  let r0B := bp.r0B; let r02B := B.sq r0B; let r04B := B.sq r02B
  let bProdB := B.mul bp.bLoB bp.bHiB
  let vProdB := B.mul bp.vLoB bp.vHiB
  let uB := Base97Eval.qToB e.uGlob
  let gBB := Base97Eval.qToB e.gB; let gVB := Base97Eval.qToB e.gV
  let shiftB := B.add (B.mul gBB bp.bLoB) (B.mul gVB bp.vLoB)
  if Nat.beq rowIdx 98 then
    B.add (B.neg (B.mul (B.sub B.one r04B) bProdB))
          (B.mul (B.sub r02B r04B) (B.add uB shiftB))
  else if Nat.beq rowIdx 115 then
    B.add (B.neg (B.mul (B.sub B.one r02B) bProdB))
          (B.mul (B.mul r02B (B.sub B.one r0B)) (B.add uB shiftB))
  else if Nat.beq rowIdx 116 then
    B.add (B.neg (B.mul (B.sub B.one r02B) bProdB))
          (B.mul (B.sub r0B r02B) (B.add uB shiftB))
  else if Nat.beq rowIdx 117 then
    B.add (B.add (B.mul (B.ofInt (-3)) vProdB) uB) shiftB
  else
    let off0 := Nat.sub rowIdx 118
    let kS := Nat.div off0 3
    let sub := Nat.mod off0 3
    let mSB := Base97Eval.qToB (ey4SlopeRP kS)
    let rhsBase := B.add (B.add uB (B.mul (B.ofInt (-3)) vProdB)) shiftB
    if Nat.beq sub 0 then
      let αB := B.div (B.mul r02B (B.sub B.one r0B)) mSB
      B.add (B.neg (B.mul (B.sub B.one r02B) bProdB)) (B.mul αB rhsBase)
    else if Nat.beq sub 1 then
      let αB := B.div (B.sub r02B r04B) mSB
      B.add (B.neg (B.mul (B.sub B.one r04B) bProdB)) (B.mul αB rhsBase)
    else
      let αB := B.div (B.sub r0B r02B) mSB
      B.add (B.neg (B.mul (B.sub B.one r02B) bProdB)) (B.mul αB rhsBase)

/-- Optional even-degree spectral cap cut (`weven`) on a certified leaf. -/
structure WevenLeafSpec where
  sigma : RatPair
  w1    : RatPair
  w2    : RatPair
  w3    : RatPair
  deriving Repr

/-- Exact polynomial + `Ball96` constant of the three `weven` spectral rows. -/
def wevenExactPoly (bp : BoxParams) (wev : WevenLeafSpec) (st : SrcState) (acc : DualPolyAcc) :
    DualPolyAcc :=
  let cQ := srcCQ st; let dB := st.dB
  let r0Q := rpToQ bp.r0; let r02Q := qPow r0Q 2; let r03Q := qMulN r02Q r0Q
  let r04Q := qPow r02Q 2; let r06Q := qMulN r04Q r02Q
  let r0B := bp.r0B
  let p1 : DualPolyAcc :=
    { fTerms := [(2, 0, QInt.one)], aTerms := [], bTerms := []
      cTerms := [(2, qNeg (qSubN r02Q r06Q))]
      c00B := B.mul (B.powNat r0B 6) dB }
  let p2 : DualPolyAcc :=
    { fTerms := [(1, 0, cQ)], aTerms := [], bTerms := []
      cTerms := [(2, qNeg (qSubN r0Q r03Q))]
      c00B := B.mul (B.powNat r0B 3) dB }
  let p3 : DualPolyAcc :=
    { fTerms := [(2, 0, QInt.one), (1, 0, qNeg (qMulN r03Q cQ))]
      aTerms := [], bTerms := []
      cTerms := [(2, qNeg (qSubN r02Q r04Q))]
      c00B := B.zero }
  let a1 := bsel (intBeq wev.w1.1 0) acc (DualPolyAcc.addScaled (rpToQ wev.w1) (Base97Eval.qToB wev.w1) acc p1)
  let a2 := bsel (intBeq wev.w2.1 0) a1  (DualPolyAcc.addScaled (rpToQ wev.w2) (Base97Eval.qToB wev.w2) a1 p2)
  bsel (intBeq wev.w3.1 0) a2 (DualPolyAcc.addScaled (rpToQ wev.w3) (Base97Eval.qToB wev.w3) a2 p3)

/-- Validate `weven` parameters and compute its `Ball96` RHS upper bound via `wevenCapBall`. -/
def wevenEvalRhsB (bp : BoxParams) (wev : WevenLeafSpec) : Bool × B :=
  let ok :=
    band (Base97Eval.qLt (0, 1) wev.sigma)
    (band (Base97Eval.qLe (0, 1) wev.w1)
    (band (Base97Eval.qLe (0, 1) wev.w2) (Base97Eval.qLe (0, 1) wev.w3)))
  let sigB := Base97Eval.qToB wev.sigma
  let alphaB := Base97Eval.peanoSteinAlphaBall bp.bHiB bp.vLoB
  let wevB := Base97Eval.wevenCapBall bp.bLoB bp.bHiB bp.vLoB bp.vHiB sigB alphaB
  let r1 := B.mul (Base97Eval.qToB wev.w1) (Base97Eval.wevenRow1RhsBall bp.r0B wevB)
  let r2 := B.mul (Base97Eval.qToB wev.w2) (Base97Eval.wevenRow2RhsBall bp.r0B wevB)
  let r3 := B.mul (Base97Eval.qToB wev.w3) (Base97Eval.wevenRow3RhsBall bp.r0B wevB)
  (band ok wevB.ok, B.add (B.add r1 r2) r3)

/-- Active Lorenz channel selector (ready for interior leaves; empty on exterior covers). -/
inductive LorenzChan where
  | b
  | oneSubB
  | u
  | v
  | f
  deriving Repr, DecidableEq

/-- One active Lorenz hinge cut (`ch`, threshold `tau ∈ (0, 1)`, weight `w ≥ 0`, certified RHS `rhs`). -/
structure LorenzCutUse where
  ch  : LorenzChan
  tau : RatPair
  w   : RatPair
  rhs : RatPair
  deriving Repr

/-- Expected affine hinge forms `(c0, ca, cb, wEff)` representing `wEff * max(0, c0 + ca*a + cb*b)`. -/
def lorenzExpectedHinges (r0 : QInt) (u : LorenzCutUse) : List (QInt × QInt × QInt × QInt) :=
  let tau := rpToQ u.tau
  let w := rpToQ u.w
  let w2 := qMulN QInt.half w
  let w4 := qMulN ⟨1, 4⟩ w
  let halfSubTau := qSubN QInt.half tau
  let halfR0 := qMulN QInt.half r0
  match u.ch with
  | .b       => [(qNeg tau, QInt.zero, QInt.one, w)]
  | .oneSubB => [(qSubN QInt.one tau, QInt.zero, QInt.ofInt (-1), w)]
  | .u       => [(halfSubTau, QInt.half, QInt.ofInt (-1) |> qMulN QInt.half, w2),
                 (halfSubTau, qNeg QInt.half, qNeg QInt.half, w2)]
  | .v       => [(halfSubTau, QInt.half, QInt.half, w2),
                 (halfSubTau, qNeg QInt.half, QInt.half, w2)]
  | .f       => [(halfSubTau, QInt.half, halfR0, w4),
                 (halfSubTau, qNeg QInt.half, qNeg halfR0, w4),
                 (halfSubTau, QInt.half, qNeg halfR0, w4),
                 (halfSubTau, qNeg QInt.half, halfR0, w4)]

/-! ## 5. Exact Polynomial / Hinge / EP3 / RHC Comparison Against `Poly3DSpec` -/

/-- Check every monomial in `L : List (Nat × Nat × QInt)` has `1 ≤ ia + ib ≤ 8` and `q.valid`. -/
def biKeyOk (p : Nat × Nat × QInt) : Bool :=
  let s := Nat.add p.1 p.2.1
  band (Nat.ble 1 s) (band (Nat.ble s 8) p.2.2.valid)

/-- Check every monomial in `L : List (Nat × QInt)` has `1 ≤ iy ≤ maxDeg` and `q.valid`. -/
def uniKeyOk (maxDeg : Nat) (p : Nat × QInt) : Bool :=
  band (Nat.ble 1 p.1) (band (Nat.ble p.1 maxDeg) p.2.valid)

/-- Check every `spec.fTerms` monomial has `ia + ib ≤ 8`. -/
def specBiKeyOk (p : Nat × Nat × Int) : Bool :=
  Nat.ble (Nat.add p.1 p.2.1) 8

/-- Check every `spec.{a,b,c}Terms` monomial has `1 ≤ iy ≤ maxDeg` (or `0 ≤ iy ≤ maxDeg` for `cTerms`). -/
def specUniKeyOk (minDeg maxDeg : Nat) (p : Nat × Int) : Bool :=
  band (Nat.ble minDeg p.1) (Nat.ble p.1 maxDeg)

/-- Sum `QInt` coefficients matching `(ia, ib)` in `L`. -/
def sumBiQ (ia ib : Nat) : List (Nat × Nat × QInt) → QInt → QInt
  | [], acc => acc
  | (i, j, q) :: rest, acc =>
    let acc' := bsel (band (Nat.beq i ia) (Nat.beq j ib)) (DualPolyAcc.addQSkipZero acc q) acc
    sumBiQ ia ib rest acc'

/-- Sum `Int` numerators matching `(ia, ib)` in `spec.fTerms`. -/
def sumBiSpec (ia ib : Nat) : List (Nat × Nat × Int) → Int → Int
  | [], acc => acc
  | (i, j, c) :: rest, acc =>
    let acc' := bsel (band (Nat.beq i ia) (Nat.beq j ib)) (Int.add acc c) acc
    sumBiSpec ia ib rest acc'

/-- Sum `QInt` coefficients matching `iy` in `L`. -/
def sumUniQ (iy : Nat) : List (Nat × QInt) → QInt → QInt
  | [], acc => acc
  | (k, q) :: rest, acc =>
    let acc' := bsel (Nat.beq k iy) (DualPolyAcc.addQSkipZero acc q) acc
    sumUniQ iy rest acc'

/-- Sum `Int` numerators matching `iy` in `spec.{a,b,c}Terms`. -/
def sumUniSpec (iy : Nat) : List (Nat × Int) → Int → Int
  | [], acc => acc
  | (k, c) :: rest, acc =>
    let acc' := bsel (Nat.beq k iy) (Int.add acc c) acc
    sumUniSpec iy rest acc'

/-- Check `q == specNum / denP` via exact cross-multiplication (avoiding `gcd` with large `denP`). -/
def qEqIntDiv (q : QInt) (specNum : Int) (denP : Nat) : Bool :=
  band q.valid
    (band (Nat.blt 0 denP)
          (intBeq (Int.mul q.n (Int.ofNat denP)) (Int.mul specNum (Int.ofNat q.d))))

/-- Check all non-constant bivariate slots `1 ≤ ia + ib ≤ 8` match `spec.fTerms / spec.denP`. -/
def checkBiSlotsAux (accL : List (Nat × Nat × QInt)) (specL : List (Nat × Nat × Int)) (denP : Nat)
    (ia : Nat) : Nat → Bool
  | 0 =>
    bsel (Nat.beq ia 0) true
      (qEqIntDiv (sumBiQ ia 0 accL QInt.zero) (sumBiSpec ia 0 specL 0) denP)
  | ib + 1 =>
    band (qEqIntDiv (sumBiQ ia (ib + 1) accL QInt.zero) (sumBiSpec ia (ib + 1) specL 0) denP)
         (checkBiSlotsAux accL specL denP ia ib)

def checkBiAllLoop (accL : List (Nat × Nat × QInt)) (specL : List (Nat × Nat × Int)) (denP : Nat) :
    Nat → Bool
  | 0 => checkBiSlotsAux accL specL denP 0 8
  | ia + 1 =>
    band (checkBiSlotsAux accL specL denP (ia + 1) (Nat.sub 8 (ia + 1)))
         (checkBiAllLoop accL specL denP ia)

/-- Check all non-constant bivariate terms of `accL` match `specL / denP`. -/
def checkBiMatch (accL : List (Nat × Nat × QInt)) (specL : List (Nat × Nat × Int)) (denP : Nat) : Bool :=
  band (Nat.blt 0 denP)
  (band (accL.all biKeyOk)
  (band (specL.all specBiKeyOk)
        (checkBiAllLoop accL specL denP 8)))

/-- Check all univariate slots `1 ≤ iy ≤ deg` match `specL / denP`. -/
def checkUniSlotsLoop (accL : List (Nat × QInt)) (specL : List (Nat × Int)) (denP : Nat) :
    Nat → Bool
  | 0 => true
  | iy + 1 =>
    band (qEqIntDiv (sumUniQ (iy + 1) accL QInt.zero) (sumUniSpec (iy + 1) specL 0) denP)
         (checkUniSlotsLoop accL specL denP iy)

def checkUniMatch (minSpecDeg maxDeg : Nat) (accL : List (Nat × QInt)) (specL : List (Nat × Int))
    (denP : Nat) : Bool :=
  band (Nat.blt 0 denP)
  (band (accL.all (uniKeyOk maxDeg))
  (band (specL.all (specUniKeyOk minSpecDeg maxDeg))
        (checkUniSlotsLoop accL specL denP maxDeg)))

/-- Check `spec.ep3s` matches `ep3 : List (RatPair × RatPair)` lockstep. -/
def checkEp3Match : List (RatPair × RatPair) → List Ep3Spec → Bool
  | [], [] => true
  | (t, w) :: es, sp :: sps =>
    band (YuQ9.Cert.qEq (rpToQ t) (ratQToQ sp.t))
    (band (YuQ9.Cert.qEq (rpToQ w) ⟨sp.wNum, sp.wDen⟩)
          (checkEp3Match es sps))
  | _, _ => false

/-- Check one `HingeSpec` matches expected `(c0, ca, cb, wEff)` via exact rational scaling
`wSpec * (line.c0, line.ca, line.cb) = wEff * (c0, ca, cb)` with `wSpec ≥ 0`. -/
def checkOneHinge (exp : QInt × QInt × QInt × QInt) (h : HingeSpec) : Bool :=
  let (c0, ca, cb, wEff) := exp
  let wSp : QInt := ⟨h.wNum, h.wDen⟩
  band (YuQ9.Cert.qLe QInt.zero wSp)
  (band (YuQ9.Cert.qEq (qMulN wSp (QInt.ofInt h.line.c0)) (qMulN wEff c0))
  (band (YuQ9.Cert.qEq (qMulN wSp (QInt.ofInt h.line.ca)) (qMulN wEff ca))
        (YuQ9.Cert.qEq (qMulN wSp (QInt.ofInt h.line.cb)) (qMulN wEff cb))))

def checkHingeList : List (QInt × QInt × QInt × QInt) → List HingeSpec → Bool
  | [], [] => true
  | e :: es, h :: hs => band (checkOneHinge e h) (checkHingeList es hs)
  | _, _ => false

def expandLorenzHinges (r0 : QInt) : List LorenzCutUse → List (QInt × QInt × QInt × QInt)
  | [] => []
  | u :: us =>
    bsel (intBeq u.w.1 0) (expandLorenzHinges r0 us)
      (List.append (lorenzExpectedHinges r0 u) (expandLorenzHinges r0 us))

/-- Accumulate the 6 canonical `√·`-RHC channel weights `(u1, u2, b, 1-b, v1, v2)` from `spec.rhcs`. -/
structure RhcWeights6 where
  wU1 : QInt := QInt.zero
  wU2 : QInt := QInt.zero
  wB  : QInt := QInt.zero
  wOB : QInt := QInt.zero
  wV1 : QInt := QInt.zero
  wV2 : QInt := QInt.zero

def lineEq (L : LineI) (c0 ca cb : Int) : Bool :=
  band (intBeq L.c0 c0) (band (intBeq L.ca ca) (intBeq L.cb cb))

def accumSpecRhcs : List RhcSpec → RhcWeights6 → Bool × RhcWeights6
  | [], acc => (true, acc)
  | r :: rs, acc =>
    let wQ : QInt := ⟨r.wNum, r.wDen⟩
    if bnot wQ.valid then (false, acc)
    else if band (Nat.beq r.rDen 2) (lineEq r.line 1 1 (-1)) then
      accumSpecRhcs rs { acc with wU1 := DualPolyAcc.addQSkipZero acc.wU1 wQ }
    else if band (Nat.beq r.rDen 2) (lineEq r.line 1 (-1) (-1)) then
      accumSpecRhcs rs { acc with wU2 := DualPolyAcc.addQSkipZero acc.wU2 wQ }
    else if band (Nat.beq r.rDen 1) (lineEq r.line 0 0 1) then
      accumSpecRhcs rs { acc with wB := DualPolyAcc.addQSkipZero acc.wB wQ }
    else if band (Nat.beq r.rDen 1) (lineEq r.line 1 0 (-1)) then
      accumSpecRhcs rs { acc with wOB := DualPolyAcc.addQSkipZero acc.wOB wQ }
    else if band (Nat.beq r.rDen 2) (lineEq r.line 1 1 1) then
      accumSpecRhcs rs { acc with wV1 := DualPolyAcc.addQSkipZero acc.wV1 wQ }
    else if band (Nat.beq r.rDen 2) (lineEq r.line 1 (-1) 1) then
      accumSpecRhcs rs { acc with wV2 := DualPolyAcc.addQSkipZero acc.wV2 wQ }
    else (false, acc)

/-- Check `spec.rhcs` matches `acc`'s exact RHC channel weights `(wU/2, wU/2, wB, wOB, wV/2, wV/2)`. -/
def checkRhcMatch (acc : DualPolyAcc) (rhcs : List RhcSpec) : Bool :=
  match accumSpecRhcs rhcs {} with
  | (false, _) => false
  | (true, rw) =>
    let wUHalf := qMulN QInt.half acc.wU
    let wVHalf := qMulN QInt.half acc.wV
    band (YuQ9.Cert.qEq rw.wU1 wUHalf)
    (band (YuQ9.Cert.qEq rw.wU2 wUHalf)
    (band (YuQ9.Cert.qEq rw.wB  acc.wB)
    (band (YuQ9.Cert.qEq rw.wOB acc.wOB)
    (band (YuQ9.Cert.qEq rw.wV1 wVHalf)
          (YuQ9.Cert.qEq rw.wV2 wVHalf)))))

/-- Exact `Ball96` enclosure of `spec`'s constant term `(sumBiSpec 0 0 fTerms + sumUniSpec 0 cTerms) / denP`. -/
def specConstB (spec : Poly3DSpec) : B :=
  let cNum := Int.add (sumBiSpec 0 0 spec.fTerms 0) (sumUniSpec 0 spec.cTerms 0)
  bsel (Nat.blt 0 spec.denP) (B.ofRat cNum spec.denP) ⟨0, 0, false⟩

/-! ## 6. Complete Leaf Bridge & Expectation Gap Checker -/

/-- Complete dual certificate payload for one certified 3D leaf. -/
structure CertLeafData where
  lid     : Nat
  box     : Box3D
  eqs     : List (Nat × RatPair)
  lam     : List (Nat × RatPair)
  fourier : List FourierRowUse := []
  weven   : Option WevenLeafSpec := none
  ep3     : List (RatPair × RatPair) := []
  lorenz  : List LorenzCutUse := []

def foldEqsExact (bp : BoxParams) (st : SrcState) :
    List (Nat × RatPair) → DualPolyAcc → Bool × DualPolyAcc
  | [], acc => (true, acc)
  | (j, q) :: rest, acc =>
    let okJ := band (Nat.ble j 4) (Base97Eval.qValid q)
    if bnot okJ then (false, acc)
    else
      let acc' := DualPolyAcc.addScaled (rpToQ q) (Base97Eval.qToB q) acc (eqExactPoly bp j st)
      foldEqsExact bp st rest acc'

def foldRowsExact (bp : BoxParams) (st : SrcState) :
    List (Nat × RatPair) → DualPolyAcc → Bool × DualPolyAcc
  | [], acc => (true, acc)
  | (idx, q) :: rest, acc =>
    let okR := band (Base97Eval.isRowAllowed bp idx) (Base97Eval.qLe (0, 1) q)
    if bnot okR then (false, acc)
    else
      let acc' := DualPolyAcc.addScaled (rpToQ q) (Base97Eval.qToB q) acc (rowExactPoly bp idx st)
      foldRowsExact bp st rest acc'

def foldFourierExact (bp : BoxParams) (fTable : List FourierCutEntry) (st : SrcState) :
    List FourierRowUse → DualPolyAcc → Bool × DualPolyAcc
  | [], acc => (true, acc)
  | u :: rest, acc =>
    match lookupFourierCut bp fTable u with
    | none => (false, acc)
    | some e =>
      let acc' := DualPolyAcc.addScaled (rpToQ u.w) (Base97Eval.qToB u.w) acc
                    (fourierRowExactPoly bp u.rowIdx e st)
      foldFourierExact bp fTable st rest acc'

def foldFourierRhs (bp : BoxParams) (fTable : List FourierCutEntry) :
    List FourierRowUse → B → Bool × B
  | [], acc => (true, acc)
  | u :: rest, acc =>
    match lookupFourierCut bp fTable u with
    | none => (false, acc)
    | some e =>
      let acc' := B.add acc (B.mul (Base97Eval.qToB u.w) (fourierRowRhsB bp u.rowIdx e))
      foldFourierRhs bp fTable rest acc'

def foldEp3Rhs (bp : BoxParams) : List (RatPair × RatPair) → B → Bool × B
  | [], acc => (true, acc)
  | (t, w) :: rest, acc =>
    let ok := band (Base97Eval.qLt (0, 1) t) (Base97Eval.qLe (0, 1) w)
    if bnot ok then (false, acc)
    else
      let acc' := B.add acc (B.mul (Base97Eval.qToB w)
                    (Base97Eval.ep3RhsBall (Base97Eval.qToB t) bp.vHiB))
      foldEp3Rhs bp rest acc'

def foldLorenzRhs : List LorenzCutUse → B → Bool × B
  | [], acc => (true, acc)
  | u :: rest, acc =>
    let ok :=
      band (Base97Eval.qLt (0, 1) u.tau)
      (band (Base97Eval.qLt u.tau (1, 1))
      (band (Base97Eval.qLe (0, 1) u.w) (Base97Eval.qValid u.rhs)))
    if bnot ok then (false, acc)
    else
      let acc' := B.add acc (B.mul (Base97Eval.qToB u.w) (Base97Eval.qToB u.rhs))
      foldLorenzRhs rest acc'

/-- Check one discrete source state `st ∈ {cm1, c0, cp1}` against `spec : Poly3DSpec`,
returning `(ok, diffB)` where `diffB` encloses `spec_c00 - dual_c00(st)`. -/
def checkStateBridge (bp : BoxParams) (fTable : List FourierCutEntry) (lf : CertLeafData)
    (st : SrcState) (spec : Poly3DSpec) : Bool × B :=
  let initAcc := negSectionObjF9Poly (rpToQ bp.r0)
  match foldEqsExact bp st lf.eqs initAcc with
  | (false, _) => (false, ⟨0, 0, false⟩)
  | (true, acc1) =>
    match foldRowsExact bp st lf.lam acc1 with
    | (false, _) => (false, ⟨0, 0, false⟩)
    | (true, acc2) =>
      match foldFourierExact bp fTable st lf.fourier acc2 with
      | (false, _) => (false, ⟨0, 0, false⟩)
      | (true, acc3) =>
        let acc4 := match lf.weven with
          | none => acc3
          | some wev => wevenExactPoly bp wev st acc3
        let polyOk :=
          band (checkBiMatch acc4.fTerms spec.fTerms spec.denP)
          (band (checkUniMatch 1 5 acc4.aTerms spec.aTerms spec.denP)
          (band (checkUniMatch 1 4 acc4.bTerms spec.bTerms spec.denP)
          (band (checkUniMatch 0 12 acc4.cTerms spec.cTerms spec.denP)
          (band (checkRhcMatch acc4 spec.rhcs)
          (band (checkEp3Match lf.ep3 spec.ep3s)
                (checkHingeList (expandLorenzHinges (rpToQ bp.r0) lf.lorenz) spec.hinges))))))
        let diffB := B.sub (specConstB spec) acc4.c00B
        (band polyOk diffB.ok, diffB)

/-- **Master Pure-`Init` Certified Leaf Checker (`checkCertLeaf`)**:
Verifies:
1. Valid box parameters `bp` (`r0 := rHi`),
2. All Fourier, `weven`, `ep3`, and `lorenz` auxiliary cuts valid with `Ball96` RHS `auxRhsB`,
3. All 3 source states `c ∈ {-1, 0, +1}` match `sM1, s0, sP1` on EVERY non-constant monomial, RHC,
   EP3, and Lorenz hinge with 100% exact rational equality,
4. Constant-term bridge cut `δ_const + δ_d · d` adds `bridgeRhsB := δ_const + max(δ_d B_lo, δ_d B_hi)`,
5. `Base97Eval.evalDualExpectGap bp lf.eqs lf.lam (B.add auxRhsB bridgeRhsB) = true`. -/
def checkCertLeaf (fTable : List FourierCutEntry) (allowW1Range allowW1Ge25 : Bool)
    (lf : CertLeafData) (sM1 s0 sP1 : Poly3DSpec) : Bool :=
  let bp := boxToParams lf.box allowW1Range allowW1Ge25
  if bnot bp.valid then false
  else
  match foldFourierRhs bp fTable lf.fourier B.zero with
  | (false, _) => false
  | (true, rhs1) =>
    let (wevOk, wevRhs) := match lf.weven with
      | none => (true, B.zero)
      | some wev => wevenEvalRhsB bp wev
    if bnot wevOk then false
    else
    match foldEp3Rhs bp lf.ep3 (B.add rhs1 wevRhs) with
    | (false, _) => false
    | (true, rhs2) =>
      match foldLorenzRhs lf.lorenz rhs2 with
      | (false, _) => false
      | (true, auxRhsB) =>
        let (okM1, diffM1) := checkStateBridge bp fTable lf .neg1 sM1
        let (ok0,  diff0)  := checkStateBridge bp fTable lf .zero s0
        let (okP1, diffP1) := checkStateBridge bp fTable lf .pos1 sP1
        if bnot (band okM1 (band ok0 okP1)) then false
        else
          let deltaConstB := B.max B.zero (B.max diffM1 diffP1)
          let deltaDB := B.sub diff0 deltaConstB
          let bridgeRhsB := B.add deltaConstB
            (B.max (B.mul deltaDB bp.bLoB) (B.mul deltaDB bp.bHiB))
          Base97Eval.evalDualExpectGap bp lf.eqs lf.lam (B.add auxRhsB bridgeRhsB)

/-- Lockstep shard checker matching a `List CertLeafData` against an already-compiled
`Poly3D` shard `entries : List (Nat × Int × Poly3DSpec × Poly3DCert)` WITHOUT touching `Poly3DCert`! -/
def checkShardAgainstPoly3D (fTable : List FourierCutEntry) (allowW1Range allowW1Ge25 : Bool) :
    List CertLeafData → List (Nat × Int × Poly3DSpec × Poly3D.Poly3DCert) → Bool
  | [], [] => true
  | lf :: lfs, (id1, c1, s1, _) :: (id2, c2, s2, _) :: (id3, c3, s3, _) :: es =>
    band (Nat.beq lf.lid id1)
    (band (Nat.beq lf.lid id2)
    (band (Nat.beq lf.lid id3)
    (band (intBeq c1 (-1))
    (band (intBeq c2 0)
    (band (intBeq c3 1)
    (band (checkCertLeaf fTable allowW1Range allowW1Ge25 lf s1 s2 s3)
          (checkShardAgainstPoly3D fTable allowW1Range allowW1Ge25 lfs es)))))))
  | _, _ => false

/-! ## 7. Exterior Partition Leaf Payload & Grid Checker -/

/-- Leaf payload for exterior `PartTree3D` / `RootGrid3D` covers. -/
inductive ExtLeaf where
  /-- Excluded by `W₁ > 2/5` (`B_lo² + V_lo > 2/5`) in Claim 4 Mid. -/
  | exclW1Gt25
  /-- Excluded by any of the 5 standard non-Fourier exclusions (`exclAnyOK`). -/
  | exclNonFourier
  /-- Excluded by `fourier_w1d` at index `exclIdx` in `exclTable`. -/
  | exclFourier (exclIdx : Nat)
  /-- Certified leaf located at `(shardIdx, localIdx)` in `leafShards`. -/
  | cert (shardIdx localIdx : Nat)
  deriving Repr

/-- Pure-`Init` leaf checker for `Part3DEval.checkRootGrid3D` on exterior covers. -/
def checkExtLeaf (allowW1Range allowW1Ge25 : Bool)
    (exclTable : List FourierExclEntry) (leafShards : List (List CertLeafData))
    (box : Box3D) (lf : ExtLeaf) : Bool :=
  match lf with
  | .exclW1Gt25 =>
    Base97Eval.exclW1Gt25OK (boxToParams box allowW1Range allowW1Ge25)
  | .exclNonFourier =>
    Base97Eval.exclAnyOK (boxToParams box allowW1Range allowW1Ge25)
  | .exclFourier idx =>
    match listGet? exclTable idx with
    | none => false
    | some e =>
      let bp := boxToParams box allowW1Range allowW1Ge25
      band bp.valid
      (band (Base97Eval.qEq e.bLo bp.bLo)
      (band (Base97Eval.qEq e.bHi bp.bHi)
      (band (Base97Eval.qEq e.vLo bp.vLo)
            (Base97Eval.qEq e.vHi bp.vHi))))
  | .cert shardIdx localIdx =>
    match listGet? leafShards shardIdx with
    | none => false
    | some sh =>
      match listGet? sh localIdx with
      | none => false
      | some cLeaf => boxEq box cLeaf.box

end YuQ9.Cert.LeafPolyBridge
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Poly3DSOS`: Pure-`Init` Packed 5-Block 3D Putinar/SOS Evaluator

Pure Lean 4 core (**ZERO Mathlib imports**). Evaluates the five Newton-polytope SOS blocks
(`Q₀`, `Q_s`, `Q_{uv}`, `Q_{vw}`, `Q_{wu}`) at Kronecker point `(u, v, w) = (1, 2^B, 2^(9B))`
directly from base-`2^W` biased packed integer squares, using hoisted `sAB^4`/`sAB^8`
accumulators (6 big-int muls per `Q₀` square, 3 per `Q_s` square, 1 per 2D square).
-/

namespace YuQ9.Cert.Poly3D

/-- Unpack one biased lane from `x` and advance `x >>> W`. -/
@[inline] def nextLane (x mask half W : Nat) : Int × Nat :=
  (Int.sub (Int.ofNat (Nat.land x mask)) (Int.ofNat half), Nat.shiftRight x W)

/-! ## Block `Q₀` (Multiplier `1`, 25 Basis Monomials) -/

/-- Flat accumulator for `Q₀`: 5 full deg-8 slots (`s^0..s^4`), 6 mid deg-4 slots (`s^3..s^8`),
7 scalar deg-0 slots (`s^6..s^12`), plus `Nat` majorant accumulator. -/
structure AccQ0 where
  f0   : Int
  f1   : Int
  f2   : Int
  f3   : Int
  f4   : Int
  m3   : Int
  m4   : Int
  m5   : Int
  m6   : Int
  m7   : Int
  m8   : Int
  sc6  : Int
  sc7  : Int
  sc8  : Int
  sc9  : Int
  sc10 : Int
  sc11 : Int
  sc12 : Int
  maj  : Nat

def zeroAccQ0 : AccQ0 := ⟨0,0,0,0,0, 0,0,0,0,0,0, 0,0,0,0,0,0,0, 0⟩

/-- Add one packed `Q₀` square (25 lanes) into `AccQ0` (6 big-int muls). -/
def stepQ0 (ctx : Ctx2D) (W mask half : Nat) (acc : AccQ0) (sq : Q0Sq) : AccQ0 :=
  let B := ctx.B; let B9 := ctx.B9
  let B2 := Nat.add B B; let B3 := Nat.add B2 B; let B4 := Nat.add B2 B2
  let B9_2 := Nat.add B9 B9; let B9_3 := Nat.add B9_2 B9; let B9_4 := Nat.add B9_2 B9_2
  let (c0, x) := nextLane sq.packed mask half W
  let (c1, x) := nextLane x mask half W
  let (c2, x) := nextLane x mask half W
  let (c3, x) := nextLane x mask half W
  let (c4, x) := nextLane x mask half W
  let (c5, x) := nextLane x mask half W
  let (c6, x) := nextLane x mask half W
  let (c7, x) := nextLane x mask half W
  let (c8, x) := nextLane x mask half W
  let (c9, x) := nextLane x mask half W
  let (c10, x) := nextLane x mask half W
  let (c11, x) := nextLane x mask half W
  let (c12, x) := nextLane x mask half W
  let (c13, x) := nextLane x mask half W
  let (c14, x) := nextLane x mask half W
  let (c15, x) := nextLane x mask half W
  let (c16, x) := nextLane x mask half W
  let (c17, x) := nextLane x mask half W
  let (c18, x) := nextLane x mask half W
  let (c19, x) := nextLane x mask half W
  let (c20, x) := nextLane x mask half W
  let (c21, x) := nextLane x mask half W
  let (c22, x) := nextLane x mask half W
  let (c23, x) := nextLane x mask half W
  let (c24, _) := nextLane x mask half W
  let sA := Nat.add
    (Nat.add (Nat.add (Nat.add (Int.natAbs c0) (Int.natAbs c1)) (Nat.add (Int.natAbs c2) (Int.natAbs c3)))
      (Nat.add (Nat.add (Int.natAbs c4) (Int.natAbs c5)) (Nat.add (Int.natAbs c6) (Int.natAbs c7))))
    (Nat.add
      (Nat.add (Nat.add (Int.natAbs c8) (Int.natAbs c9)) (Nat.add (Int.natAbs c10) (Int.natAbs c11)))
      (Nat.add (Nat.add (Int.natAbs c12) (Int.natAbs c13)) (Int.natAbs c14)))
  let sB := Nat.add
    (Nat.add (Nat.add (Int.natAbs c15) (Int.natAbs c16)) (Nat.add (Int.natAbs c17) (Int.natAbs c18)))
    (Nat.add (Nat.add (Int.natAbs c19) (Int.natAbs c20))
      (Nat.add (Nat.add (Int.natAbs c21) (Int.natAbs c22)) (Nat.add (Int.natAbs c23) (Int.natAbs c24))))
  let sTot := Nat.add sA sB
  let maj' := Nat.add acc.maj (Nat.mul sq.d (Nat.mul sTot sTot))
  let d1 := Int.add (intShiftL c1 B9) (intShiftL c2 B)
  let d2 := Int.add (Int.add (intShiftL c3 B9_2) (intShiftL c4 (Nat.add B B9))) (intShiftL c5 B2)
  let d3 := Int.add
    (Int.add (intShiftL c6 B9_3) (intShiftL c7 (Nat.add B B9_2)))
    (Int.add (intShiftL c8 (Nat.add B2 B9)) (intShiftL c9 B3))
  let d4 := Int.add
    (Int.add (intShiftL c10 B9_4) (intShiftL c11 (Nat.add B B9_3)))
    (Int.add (Int.add (intShiftL c12 (Nat.add B2 B9_2)) (intShiftL c13 (Nat.add B3 B9))) (intShiftL c14 B4))
  let p0H := Int.add (mulSAB ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx c0) d1)) d2)) d3)) d4
  let p1L := Int.add (Int.add (mulSAB ctx c15) (intShiftL c21 B)) (intShiftL c22 B9)
  let p1H := mulSAB3 ctx p1L
  let p2L := Int.add (Int.add (mulSAB ctx c16) (intShiftL c23 B)) (intShiftL c24 B9)
  let p2H := mulSAB3 ctx p2L
  let dI := Int.ofNat sq.d
  let d2I := Int.add dI dI
  let p00 := Int.mul p0H p0H
  let p01 := Int.mul p0H p1H
  let p02 := Int.mul p0H p2H
  let p11 := Int.mul p1H p1H
  let p12 := Int.mul p1H p2H
  let p22 := Int.mul p2H p2H
  let f0' := Int.add acc.f0 (Int.mul dI p00)
  let f1' := Int.add acc.f1 (Int.mul d2I p01)
  let f2' := Int.add acc.f2 (Int.mul dI (Int.add (Int.add p02 p02) p11))
  let f3' := Int.add acc.f3 (Int.mul d2I p12)
  let f4' := Int.add acc.f4 (Int.mul dI p22)
  let k3 := c17; let k4 := c18; let k5 := c19; let k6 := c20
  let m3' := Int.add acc.m3 (Int.mul d2I (Int.mul k3 p0H))
  let m4' := Int.add acc.m4 (Int.mul d2I (Int.add (Int.mul k4 p0H) (Int.mul k3 p1H)))
  let m5' := Int.add acc.m5 (Int.mul d2I (Int.add (Int.add (Int.mul k5 p0H) (Int.mul k4 p1H)) (Int.mul k3 p2H)))
  let m6' := Int.add acc.m6 (Int.mul d2I (Int.add (Int.add (Int.mul k6 p0H) (Int.mul k5 p1H)) (Int.mul k4 p2H)))
  let m7' := Int.add acc.m7 (Int.mul d2I (Int.add (Int.mul k6 p1H) (Int.mul k5 p2H)))
  let m8' := Int.add acc.m8 (Int.mul d2I (Int.mul k6 p2H))
  let sc6'  := Int.add acc.sc6  (Int.mul dI (Int.mul k3 k3))
  let sc7'  := Int.add acc.sc7  (Int.mul d2I (Int.mul k3 k4))
  let sc8'  := Int.add acc.sc8  (Int.mul dI (Int.add (Int.mul 2 (Int.mul k3 k5)) (Int.mul k4 k4)))
  let sc9'  := Int.add acc.sc9  (Int.mul d2I (Int.add (Int.mul k3 k6) (Int.mul k4 k5)))
  let sc10' := Int.add acc.sc10 (Int.mul dI (Int.add (Int.mul 2 (Int.mul k4 k6)) (Int.mul k5 k5)))
  let sc11' := Int.add acc.sc11 (Int.mul d2I (Int.mul k5 k6))
  let sc12' := Int.add acc.sc12 (Int.mul dI (Int.mul k6 k6))
  ⟨f0', f1', f2', f3', f4', m3', m4', m5', m6', m7', m8',
   sc6', sc7', sc8', sc9', sc10', sc11', sc12', maj'⟩

/-- Evaluate all `Q₀` squares into a degree-8 `Vec13` plus majorant `6561 * ∑ d (∑|p|)²`. -/
def evalQ0List (ctx : Ctx2D) (W mask half : Nat) (sqs : List Q0Sq) : Vec13 × Nat :=
  let a := sqs.foldl (stepQ0 ctx W mask half) zeroAccQ0
  let v : Vec13 :=
    ⟨a.f0,
     a.f1,
     a.f2,
     Int.add a.f3 (mulSAB4 ctx a.m3),
     Int.add a.f4 (mulSAB4 ctx a.m4),
     mulSAB4 ctx a.m5,
     Int.add (mulSAB4 ctx a.m6) (mulSAB8 ctx a.sc6),
     Int.add (mulSAB4 ctx a.m7) (mulSAB8 ctx a.sc7),
     Int.add (mulSAB4 ctx a.m8) (mulSAB8 ctx a.sc8),
     mulSAB8 ctx a.sc9,
     mulSAB8 ctx a.sc10,
     mulSAB8 ctx a.sc11,
     mulSAB8 ctx a.sc12⟩
  (v, Nat.mul 6561 a.maj)

/-! ## Block `Q_s` (Multiplier `1 - s^2`, 13 Basis Monomials) -/

/-- Flat accumulator for `Q_s` (before `(1 - s^2)` multiplication): `s^0..s^10`. -/
structure AccQs where
  u0   : Int
  u1   : Int
  u2   : Int
  m2   : Int
  m3   : Int
  m4   : Int
  m5   : Int
  m6   : Int
  sc4  : Int
  sc5  : Int
  sc6  : Int
  sc7  : Int
  sc8  : Int
  sc9  : Int
  sc10 : Int
  maj  : Nat

def zeroAccQs : AccQs := ⟨0,0,0, 0,0,0,0,0, 0,0,0,0,0,0,0, 0⟩

/-- Add one packed `Q_s` square (13 lanes) into `AccQs` (3 big-int muls). -/
def stepQs (ctx : Ctx2D) (W mask half : Nat) (acc : AccQs) (sq : QsSq) : AccQs :=
  let B := ctx.B; let B9 := ctx.B9
  let B2 := Nat.add B B; let B9_2 := Nat.add B9 B9
  let (c0, x) := nextLane sq.packed mask half W
  let (c1, x) := nextLane x mask half W
  let (c2, x) := nextLane x mask half W
  let (c3, x) := nextLane x mask half W
  let (c4, x) := nextLane x mask half W
  let (c5, x) := nextLane x mask half W
  let (c6, x) := nextLane x mask half W
  let (c7, x) := nextLane x mask half W
  let (c8, x) := nextLane x mask half W
  let (c9, x) := nextLane x mask half W
  let (c10, x) := nextLane x mask half W
  let (c11, x) := nextLane x mask half W
  let (c12, _) := nextLane x mask half W
  let sA := Nat.add (Nat.add (Nat.add (Int.natAbs c0) (Int.natAbs c1)) (Nat.add (Int.natAbs c2) (Int.natAbs c3)))
    (Nat.add (Int.natAbs c4) (Int.natAbs c5))
  let sB := Nat.add (Nat.add (Nat.add (Int.natAbs c6) (Int.natAbs c7)) (Nat.add (Int.natAbs c8) (Int.natAbs c9)))
    (Nat.add (Nat.add (Int.natAbs c10) (Int.natAbs c11)) (Int.natAbs c12))
  let sTot := Nat.add sA sB
  let maj' := Nat.add acc.maj (Nat.mul sq.d (Nat.mul sTot sTot))
  let d1 := Int.add (intShiftL c1 B) (intShiftL c2 B9)
  let d2 := Int.add (Int.add (intShiftL c3 B2) (intShiftL c4 (Nat.add B B9))) (intShiftL c5 B9_2)
  let r0L := Int.add (mulSAB ctx (Int.add (mulSAB ctx c0) d1)) d2
  let r0H := mulSAB2 ctx r0L
  let r1L := Int.add (Int.add (mulSAB ctx c6) (intShiftL c11 B)) (intShiftL c12 B9)
  let r1H := mulSAB3 ctx r1L
  let dI := Int.ofNat sq.d
  let d2I := Int.add dI dI
  let r00 := Int.mul r0H r0H
  let r01 := Int.mul r0H r1H
  let r11 := Int.mul r1H r1H
  let u0' := Int.add acc.u0 (Int.mul dI r00)
  let u1' := Int.add acc.u1 (Int.mul d2I r01)
  let u2' := Int.add acc.u2 (Int.mul dI r11)
  let k2 := c7; let k3 := c8; let k4 := c9; let k5 := c10
  let m2' := Int.add acc.m2 (Int.mul d2I (Int.mul k2 r0H))
  let m3' := Int.add acc.m3 (Int.mul d2I (Int.add (Int.mul k3 r0H) (Int.mul k2 r1H)))
  let m4' := Int.add acc.m4 (Int.mul d2I (Int.add (Int.mul k4 r0H) (Int.mul k3 r1H)))
  let m5' := Int.add acc.m5 (Int.mul d2I (Int.add (Int.mul k5 r0H) (Int.mul k4 r1H)))
  let m6' := Int.add acc.m6 (Int.mul d2I (Int.mul k5 r1H))
  let sc4'  := Int.add acc.sc4  (Int.mul dI (Int.mul k2 k2))
  let sc5'  := Int.add acc.sc5  (Int.mul d2I (Int.mul k2 k3))
  let sc6'  := Int.add acc.sc6  (Int.mul dI (Int.add (Int.mul 2 (Int.mul k2 k4)) (Int.mul k3 k3)))
  let sc7'  := Int.add acc.sc7  (Int.mul d2I (Int.add (Int.mul k2 k5) (Int.mul k3 k4)))
  let sc8'  := Int.add acc.sc8  (Int.mul dI (Int.add (Int.mul 2 (Int.mul k3 k5)) (Int.mul k4 k4)))
  let sc9'  := Int.add acc.sc9  (Int.mul d2I (Int.mul k4 k5))
  let sc10' := Int.add acc.sc10 (Int.mul dI (Int.mul k5 k5))
  ⟨u0', u1', u2', m2', m3', m4', m5', m6', sc4', sc5', sc6', sc7', sc8', sc9', sc10', maj'⟩

/-- Evaluate all `Q_s` squares multiplied by `(1 - s^2)` into a degree-8 `Vec13`,
plus majorant `2 * 6561 * ∑ d (∑|p|)²`. -/
def evalQsList (ctx : Ctx2D) (W mask half : Nat) (sqs : List QsSq) : Vec13 × Nat :=
  let a := sqs.foldl (stepQs ctx W mask half) zeroAccQs
  let U0  := a.u0
  let U1  := a.u1
  let U2  := Int.add a.u2 (mulSAB4 ctx a.m2)
  let U3  := mulSAB4 ctx a.m3
  let U4  := Int.add (mulSAB4 ctx a.m4) (mulSAB8 ctx a.sc4)
  let U5  := Int.add (mulSAB4 ctx a.m5) (mulSAB8 ctx a.sc5)
  let U6  := Int.add (mulSAB4 ctx a.m6) (mulSAB8 ctx a.sc6)
  let U7  := mulSAB8 ctx a.sc7
  let U8  := mulSAB8 ctx a.sc8
  let U9  := mulSAB8 ctx a.sc9
  let U10 := mulSAB8 ctx a.sc10
  let v : Vec13 :=
    ⟨U0, U1,
     Int.sub U2 U0, Int.sub U3 U1, Int.sub U4 U2, Int.sub U5 U3,
     Int.sub U6 U4, Int.sub U7 U5, Int.sub U8 U6, Int.sub U9 U7,
     Int.sub U10 U8, Int.neg U9, Int.neg U10⟩
  (v, Nat.mul 13122 a.maj)

/-! ## Pure-2D Blocks `Q_{uv}`, `Q_{vw}`, `Q_{wu}` (10 Basis Monomials) -/

/-- Add one packed 2D degree-3 square (10 lanes) into `(accVal, accMaj)` (1 big-int mul). -/
def stepQ2D (ctx : Ctx2D) (W mask half : Nat) (acc : Int × Nat) (sq : Q2DSq) : Int × Nat :=
  let B := ctx.B; let B9 := ctx.B9
  let B2 := Nat.add B B; let B3 := Nat.add B2 B
  let B9_2 := Nat.add B9 B9; let B9_3 := Nat.add B9_2 B9
  let (c0, x) := nextLane sq.packed mask half W
  let (c1, x) := nextLane x mask half W
  let (c2, x) := nextLane x mask half W
  let (c3, x) := nextLane x mask half W
  let (c4, x) := nextLane x mask half W
  let (c5, x) := nextLane x mask half W
  let (c6, x) := nextLane x mask half W
  let (c7, x) := nextLane x mask half W
  let (c8, x) := nextLane x mask half W
  let (c9, _) := nextLane x mask half W
  let sTot := Nat.add
    (Nat.add (Nat.add (Int.natAbs c0) (Int.natAbs c1)) (Nat.add (Int.natAbs c2) (Int.natAbs c3)))
    (Nat.add (Nat.add (Int.natAbs c4) (Int.natAbs c5))
      (Nat.add (Nat.add (Int.natAbs c6) (Int.natAbs c7)) (Nat.add (Int.natAbs c8) (Int.natAbs c9))))
  let maj' := Nat.add acc.2 (Nat.mul sq.d (Nat.mul sTot sTot))
  let d1 := Int.add (intShiftL c1 B9) (intShiftL c2 B)
  let d2 := Int.add (Int.add (intShiftL c3 B9_2) (intShiftL c4 (Nat.add B B9))) (intShiftL c5 B2)
  let d3 := Int.add
    (Int.add (intShiftL c6 B9_3) (intShiftL c7 (Nat.add B B9_2)))
    (Int.add (intShiftL c8 (Nat.add B2 B9)) (intShiftL c9 B3))
  let pH := Int.add (mulSAB ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx c0) d1)) d2)) d3
  let val' := Int.add acc.1 (Int.mul (Int.ofNat sq.d) (Int.mul pH pH))
  (val', maj')

/-- Evaluate a list of 2D degree-3 squares into `(∑ d · pH², 729 * ∑ d (∑|p|)²)`. -/
def evalQ2DList (ctx : Ctx2D) (W mask half : Nat) (sqs : List Q2DSq) : Int × Nat :=
  let (v, m) := sqs.foldl (stepQ2D ctx W mask half) (0, 0)
  (v, Nat.mul 729 m)

end YuQ9.Cert.Poly3D
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Poly3DKernel`: Pure-`Init` 3D Kronecker / Putinar-SOS / SplitTree Checker

Pure Lean 4 computational kernel (**ZERO Mathlib imports**) designed for maximum GMP speed
under `decide +kernel`:
* Direct `Int.add`/`Int.sub`/`Int.mul`/`Nat.shiftLeft`/`Nat.shiftRight`/`Nat.land` everywhere
  (zero `HAdd`/`HMul` typeclass overhead in hot loops).
* `mulSAB` replaces big-integer multiplication by `(1 + 2^B + 2^(9B))` with two bit shifts + two adds.
* Hoisted `sAB^4` / `sAB^8` accumulation in `Q₀` (6 big-int muls/square) and `Q_s` (3 big-int muls/square),
  plus pure bit-shift `uv`, `vw`, `wu` multipliers in `Q_{uv}, Q_{vw}, Q_{wu}` (1 big-int mul/square).
* Double-symmetry `S_TAB` transform (35 small-int scalar multiplies instead of 169).
* Outward `2^(-truncBits)` truncation (`trunc2D` + `truncYPart`) capping leaf denominators at `2^48`
  so `B = 160` fits with > 30 bits of headroom.
* Exact 0-BnB 3-vertex affine tail checker (`checkTail3D`) for `y ≥ K`, `j = 1..12`.
-/

namespace YuQ9.Cert.Poly3D

/-! ## Basic Pure-`Init` Arithmetic & Geometry Primitives -/

/-- Direct kernel-fast `Int` comparisons (zero typeclass overhead). -/
@[inline] def intLe (a b : Int) : Bool :=
  match Int.sub b a with
  | Int.ofNat _   => true
  | Int.negSucc _ => false

@[inline] def intLt (a b : Int) : Bool :=
  match Int.sub b a with
  | Int.ofNat (Nat.succ _) => true
  | _                      => false

@[inline] def intEq (a b : Int) : Bool :=
  match Int.sub a b with
  | Int.ofNat 0 => true
  | _           => false

@[inline] def intIsZero (a : Int) : Bool :=
  match a with
  | Int.ofNat 0 => true
  | _           => false

/-- Exact rational comparison `q1 ≤ q2` (requires `q1.den > 0, q2.den > 0`). -/
def ratLe (q1 q2 : RatQ) : Bool :=
  intLe (Int.mul q1.num (Int.ofNat q2.den)) (Int.mul q2.num (Int.ofNat q1.den))

/-- Exact `Nat` power (pure `Init`, structural recursion). -/
def natPow (a : Nat) : Nat → Nat
  | 0     => 1
  | n + 1 => Nat.mul (natPow a n) a

/-- Exact `Int` power (pure `Init`, structural recursion). -/
def intPow (a : Int) : Nat → Int
  | 0     => 1
  | n + 1 => Int.mul (intPow a n) a

/-- Exact `lcm` of two positive naturals. -/
def natLcm (a b : Nat) : Nat :=
  let g := Nat.gcd a b
  if Nat.beq g 0 then 0 else Nat.mul (Nat.div a g) b

/-- Precompute the 2D Kronecker packing context for slot width `B ≥ 1`. -/
def mkCtx2D (B : Nat) : Ctx2D :=
  let B9 := Nat.mul 9 B
  let Xnat := Nat.shiftLeft 1 B
  let ONE := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 81 B)) 1) (Nat.sub Xnat 1)
  let TOP := Nat.mul ONE (Nat.shiftLeft 1 (Nat.sub B 1))
  ⟨B, B9, Xnat, TOP⟩

/-- Standard `B = 160` Kronecker context (reused across all `B = 160` leaves). -/
def ctx160 : Ctx2D := mkCtx2D 160

/-- Select `ctx160` if `B == 160`, otherwise build `mkCtx2D B`. -/
def getCtx (ctx : Ctx2D) (B : Nat) : Ctx2D :=
  if Nat.beq B ctx.B then ctx else mkCtx2D B

/-- Nonnegativity digit test on a packed 81-slot `Int`: `val ≥ 0` and `(val &&& TOP) == 0`. -/
def checkPackedNonneg (top : Nat) (val : Int) : Bool :=
  match val with
  | Int.ofNat z   => Nat.beq (Nat.land z top) 0
  | Int.negSucc _ => false

/-- Negate an integer line `-(c0 + ca·a + cb·b)`. -/
def negLine (L : LineI) : LineI :=
  ⟨Int.neg L.c0, Int.neg L.ca, Int.neg L.cb⟩

/-- The three root half-plane inequalities defining `T₀ = { |a| + b ≤ 1, 0 ≤ b }`:
* index `0`: `b ≥ 0`
* index `1`: `1 - a - b ≥ 0`
* index `2`: `1 + a - b ≥ 0`. -/
def baseLines : List LineI :=
  [⟨0, 0, 1⟩, ⟨1, -1, -1⟩, ⟨1, 1, -1⟩]

/-- Check that `E` is a strictly positive scalar multiple of `L`:
all three 2×2 cross-products vanish and `E · L > 0`. -/
def isPosMul (E L : LineI) : Bool :=
  intEq (Int.mul E.c0 L.ca) (Int.mul E.ca L.c0)
  && intEq (Int.mul E.c0 L.cb) (Int.mul E.cb L.c0)
  && intEq (Int.mul E.ca L.cb) (Int.mul E.cb L.ca)
  && intLt 0 (Int.add (Int.add (Int.mul E.c0 L.c0) (Int.mul E.ca L.ca)) (Int.mul E.cb L.cb))

/-- Twice signed scaled area `(a1 - a0)(b2 - b0) - (a2 - a0)(b1 - b0)` of `T`. -/
def triDet (T : TriI) : Int :=
  Int.sub
    (Int.mul (Int.sub T.a1 T.a0) (Int.sub T.b2 T.b0))
    (Int.mul (Int.sub T.a2 T.a0) (Int.sub T.b1 T.b0))

/-- Inward edge line opposite `v0` (multiplied by `den²`): vanishes on `(v1, v2)`, equals `det` at `v0`. -/
def triEdge0 (T : TriI) : LineI :=
  let d := Int.ofNat T.den
  ⟨Int.sub (Int.mul T.a1 T.b2) (Int.mul T.a2 T.b1),
   Int.mul (Int.sub T.b1 T.b2) d,
   Int.mul (Int.sub T.a2 T.a1) d⟩

/-- Inward edge line opposite `v1` (multiplied by `den²`): vanishes on `(v2, v0)`, equals `det` at `v1`. -/
def triEdge1 (T : TriI) : LineI :=
  let d := Int.ofNat T.den
  ⟨Int.sub (Int.mul T.a2 T.b0) (Int.mul T.a0 T.b2),
   Int.mul (Int.sub T.b2 T.b0) d,
   Int.mul (Int.sub T.a0 T.a2) d⟩

/-- Inward edge line opposite `v2` (multiplied by `den²`): vanishes on `(v0, v1)`, equals `det` at `v2`. -/
def triEdge2 (T : TriI) : LineI :=
  let d := Int.ofNat T.den
  ⟨Int.sub (Int.mul T.a0 T.b1) (Int.mul T.a1 T.b0),
   Int.mul (Int.sub T.b0 T.b1) d,
   Int.mul (Int.sub T.a1 T.a0) d⟩

/-- Exact edge bisection of `TriI` along edge `0` (`v0-v1`), `1` (`v1-v2`), or `2` (`v2-v0`). -/
def bisectTri (T : TriI) (edge : Nat) : TriI × TriI :=
  let d2 := Nat.add T.den T.den
  let a02 := Int.add T.a0 T.a0; let b02 := Int.add T.b0 T.b0
  let a12 := Int.add T.a1 T.a1; let b12 := Int.add T.b1 T.b1
  let a22 := Int.add T.a2 T.a2; let b22 := Int.add T.b2 T.b2
  match edge with
  | 0 =>
    let ma := Int.add T.a0 T.a1; let mb := Int.add T.b0 T.b1
    (⟨a02, b02, ma, mb, a22, b22, d2⟩, ⟨ma, mb, a12, b12, a22, b22, d2⟩)
  | 1 =>
    let ma := Int.add T.a1 T.a2; let mb := Int.add T.b1 T.b2
    (⟨a02, b02, a12, b12, ma, mb, d2⟩, ⟨a02, b02, ma, mb, a22, b22, d2⟩)
  | _ =>
    let ma := Int.add T.a2 T.a0; let mb := Int.add T.b2 T.b0
    (⟨ma, mb, a12, b12, a22, b22, d2⟩, ⟨a02, b02, a12, b12, ma, mb, d2⟩)

/-- Safe `List.get?` by structural recursion. -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _         => none
  | x :: _, 0     => some x
  | _ :: xs, n + 1 => listGet? xs n

/-- Check `H[idx]? = some L ∧ isPosMul E L`. -/
def checkEdgeWitness (H : List LineI) (idx : Nat) (E : LineI) : Bool :=
  match listGet? H idx with
  | none   => false
  | some L => isPosMul E L

/-! ## Dense 1D & 2D Polynomial Arithmetic (Pure `Int`) -/

def add1D : Poly1DInt → Poly1DInt → Poly1DInt
  | [], q           => q
  | p, []           => p
  | a :: p, b :: q  => Int.add a b :: add1D p q

def scale1D (c : Int) : Poly1DInt → Poly1DInt
  | []     => []
  | a :: p => Int.mul c a :: scale1D c p

/-- Multiply univariate polynomial `p(s)` by `(c0 + c1·s)`. -/
def mulLin1D (p : Poly1DInt) (c0 c1 : Int) : Poly1DInt :=
  add1D (scale1D c0 p) (0 :: scale1D c1 p)

def addConst1D (p : Poly1DInt) (c : Int) : Poly1DInt :=
  match p with
  | []     => [c]
  | a :: r => Int.add a c :: r

def get1D : Poly1DInt → Nat → Int
  | [], _          => 0
  | a :: _, 0      => a
  | _ :: r, k + 1  => get1D r k

def add2D : Poly2DInt → Poly2DInt → Poly2DInt
  | [], q           => q
  | p, []           => p
  | r1 :: p, r2 :: q => add1D r1 r2 :: add2D p q

def scale2D (c : Int) : Poly2DInt → Poly2DInt
  | []      => []
  | r :: rs => scale1D c r :: scale2D c rs

/-- Multiply 2D polynomial `P(v, w)` by `(c0 + cv·v + cw·w)`. -/
def mulLin2D (P : Poly2DInt) (c0 cv cw : Int) : Poly2DInt :=
  let rec go : Poly2DInt → Poly1DInt → Poly2DInt
    | [], prev =>
      match prev with
      | [] => []
      | _  => [scale1D cw prev]
    | r :: rs, prev =>
      let cur := add1D (mulLin1D r c0 cv) (scale1D cw prev)
      cur :: go rs r
  go P []

def addConst2D (P : Poly2DInt) (c : Int) : Poly2DInt :=
  match P with
  | []      => [[c]]
  | r :: rs => addConst1D r c :: rs

/-- Add integer coefficient `c` at `(ia, ib)` in a dense `Poly2DInt` (indexed `row = ib`, `col = ia`). -/
def addMonom2D (P : Poly2DInt) (ia ib : Nat) (c : Int) : Poly2DInt :=
  let rec addCol : Poly1DInt → Nat → Poly1DInt
    | [], 0          => [c]
    | [], k + 1      => 0 :: addCol [] k
    | a :: r, 0      => Int.add a c :: r
    | a :: r, k + 1  => a :: addCol r k
  let rec addRow : Poly2DInt → Nat → Poly2DInt
    | [], 0          => [addCol [] ia]
    | [], j + 1      => [] :: addRow [] j
    | r :: rs, 0     => addCol r ia :: rs
    | r :: rs, j + 1 => r :: addRow rs j
  if intIsZero c then P else addRow P ib

/-- Add integer coefficient `c` at degree `iy` in a dense `Poly1DInt`. -/
def addMonom1D (p : Poly1DInt) (iy : Nat) (c : Int) : Poly1DInt :=
  let rec go : Poly1DInt → Nat → Poly1DInt
    | [], 0         => [c]
    | [], k + 1     => 0 :: go [] k
    | a :: r, 0     => Int.add a c :: r
    | a :: r, k + 1 => a :: go r k
  if intIsZero c then p else go p iy

/-- Build dense `Poly2DInt` from sparse `(ia, ib, coeff)` list. -/
def fTermsToDense (terms : List (Nat × Nat × Int)) : Poly2DInt :=
  terms.foldl (fun acc (ia, ib, c) => addMonom2D acc ia ib c) []

/-- Build dense `Poly1DInt` from sparse `(iy, coeff)` list. -/
def yTermsToDense (terms : List (Nat × Int)) : Poly1DInt :=
  terms.foldl (fun acc (iy, c) => addMonom1D acc iy c) []

/-- Check all sparse `(ia, ib, _)` satisfy `ia + ib ≤ 8`. -/
def checkFTermsDeg : List (Nat × Nat × Int) → Bool
  | []                   => true
  | (ia, ib, _) :: rest  => Nat.ble (Nat.add ia ib) 8 && checkFTermsDeg rest

/-- Check all sparse `(iy, _)` satisfy `iy ≤ maxDeg`. -/
def checkYTermsDeg (maxDeg : Nat) : List (Nat × Int) → Bool
  | []             => true
  | (iy, _) :: rest => Nat.ble iy maxDeg && checkYTermsDeg maxDeg rest

/-- Coefficient at `(ia, ib)` in a dense `Poly2DInt` (`row = ib`, `col = ia`). -/
def get2D (P : Poly2DInt) (ia ib : Nat) : Int :=
  match listGet? P ib with
  | none   => 0
  | some r => get1D r ia

/-! ## Homogenized 2D & 1D Coordinate Expansion -/

/-- Homogenized 1D Horner evaluation of `den^deg · p((c0 + c1·s) / den)` for `deg = maxDeg`. -/
def expand1DHom (p : Poly1DInt) (c0 c1 : Int) (den : Nat) (maxDeg : Nat) : Poly1DInt :=
  let dInt := Int.ofNat den
  let rec go : Nat → Poly1DInt → Int → Poly1DInt
    | 0, acc, _ => acc
    | k + 1, acc, dPow =>
      let coeff := get1D p k
      let acc' :=
        match acc with
        | [] => if intIsZero coeff then [] else [Int.mul coeff dPow]
        | _  => addConst1D (mulLin1D acc c0 c1) (Int.mul coeff dPow)
      go k acc' (Int.mul dPow dInt)
  let top := get1D p maxDeg
  let init := if intIsZero top then [] else [top]
  go maxDeg init dInt

/-- Homogenized 1D-in-`a` Horner producing `denV^(deg) · P_q((a0 + da1·v + da2·w) / denV)`. -/
def expandRow2DHom (row : Poly1DInt) (a0 da1 da2 : Int) (denV : Nat) (deg : Nat) : Poly2DInt :=
  let dInt := Int.ofNat denV
  let rec go : Nat → Poly2DInt → Int → Poly2DInt
    | 0, acc, _ => acc
    | k + 1, acc, dPow =>
      let coeff := get1D row k
      let acc' :=
        match acc with
        | [] => if intIsZero coeff then [] else [[Int.mul coeff dPow]]
        | _  => addConst2D (mulLin2D acc a0 da1 da2) (Int.mul coeff dPow)
      go k acc' (Int.mul dPow dInt)
  let top := get1D row deg
  let init := if intIsZero top then [] else [[top]]
  go deg init dInt

/-- Sum of `|c|` over a `Poly1DInt`. -/
def l1Row : Poly1DInt → Nat
  | []     => 0
  | c :: r => Nat.add (Int.natAbs c) (l1Row r)

/-- Sum of `|c|` over a `Poly2DInt`. -/
def l1Poly2D : Poly2DInt → Nat
  | []      => 0
  | r :: rs => Nat.add (l1Row r) (l1Poly2D rs)

/-- Reference homogenized 2D Horner evaluation of
`denV^8 · F((a0 + da1·v + da2·w)/denV, (b0 + db1·v + db2·w)/denV)`
for `F` of total degree `≤ 8` (`rows 0..8`, where row `q` has degree `≤ 8 - q`). -/
def expandF2DHomRef (F : Poly2DInt) (T : TriI) : Poly2DInt :=
  let da1 := Int.sub T.a1 T.a0
  let da2 := Int.sub T.a2 T.a0
  let db1 := Int.sub T.b1 T.b0
  let db2 := Int.sub T.b2 T.b0
  let rec go : Nat → Poly2DInt → Poly2DInt
    | 0, acc => acc
    | q + 1, acc =>
      -- step for row index `q` (degree `8 - q`)
      let row := match listGet? F q with | none => [] | some r => r
      let Qq := expandRow2DHom row T.a0 da1 da2 T.den (Nat.sub 8 q)
      let acc' :=
        match acc with
        | [] => Qq
        | _  => add2D (mulLin2D acc T.b0 db1 db2) Qq
      go q acc'
  -- start from q = 8 (row 8 has degree 0)
  let row8 := match listGet? F 8 with | none => [] | some r => r
  let c08 := get1D row8 0
  let init : Poly2DInt := if intIsZero c08 then [] else [[c08]]
  go 8 init

/-- Multiply a 2D Kronecker-packed `Int` (slot width `W`, row stride `W9 = 9 * W`) by
`(c0 + cv·v + cw·w)` using 3 scalar-by-bigint GMP multiplications and 2 bit-shifts. -/
@[inline] def mulLinKron (W W9 : Nat) (x c0 cv cw : Int) : Int :=
  Int.add
    (Int.add (Int.mul c0 x) (intShiftL (Int.mul cv x) W))
    (intShiftL (Int.mul cw x) W9)

/-- Homogenized 1D-in-`a` Horner directly in Kronecker-packed `Int` (slot width `W`, stride `W9`). -/
def expandRowKron (W W9 : Nat) (row : Poly1DInt) (a0 da1 da2 : Int) (denV : Nat) (deg : Nat) : Int :=
  let dInt := Int.ofNat denV
  let rec go : Nat → Int → Int → Int
    | 0, acc, _ => acc
    | k + 1, acc, dPow =>
      let coeff := get1D row k
      let acc' :=
        if intIsZero acc then
          if intIsZero coeff then 0 else Int.mul coeff dPow
        else
          Int.add (mulLinKron W W9 acc a0 da1 da2) (Int.mul coeff dPow)
      go k acc' (Int.mul dPow dInt)
  go deg (get1D row deg) dInt

/-- Exact sum `∑_{k=0}^{80} 2^(W * k)` computed in 8 shifts + 8 adds (zero `Nat.div`!). -/
def mkOne81 (W : Nat) : Nat :=
  let W2 := Nat.add W W
  let W4 := Nat.add W2 W2
  let W9 := Nat.mul 9 W
  let W18 := Nat.add W9 W9
  let W36 := Nat.add W18 W18
  let o2 := Nat.add 1 (Nat.shiftLeft 1 W)
  let o4 := Nat.add o2 (Nat.shiftLeft o2 W2)
  let o8 := Nat.add o4 (Nat.shiftLeft o4 W4)
  let o9 := Nat.add 1 (Nat.shiftLeft o8 W)
  let o18 := Nat.add o9 (Nat.shiftLeft o9 W9)
  let o36 := Nat.add o18 (Nat.shiftLeft o18 W18)
  let o72 := Nat.add o36 (Nat.shiftLeft o36 W36)
  Nat.add o9 (Nat.shiftLeft o72 W9)

/-- Unpack `k` biased `W`-bit signed slots from a packed row `Nat` into `Poly1DInt`. -/
def unpackRowLin (W mask1 : Nat) (half : Int) (rowVal : Nat) : Nat → Poly1DInt
  | 0 => []
  | k + 1 =>
    Int.sub (Int.ofNat (Nat.land rowVal mask1)) half ::
      unpackRowLin W mask1 half (Nat.shiftRight rowVal W) k

/-- Fast Kronecker-packed homogenized 2D Horner evaluation of
`denV^8 · F((a0 + da1·v + da2·w)/denV, (b0 + db1·v + db2·w)/denV)` (~200× faster in Lean's
kernel than `expandF2DHomRef`, and proved bit-identical for all `degLe2D F 8`). -/
def expandF2DHom (F : Poly2DInt) (T : TriI) : Poly2DInt :=
  let da1 := Int.sub T.a1 T.a0
  let da2 := Int.sub T.a2 T.a0
  let db1 := Int.sub T.b1 T.b0
  let db2 := Int.sub T.b2 T.b0
  let mA := Nat.add (Nat.add (Int.natAbs T.a0) (Int.natAbs da1)) (Int.natAbs da2)
  let mB := Nat.add (Nat.add (Int.natAbs T.b0) (Int.natAbs db1)) (Int.natAbs db2)
  let mMax := Nat.max (Nat.max mA mB) T.den
  let mF := l1Poly2D F
  let bound := Nat.mul mF (natPow mMax 8)
  let W := Nat.add (Nat.log2 bound) 4
  let W9 := Nat.mul 9 W
  let rec go : Nat → Int → Int
    | 0, acc => acc
    | q + 1, acc =>
      let row := match listGet? F q with | none => [] | some r => r
      let Qq := expandRowKron W W9 row T.a0 da1 da2 T.den (Nat.sub 8 q)
      let acc' :=
        if intIsZero acc then Qq
        else Int.add (mulLinKron W W9 acc T.b0 db1 db2) Qq
      go q acc'
  let row8 := match listGet? F 8 with | none => [] | some r => r
  let packed := go 8 (get1D row8 0)
  let halfNat := Nat.shiftLeft 1 (Nat.sub W 1)
  let halfInt := Int.ofNat halfNat
  let mask1 := Nat.sub (Nat.shiftLeft 1 W) 1
  let one81 := mkOne81 W
  let bias := Int.ofNat (Nat.shiftLeft one81 (Nat.sub W 1))
  let shifted := match Int.add packed bias with | Int.ofNat n => n | Int.negSucc _ => 0
  let m4 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W9)) 1
  let m2 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 W9)) 1
  let mR := Nat.sub (Nat.shiftLeft 1 W9) 1
  let lo4 := Nat.land shifted m4
  let hi5 := Nat.shiftRight shifted (Nat.mul 4 W9)
  let lo01 := Nat.land lo4 m2; let lo23 := Nat.shiftRight lo4 (Nat.mul 2 W9)
  let r0 := Nat.land lo01 mR; let r1 := Nat.shiftRight lo01 W9
  let r2 := Nat.land lo23 mR; let r3 := Nat.shiftRight lo23 W9
  let hi45 := Nat.land hi5 m2; let hi678 := Nat.shiftRight hi5 (Nat.mul 2 W9)
  let r4 := Nat.land hi45 mR; let r5 := Nat.shiftRight hi45 W9
  let r6 := Nat.land hi678 mR
  let hi78 := Nat.shiftRight hi678 W9
  let r7 := Nat.land hi78 mR; let r8 := Nat.shiftRight hi78 W9
  [unpackRowLin W mask1 halfInt r0 9,
   unpackRowLin W mask1 halfInt r1 8,
   unpackRowLin W mask1 halfInt r2 7,
   unpackRowLin W mask1 halfInt r3 6,
   unpackRowLin W mask1 halfInt r4 5,
   unpackRowLin W mask1 halfInt r5 4,
   unpackRowLin W mask1 halfInt r6 3,
   unpackRowLin W mask1 halfInt r7 2,
   unpackRowLin W mask1 halfInt r8 1]

/-! ## Leaf Minorant Assembly (Hinges, `ep3`, `rhc`) -/

/-- Validate and fold `hinges` with weights `th / thetaDen` (`0 ≤ th ≤ thetaDen`) into `(F_ab, denF)`.
Returns `none` if lengths mismatch or any `th > thetaDen` or `wDen == 0`. -/
def foldHinges (F0 : Poly2DInt) (den0 : Nat) (hinges : List HingeSpec)
    (thetaDen : Nat) (thetaH : List Nat) : Option (Poly2DInt × Nat) :=
  if Nat.beq thetaDen 0 then none
  else
    let rec go : List HingeSpec → List Nat → Poly2DInt → Nat → Option (Poly2DInt × Nat)
      | [], [], F, d => some (F, d)
      | h :: hs, th :: ths, F, d =>
        if Nat.beq h.wDen 0 || Nat.blt thetaDen th then none
        else if Nat.beq th 0 || Nat.beq h.wNum 0 then
          go hs ths F d
        else
          let dh := Nat.mul h.wDen thetaDen
          let g := Nat.gcd d dh
          let sF := Nat.div dh g
          let sH := Nat.div d g
          let d' := Nat.mul d sF
          let F1 := if Nat.beq sF 1 then F else scale2D (Int.ofNat sF) F
          let fac := Int.ofNat (Nat.mul (Nat.mul h.wNum th) sH)
          let F2 := addMonom2D F1 0 0 (Int.mul fac h.line.c0)
          let F3 := addMonom2D F2 1 0 (Int.mul fac h.line.ca)
          let F4 := addMonom2D F3 0 1 (Int.mul fac h.line.cb)
          go hs ths F4 d'
      | _, _, _, _ => none
    go hinges thetaH F0 den0

/-- Evaluate `den · L(a_k / den, b_k / den) = c0·den + ca·a_k + cb·b_k` at the 3 vertices of `T`. -/
def evalLineAtVerts (L : LineI) (T : TriI) : Int × Int × Int :=
  let c0d := Int.mul L.c0 (Int.ofNat T.den)
  (Int.add (Int.add c0d (Int.mul L.ca T.a0)) (Int.mul L.cb T.b0),
   Int.add (Int.add c0d (Int.mul L.ca T.a1)) (Int.mul L.cb T.b1),
   Int.add (Int.add c0d (Int.mul L.ca T.a2)) (Int.mul L.cb T.b2))

/-- Validate and fold `rhcs` with tangent points `s_r = sNum / sDen` into `(F_ab, denF)`:
* `sNum = 0`: verifies `L(v_k) ≤ 0` at all 3 vertices of `T` (so `√R = 0` on `T`).
* `sNum > 0`: verifies `L(v_k)/rDen + (sNum/sDen)² ≥ 0` at all 3 vertices of `T` and adds
  `-(wNum / wDen) · (L / rDen + s²) / (2 s)` into `F_ab`. -/
def foldRhcs (F0 : Poly2DInt) (den0 : Nat) (T : TriI) (rhcs : List RhcSpec)
    (rhcS : List RatQ) : Option (Poly2DInt × Nat) :=
  let rec go : List RhcSpec → List RatQ → Poly2DInt → Nat → Option (Poly2DInt × Nat)
    | [], [], F, d => some (F, d)
    | r :: rs, s :: ss, F, d =>
      if Nat.beq r.rDen 0 || Nat.beq r.wDen 0 || Nat.beq s.den 0 || intLt s.num 0 then
        none
      else if Nat.beq r.wNum 0 then
        go rs ss F d
      else
        let (v0, v1, v2) := evalLineAtVerts r.line T
        match s.num with
        | Int.negSucc _ => none
        | Int.ofNat 0 =>
          if intLe v0 0 && intLe v1 0 && intLe v2 0 then
            go rs ss F d
          else none
        | Int.ofNat sN =>
          let sD2 := Int.ofNat (Nat.mul s.den s.den)
          let shift := Int.ofNat (Nat.mul (Nat.mul r.rDen (Nat.mul sN sN)) T.den)
          let ok0 := intLe 0 (Int.add (Int.mul v0 sD2) shift)
          let ok1 := intLe 0 (Int.add (Int.mul v1 sD2) shift)
          let ok2 := intLe 0 (Int.add (Int.mul v2 sD2) shift)
          if !(ok0 && ok1 && ok2) then none
          else
            -- -(wNum / wDen) * (L/rDen + sN^2/sD^2) / (2 * sN / sD)
            -- = (-wNum) * ((c0*sD^2 + rDen*sN^2) + ca*sD^2*a + cb*sD^2*b) / (2 * wDen * rDen * sN * sD)
            let dr := Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 r.wDen) r.rDen) sN) s.den
            let g := Nat.gcd d dr
            let sF := Nat.div dr g
            let sR := Nat.div d g
            let d' := Nat.mul d sF
            let F1 := if Nat.beq sF 1 then F else scale2D (Int.ofNat sF) F
            let negFac := Int.neg (Int.ofNat (Nat.mul r.wNum sR))
            let c0Num := Int.add (Int.mul r.line.c0 sD2) (Int.ofNat (Nat.mul r.rDen (Nat.mul sN sN)))
            let caNum := Int.mul r.line.ca sD2
            let cbNum := Int.mul r.line.cb sD2
            let F2 := addMonom2D F1 0 0 (Int.mul negFac c0Num)
            let F3 := addMonom2D F2 1 0 (Int.mul negFac caNum)
            let F4 := addMonom2D F3 0 1 (Int.mul negFac cbNum)
            go rs ss F4 d'
    | _, _, _, _ => none
  go rhcs rhcS F0 den0

/-- Validate and fold `ep3s` with weights `th / thetaDen` (`0 ≤ th ≤ thetaDen`) into `(C_y, denC)`. -/
def foldEp3s (C0 : Poly1DInt) (den0 : Nat) (ep3s : List Ep3Spec)
    (thetaDen : Nat) (thetaE : List Nat) : Option (Poly1DInt × Nat) :=
  if Nat.beq thetaDen 0 then none
  else
    let rec go : List Ep3Spec → List Nat → Poly1DInt → Nat → Option (Poly1DInt × Nat)
      | [], [], C, d => some (C, d)
      | e :: es, th :: ths, C, d =>
        if Nat.beq e.t.den 0 || Nat.beq e.wDen 0 || Nat.blt thetaDen th then none
        else if Nat.beq th 0 || Nat.beq e.wNum 0 then
          go es ths C d
        else
          let td := e.t.den
          let td2 := Nat.mul td td
          let td3 := Nat.mul td2 td
          let de := Nat.mul (Nat.mul e.wDen thetaDen) td3
          let g := Nat.gcd d de
          let sC := Nat.div de g
          let sE := Nat.div d g
          let d' := Nat.mul d sC
          let C1 := if Nat.beq sC 1 then C else scale1D (Int.ofNat sC) C
          let fac := Int.ofNat (Nat.mul (Nat.mul e.wNum th) sE)
          let tn := e.t.num
          let tn2 := Int.mul tn tn
          let tn3 := Int.mul tn2 tn
          let tdI := Int.ofNat td
          let td2I := Int.ofNat td2
          let td3I := Int.ofNat td3
          -- (td*y - tn)^3 = -tn^3 + 3*td*tn^2*y - 3*td^2*tn*y^2 + td^3*y^3
          let C2 := addMonom1D C1 0 (Int.mul fac (Int.neg tn3))
          let C3 := addMonom1D C2 1 (Int.mul fac (Int.mul 3 (Int.mul tdI tn2)))
          let C4 := addMonom1D C3 2 (Int.mul fac (Int.mul (-3) (Int.mul td2I tn)))
          let C5 := addMonom1D C4 3 (Int.mul fac td3I)
          go es ths C5 d'
      | _, _, _, _ => none
    go ep3s thetaE C0 den0

/-! ## Outward `2^(-truncBits)` Truncation (`trunc48`) -/

/-- Outward floor truncation of `F_vw(v, w) / D1` to `Q_F(v, w) / 2^T`.
Since `v^i w^j ≥ 0` on `Δ₂`, flooring every coefficient lowers `F_vw` everywhere on `Δ₂`
with **zero** constant-term loss! -/
def truncF2D (Fvw : Poly2DInt) (D1 : Nat) (T : Nat) : Poly2DInt :=
  let dInt := Int.ofNat D1
  let truncRow (r : Poly1DInt) : Poly1DInt :=
    r.map (fun c => Int.ediv (intShiftL c T) dInt)
  Fvw.map truncRow

/-- Build the 1D `y`-part `(q0, qv, qw)` (each a `Vec13`) truncated outwardly to `2^(-T)`
from `A_y, B_y` (denominator `denP`) and `C_eff` (denominator `denC`) on `T × [ya, yb]`.
Returns `(q0, qv, qw)` where:
* `q0(0), qv(0), qw(0)` are ready to add into `Q_F(0,0), Q_F(1,0), Q_F(0,1)`
* odd `s`-degree remainders are subtracted from `q0(0)` before flooring so `Q_Y / 2^T ≤ a·A + b·B + C_eff`. -/
def buildTruncYPart (A_d B_d C_d : Poly1DInt) (denP denC : Nat) (T : TriI)
    (ya yb : RatQ) (truncBits : Nat) : Vec13 × Vec13 × Vec13 :=
  -- Common denominator of ya, yb: dy = lcm(ya.den, yb.den)
  let gY := Nat.gcd ya.den yb.den
  let sYa := Nat.div yb.den gY
  let sYb := Nat.div ya.den gY
  let dy := Nat.mul ya.den sYa
  let yaN := Int.mul ya.num (Int.ofNat sYa)
  let ybN := Int.mul yb.num (Int.ofNat sYb)
  let yM := Int.add yaN ybN         -- y(s) = (yM + yH * s) / (2 * dy)
  let yH := Int.sub ybN yaN
  let den2Y := Nat.add dy dy
  -- Expand A(y(s)) * den2Y^5, B(y(s)) * den2Y^4, C(y(s)) * den2Y^12
  let As5 := expand1DHom A_d yM yH den2Y 5
  let Bs4 := expand1DHom B_d yM yH den2Y 4
  let Cs12 := expand1DHom C_d yM yH den2Y 12
  -- Common denominator D_pc = lcm(denP, denC)
  let gPC := Nat.gcd denP denC
  let sP := Nat.div denC gPC
  let sC := Nat.div denP gPC
  let dPC := Nat.mul denP sP
  -- Scale everything to denominator D2 = dPC * T.den * den2Y^12
  let p7 := natPow den2Y 7
  let p8 := Nat.mul p7 den2Y
  let p12 := Nat.mul p8 (natPow den2Y 4)
  let facA := Int.ofNat (Nat.mul sP p7)
  let facB := Int.ofNat (Nat.mul sP p8)
  let facC := Int.ofNat (Nat.mul sC T.den)
  let As := scale1D facA As5
  let Bs := scale1D facB Bs4
  let Cs := scale1D facC Cs12
  let da1 := Int.sub T.a1 T.a0
  let da2 := Int.sub T.a2 T.a0
  let db1 := Int.sub T.b1 T.b0
  let db2 := Int.sub T.b2 T.b0
  let D2 := Nat.mul (Nat.mul dPC T.den) p12
  let d2Int := Int.ofNat D2
  -- Raw coefficients at degree k:
  -- c0_k = a0*As[k] + b0*Bs[k] + Cs[k]
  -- cv_k = da1*As[k] + db1*Bs[k]
  -- cw_k = da2*As[k] + db2*Bs[k]
  let raw0 (k : Nat) : Int :=
    Int.add (Int.add (Int.mul T.a0 (get1D As k)) (Int.mul T.b0 (get1D Bs k))) (get1D Cs k)
  let rawV (k : Nat) : Int :=
    Int.add (Int.mul da1 (get1D As k)) (Int.mul db1 (get1D Bs k))
  let rawW (k : Nat) : Int :=
    Int.add (Int.mul da2 (get1D As k)) (Int.mul db2 (get1D Bs k))
  let fl (c : Int) : Int := Int.ediv (intShiftL c truncBits) d2Int
  let flRem (c : Int) : Int × Int :=
    let sc := intShiftL c truncBits
    (Int.ediv sc d2Int, Int.emod sc d2Int)
  -- Odd degrees k = 1, 3, 5, 7, 9, 11: accumulate remainders into errOdd
  let (q0_1, r0_1) := flRem (raw0 1);   let (qv_1, rv_1) := flRem (rawV 1);   let (qw_1, rw_1) := flRem (rawW 1)
  let (q0_3, r0_3) := flRem (raw0 3);   let (qv_3, rv_3) := flRem (rawV 3);   let (qw_3, rw_3) := flRem (rawW 3)
  let (q0_5, r0_5) := flRem (raw0 5);   let (qv_5, rv_5) := flRem (rawV 5);   let (qw_5, rw_5) := flRem (rawW 5)
  let (q0_7, r0_7) := flRem (raw0 7);   let (qv_7, rv_7) := flRem (rawV 7);   let (qw_7, rw_7) := flRem (rawW 7)
  let (q0_9, r0_9) := flRem (raw0 9);   let (qv_9, rv_9) := flRem (rawV 9);   let (qw_9, rw_9) := flRem (rawW 9)
  let (q0_11, r0_11) := flRem (raw0 11); let (qv_11, rv_11) := flRem (rawV 11); let (qw_11, rw_11) := flRem (rawW 11)
  let e0 := Int.add (Int.add (Int.add r0_1 r0_3) (Int.add r0_5 r0_7)) (Int.add r0_9 r0_11)
  let eV := Int.add (Int.add (Int.add rv_1 rv_3) (Int.add rv_5 rv_7)) (Int.add rv_9 rv_11)
  let eW := Int.add (Int.add (Int.add rw_1 rw_3) (Int.add rw_5 rw_7)) (Int.add rw_9 rw_11)
  let errOdd := Int.add (Int.add e0 eV) eW
  -- Even degrees k = 0, 2, 4, 6, 8, 10, 12 (subtract errOdd from raw0 0 before flooring!)
  let q0_0 := Int.ediv (Int.sub (intShiftL (raw0 0) truncBits) errOdd) d2Int
  let q0Vec : Vec13 :=
    ⟨q0_0, q0_1, fl (raw0 2), q0_3, fl (raw0 4), q0_5, fl (raw0 6),
     q0_7, fl (raw0 8), q0_9, fl (raw0 10), q0_11, fl (raw0 12)⟩
  let qvVec : Vec13 :=
    ⟨fl (rawV 0), qv_1, fl (rawV 2), qv_3, fl (rawV 4), qv_5, fl (rawV 6),
     qv_7, fl (rawV 8), qv_9, fl (rawV 10), qv_11, fl (rawV 12)⟩
  let qwVec : Vec13 :=
    ⟨fl (rawW 0), qw_1, fl (rawW 2), qw_3, fl (rawW 4), qw_5, fl (rawW 6),
     qw_7, fl (rawW 8), qw_9, fl (rawW 10), qw_11, fl (rawW 12)⟩
  (q0Vec, qvVec, qwVec)

/-! ## Homogeneous Degree-8 Evaluation of `P_trunc` at `(u, v, w) = (1, 2^B, 2^(9B))` -/

/-- Sum of `|c|` over a `Vec13`. -/
def l1Vec13 (v : Vec13) : Nat :=
  Nat.add
    (Nat.add (Nat.add (Int.natAbs v.v0) (Int.natAbs v.v1))
      (Nat.add (Int.natAbs v.v2) (Int.natAbs v.v3)))
    (Nat.add
      (Nat.add (Nat.add (Int.natAbs v.v4) (Int.natAbs v.v5))
        (Nat.add (Int.natAbs v.v6) (Int.natAbs v.v7)))
      (Nat.add (Nat.add (Int.natAbs v.v8) (Int.natAbs v.v9))
        (Nat.add (Nat.add (Int.natAbs v.v10) (Int.natAbs v.v11)) (Int.natAbs v.v12))))

/-- Evaluate `hom_8(Q_F)(1, 2^B, 2^(9B)) = ∑_{iv+iw ≤ 8} qF(iv, iw) · 2^(B*(iv + 9*iw)) · sAB^(8 - iv - iw)`
using pure Horner in `sAB` (8 calls to `mulSAB`, zero big-int multiplications!). -/
def evalHom8F (ctx : Ctx2D) (QF : Poly2DInt) : Int :=
  let B := ctx.B
  let B9 := ctx.B9
  let slot (iv iw : Nat) : Int :=
    let c := get2D QF iv iw
    if intIsZero c then 0
    else intShiftL c (Nat.add (Nat.mul iv B) (Nat.mul iw B9))
  -- Total degree d slice: sum_{iw=0}^d slot(d - iw, iw)
  let rec sumDeg (d : Nat) : Nat → Int → Int
    | 0, acc     => Int.add acc (slot d 0)
    | iw + 1, acc => sumDeg d iw (Int.add acc (slot (Nat.sub d (Nat.add iw 1)) (Nat.add iw 1)))
  let s0 := sumDeg 0 0 0
  let s1 := sumDeg 1 1 0
  let s2 := sumDeg 2 2 0
  let s3 := sumDeg 3 3 0
  let s4 := sumDeg 4 4 0
  let s5 := sumDeg 5 5 0
  let s6 := sumDeg 6 6 0
  let s7 := sumDeg 7 7 0
  let s8 := sumDeg 8 8 0
  let a1 := Int.add (mulSAB ctx s0) s1
  let a2 := Int.add (mulSAB ctx a1) s2
  let a3 := Int.add (mulSAB ctx a2) s3
  let a4 := Int.add (mulSAB ctx a3) s4
  let a5 := Int.add (mulSAB ctx a4) s5
  let a6 := Int.add (mulSAB ctx a5) s6
  let a7 := Int.add (mulSAB ctx a6) s7
  Int.add (mulSAB ctx a7) s8

/-- Evaluate `hom_8(c0 + cv·v + cw·w)(1, 2^B, 2^(9B))` via `mulSAB7`. -/
def evalHom8Lin (ctx : Ctx2D) (c0 cv cw : Int) : Int :=
  if intIsZero c0 && intIsZero cv && intIsZero cw then 0
  else
    let lin := Int.add (Int.add (mulSAB ctx c0) (intShiftL cv ctx.B)) (intShiftL cw ctx.B9)
    mulSAB7 ctx lin

/-- Assemble `Vec13` of `s^0..s^12` degree-8 homogenized values of `P_trunc` at `(1, 2^B, 2^(9B))`
and its `L1` majorant `M_P = 6561 * (l1(QF) + l1(q0) + l1(qv) + l1(qw))`. -/
def evalTruncPacked (ctx : Ctx2D) (QF : Poly2DInt) (q0 qv qw : Vec13) : Vec13 × Nat :=
  let hF := evalHom8F ctx QF
  let h0 := Int.add hF (evalHom8Lin ctx q0.v0 qv.v0 qw.v0)
  let vec : Vec13 :=
    ⟨h0,
     evalHom8Lin ctx q0.v1 qv.v1 qw.v1,
     evalHom8Lin ctx q0.v2 qv.v2 qw.v2,
     evalHom8Lin ctx q0.v3 qv.v3 qw.v3,
     evalHom8Lin ctx q0.v4 qv.v4 qw.v4,
     evalHom8Lin ctx q0.v5 qv.v5 qw.v5,
     evalHom8Lin ctx q0.v6 qv.v6 qw.v6,
     evalHom8Lin ctx q0.v7 qv.v7 qw.v7,
     evalHom8Lin ctx q0.v8 qv.v8 qw.v8,
     evalHom8Lin ctx q0.v9 qv.v9 qw.v9,
     evalHom8Lin ctx q0.v10 qv.v10 qw.v10,
     evalHom8Lin ctx q0.v11 qv.v11 qw.v11,
     evalHom8Lin ctx q0.v12 qv.v12 qw.v12⟩
  let sumL1 := Nat.add (Nat.add (l1Poly2D QF) (l1Vec13 q0)) (Nat.add (l1Vec13 qv) (l1Vec13 qw))
  (vec, Nat.mul 6561 sumL1)

/-! ## Double-Symmetry `S_TAB` Transform & Leaf Checkers -/

/-- Transform `remS : Vec13` (coefficients of `s^0..s^12`) into the 13 homogeneous `(t, sp)`
Bernstein slices `H_0..H_12` (`s = sp - t`) using exact even/odd double symmetry, and check
`checkPackedNonneg top` on every slice. -/
def checkBernSlices (top : Nat) (v : Vec13) : Bool :=
  let p0 := Int.add v.v0 v.v12;   let m0 := Int.sub v.v0 v.v12
  let p1 := Int.add v.v1 v.v11;   let m1 := Int.sub v.v1 v.v11
  let p2 := Int.add v.v2 v.v10;   let m2 := Int.sub v.v2 v.v10
  let p3 := Int.add v.v3 v.v9;    let m3 := Int.sub v.v3 v.v9
  let p4 := Int.add v.v4 v.v8;    let m4 := Int.sub v.v4 v.v8
  let p5 := Int.add v.v5 v.v7;    let m5 := Int.sub v.v5 v.v7
  let c6 := v.v6
  -- l = 0, 12
  let e0 := Int.add (Int.add p0 p2) (Int.add p4 c6)
  let o0 := Int.neg (Int.add (Int.add p1 p3) p5)
  if !(checkPackedNonneg top (Int.add e0 o0) && checkPackedNonneg top (Int.sub e0 o0)) then false
  else
  -- l = 1, 11
  let e1 := Int.add (Int.add (Int.mul 12 m0) (Int.mul 8 m2)) (Int.mul 4 m4)
  let o1 := Int.add (Int.add (Int.mul (-10) m1) (Int.mul (-6) m3)) (Int.mul (-2) m5)
  if !(checkPackedNonneg top (Int.add e1 o1) && checkPackedNonneg top (Int.sub e1 o1)) then false
  else
  -- l = 2, 10
  let e2 := Int.add (Int.add (Int.mul 66 p0) (Int.mul 26 p2)) (Int.add (Int.mul 2 p4) (Int.mul (-6) c6))
  let o2 := Int.add (Int.add (Int.mul (-44) p1) (Int.mul (-12) p3)) (Int.mul 4 p5)
  if !(checkPackedNonneg top (Int.add e2 o2) && checkPackedNonneg top (Int.sub e2 o2)) then false
  else
  -- l = 3, 9
  let e3 := Int.add (Int.add (Int.mul 220 m0) (Int.mul 40 m2)) (Int.mul (-12) m4)
  let o3 := Int.add (Int.add (Int.mul (-110) m1) (Int.mul (-2) m3)) (Int.mul 10 m5)
  if !(checkPackedNonneg top (Int.add e3 o3) && checkPackedNonneg top (Int.sub e3 o3)) then false
  else
  -- l = 4, 8
  let e4 := Int.add (Int.add (Int.mul 495 p0) (Int.mul 15 p2)) (Int.add (Int.mul (-17) p4) (Int.mul 15 c6))
  let o4 := Int.add (Int.add (Int.mul (-165) p1) (Int.mul 27 p3)) (Int.mul (-5) p5)
  if !(checkPackedNonneg top (Int.add e4 o4) && checkPackedNonneg top (Int.sub e4 o4)) then false
  else
  -- l = 5, 7
  let e5 := Int.add (Int.add (Int.mul 792 m0) (Int.mul (-48) m2)) (Int.mul 8 m4)
  let o5 := Int.add (Int.add (Int.mul (-132) m1) (Int.mul 36 m3)) (Int.mul (-20) m5)
  if !(checkPackedNonneg top (Int.add e5 o5) && checkPackedNonneg top (Int.sub e5 o5)) then false
  else
  -- l = 6
  let e6 := Int.add (Int.add (Int.mul 924 p0) (Int.mul (-84) p2)) (Int.add (Int.mul 28 p4) (Int.mul (-20) c6))
  checkPackedNonneg top e6

/-- Subtract two `Vec13` vectors componentwise. -/
def subVec13 (a b : Vec13) : Vec13 :=
  ⟨Int.sub a.v0 b.v0, Int.sub a.v1 b.v1, Int.sub a.v2 b.v2, Int.sub a.v3 b.v3,
   Int.sub a.v4 b.v4, Int.sub a.v5 b.v5, Int.sub a.v6 b.v6, Int.sub a.v7 b.v7,
   Int.sub a.v8 b.v8, Int.sub a.v9 b.v9, Int.sub a.v10 b.v10, Int.sub a.v11 b.v11,
   Int.sub a.v12 b.v12⟩

/-- Add two `Vec13` vectors componentwise. -/
def addVec13 (a b : Vec13) : Vec13 :=
  ⟨Int.add a.v0 b.v0, Int.add a.v1 b.v1, Int.add a.v2 b.v2, Int.add a.v3 b.v3,
   Int.add a.v4 b.v4, Int.add a.v5 b.v5, Int.add a.v6 b.v6, Int.add a.v7 b.v7,
   Int.add a.v8 b.v8, Int.add a.v9 b.v9, Int.add a.v10 b.v10, Int.add a.v11 b.v11,
   Int.add a.v12 b.v12⟩

/-- Left-shift every entry of `Vec13` by `k` bits (multiply by `2^k`). -/
def shiftVec13 (v : Vec13) (k : Nat) : Vec13 :=
  if Nat.beq k 0 then v
  else
    ⟨intShiftL v.v0 k, intShiftL v.v1 k, intShiftL v.v2 k, intShiftL v.v3 k,
     intShiftL v.v4 k, intShiftL v.v5 k, intShiftL v.v6 k, intShiftL v.v7 k,
     intShiftL v.v8 k, intShiftL v.v9 k, intShiftL v.v10 k, intShiftL v.v11 k,
     intShiftL v.v12 k⟩

/-- Check a 0-split 3D homogeneous Bernstein leaf on `T × [ya, yb]`. -/
def checkLeafBern (ctx0 : Ctx2D) (F_eff : Poly2DInt) (denF : Nat)
    (A_d B_d C_eff : Poly1DInt) (denP denC : Nat) (T : TriI) (ya yb : RatQ)
    (cert : BernCert) : Bool :=
  if Nat.beq cert.ctxBits 0 then false
  else
    let ctx := getCtx ctx0 cert.ctxBits
    let Fvw := expandF2DHom F_eff T
    let D1 := Nat.mul denF (natPow T.den 8)
    let QF := truncF2D Fvw D1 cert.truncBits
    let (q0, qv, qw) := buildTruncYPart A_d B_d C_eff denP denC T ya yb cert.truncBits
    let (pVec, majP) := evalTruncPacked ctx QF q0 qv qw
    let majTot := Nat.mul 924 majP
    Nat.blt (Nat.mul 2 majTot) ctx.Xnat && checkBernSlices ctx.TOP pVec

/-- Check a 5-block 3D Putinar/SOS leaf on `T × [ya, yb]`. -/
def checkLeafSOS (ctx0 : Ctx2D) (F_eff : Poly2DInt) (denF : Nat)
    (A_d B_d C_eff : Poly1DInt) (denP denC : Nat) (T : TriI) (ya yb : RatQ)
    (cert : SOSCert) : Bool :=
  if Nat.beq cert.ctxBits 0 || Nat.beq cert.pBits 0 then false
  else
    let ctx := getCtx ctx0 cert.ctxBits
    let Fvw := expandF2DHom F_eff T
    let D1 := Nat.mul denF (natPow T.den 8)
    let QF := truncF2D Fvw D1 cert.truncBits
    let (q0, qv, qw) := buildTruncYPart A_d B_d C_eff denP denC T ya yb cert.truncBits
    let (pVec, majP) := evalTruncPacked ctx QF q0 qv qw
    let pScaled := shiftVec13 pVec cert.dShift
    let majP' := Nat.shiftLeft majP cert.dShift
    let W := cert.pBits
    let half := Nat.shiftLeft 1 (Nat.sub W 1)
    let mask := Nat.sub (Nat.shiftLeft 1 W) 1
    let (vQ0, mQ0) := evalQ0List ctx W mask half cert.q0
    let (vQs, mQs) := evalQsList ctx W mask half cert.qs
    let (vUV, mUV) := evalQ2DList ctx W mask half cert.quv
    let (vVW, mVW) := evalQ2DList ctx W mask half cert.qvw
    let (vWU, mWU) := evalQ2DList ctx W mask half cert.qwu
    let sos2D := Int.add (Int.add (intShiftL vUV ctx.B) (intShiftL vVW (Nat.add ctx.B ctx.B9)))
      (intShiftL vWU ctx.B9)
    let sos3D := addVec13 vQ0 vQs
    let sosAll : Vec13 :=
      ⟨Int.add sos3D.v0 sos2D, sos3D.v1, sos3D.v2, sos3D.v3, sos3D.v4, sos3D.v5, sos3D.v6,
       sos3D.v7, sos3D.v8, sos3D.v9, sos3D.v10, sos3D.v11, sos3D.v12⟩
    let remVec := subVec13 pScaled sosAll
    let majSOS := Nat.add (Nat.add mQ0 mQs) (Nat.add (Nat.add mUV mVW) mWU)
    let majTot := Nat.mul 924 (Nat.add majP' majSOS)
    Nat.blt (Nat.mul 2 majTot) ctx.Xnat && checkBernSlices ctx.TOP remVec

/-! ## `TriTree` and `SplitTree` Walkers -/

/-- Verify a `TriTree` on `T × [ya, yb]` under fixed minorized `(F_eff, denF, A_d, B_d, C_eff, denP, denC)`. -/
def checkTriTree (ctx0 : Ctx2D) (F_eff : Poly2DInt) (denF : Nat)
    (A_d B_d C_eff : Poly1DInt) (denP denC : Nat)
    (T : TriI) (ya yb : RatQ) : TriTree → Bool
  | .triCutY ym lo hi =>
    Nat.blt 0 ym.den && ratLe ya ym && ratLe ym yb
    && checkTriTree ctx0 F_eff denF A_d B_d C_eff denP denC T ya ym lo
    && checkTriTree ctx0 F_eff denF A_d B_d C_eff denP denC T ym yb hi
  | .triBisect edge l r =>
    let (tL, tR) := bisectTri T edge
    checkTriTree ctx0 F_eff denF A_d B_d C_eff denP denC tL ya yb l
    && checkTriTree ctx0 F_eff denF A_d B_d C_eff denP denC tR ya yb r
  | .triLeafBern cert =>
    checkLeafBern ctx0 F_eff denF A_d B_d C_eff denP denC T ya yb cert
  | .triLeafSOS cert =>
    checkLeafSOS ctx0 F_eff denF A_d B_d C_eff denP denC T ya yb cert

/-- Verify a `SplitTree` against pre-densified `(spec, F_d, A_d, B_d, C_d)` on H-rep `H` and `[ya, yb]`. -/
def checkSplitTree (ctx0 : Ctx2D) (spec : Poly3DSpec)
    (F_d : Poly2DInt) (A_d B_d C_d : Poly1DInt)
    (H : List LineI) (ya yb : RatQ) : SplitTree → Bool
  | .cutLine L pos neg =>
    checkSplitTree ctx0 spec F_d A_d B_d C_d (L :: H) ya yb pos
    && checkSplitTree ctx0 spec F_d A_d B_d C_d (negLine L :: H) ya yb neg
  | .cutY t lo hi =>
    Nat.blt 0 t.den && ratLe ya t && ratLe t yb
    && checkSplitTree ctx0 spec F_d A_d B_d C_d H ya t lo
    && checkSplitTree ctx0 spec F_d A_d B_d C_d H t yb hi
  | .triNode T i0 i1 i2 minor sub =>
    Nat.blt 0 T.den
    && intLt 0 (triDet T)
    && checkEdgeWitness H i0 (triEdge0 T)
    && checkEdgeWitness H i1 (triEdge1 T)
    && checkEdgeWitness H i2 (triEdge2 T)
    && match foldHinges F_d spec.denP spec.hinges minor.thetaDen minor.thetaH with
       | none => false
       | some (F1, d1) =>
         match foldRhcs F1 d1 T spec.rhcs minor.rhcS with
         | none => false
         | some (F_eff, denF) =>
           match foldEp3s C_d spec.denP spec.ep3s minor.thetaDen minor.thetaE with
           | none => false
           | some (C_eff, denC) =>
             checkTriTree ctx0 F_eff denF A_d B_d C_eff spec.denP denC T ya yb sub

/-! ## State-Level Pre-Truncation Check (`checkStateLowerBound`) -/

def checkHingesLower : List HingeSpec → List HingeSpec → Bool
  | [], [] => true
  | h :: hs, hT :: hTs =>
    decide (h.line = hT.line) && Nat.blt 0 h.wDen && Nat.blt 0 hT.wDen
    && Nat.ble (Nat.mul hT.wNum h.wDen) (Nat.mul h.wNum hT.wDen)
    && checkHingesLower hs hTs
  | _, _ => false

def checkEp3sLower : List Ep3Spec → List Ep3Spec → Bool
  | [], [] => true
  | e :: es, eT :: eTs =>
    decide (e.t = eT.t) && Nat.blt 0 e.t.den && Nat.blt 0 e.wDen && Nat.blt 0 eT.wDen
    && Nat.ble (Nat.mul eT.wNum e.wDen) (Nat.mul e.wNum eT.wDen)
    && checkEp3sLower es eTs
  | _, _ => false

def checkRhcsLower : List RhcSpec → List RhcSpec → Bool
  | [], [] => true
  | r :: rs, rT :: rTs =>
    decide (r.line = rT.line) && Nat.beq r.rDen rT.rDen && Nat.blt 0 r.rDen
    && Nat.blt 0 r.wDen && Nat.blt 0 rT.wDen
    && Nat.ble (Nat.mul r.wNum rT.wDen) (Nat.mul rT.wNum r.wDen)
    && checkRhcsLower rs rTs
  | _, _ => false

/-- Check basic well-formedness of `Poly3DSpec` (positive denominators, valid degrees, `K ≥ 0`). -/
def checkSpecWF (spec : Poly3DSpec) : Bool :=
  Nat.blt 0 spec.denP
  && Nat.blt 0 spec.K.den
  && intLe 0 spec.K.num
  && checkFTermsDeg spec.fTerms
  && checkYTermsDeg 5 spec.aTerms
  && checkYTermsDeg 4 spec.bTerms
  && checkYTermsDeg 12 spec.cTerms

/-- Verify that `evalFull specT a b y ≤ evalFull spec a b y` on ALL of `T₀ × [0, K]`
(for `K = spec.K`, or any `0 ≤ y ≤ yMax`).
Uses exact `ℓ₁` bound over monomials of `spec - specT` on `|a| ≤ 1, 0 ≤ b ≤ 1, 0 ≤ y ≤ yMax`. -/
def checkStateLowerBoundOn (spec specT : Poly3DSpec) (yMax : RatQ) : Bool :=
  checkSpecWF spec && checkSpecWF specT
  && Nat.blt 0 yMax.den && intLe 0 yMax.num
  && checkHingesLower spec.hinges specT.hinges
  && checkEp3sLower spec.ep3s specT.ep3s
  && checkRhcsLower spec.rhcs specT.rhcs
  && (
    let g := Nat.gcd spec.denP specT.denP
    let s1 := Int.ofNat (Nat.div specT.denP g)
    let s2 := Int.ofNat (Nat.div spec.denP g)
    let F1 := fTermsToDense spec.fTerms;  let F2 := fTermsToDense specT.fTerms
    let A1 := yTermsToDense spec.aTerms;  let A2 := yTermsToDense specT.aTerms
    let B1 := yTermsToDense spec.bTerms;  let B2 := yTermsToDense specT.bTerms
    let C1 := yTermsToDense spec.cTerms;  let C2 := yTermsToDense specT.cTerms
    let Kn := yMax.num
    let Kd := Int.ofNat yMax.den
    let Kd12 := intPow Kd 12
    -- Constant term difference: (F1(0,0) + C1(0)) * s1 - (F2(0,0) + C2(0)) * s2
    let dF00 := Int.sub (Int.mul s1 (get2D F1 0 0)) (Int.mul s2 (get2D F2 0 0))
    let dC0  := Int.sub (Int.mul s1 (get1D C1 0))   (Int.mul s2 (get1D C2 0))
    let constDiff := Int.mul (Int.add dF00 dC0) Kd12
    -- Sum |dF(ia, ib)| for (ia, ib) ≠ (0, 0), ia + ib ≤ 8
    let rec sumF (ib : Nat) (ia : Nat) (acc : Nat) : Nat :=
      let acc' :=
        if Nat.beq ia 0 && Nat.beq ib 0 then acc
        else
          let df := Int.sub (Int.mul s1 (get2D F1 ia ib)) (Int.mul s2 (get2D F2 ia ib))
          Nat.add acc (Int.natAbs df)
      match ia with
      | 0     => acc'
      | k + 1 => sumF ib k acc'
    let rec sumFAll : Nat → Nat → Nat
      | 0, acc     => sumF 0 8 acc
      | ib + 1, acc => sumFAll ib (sumF (Nat.add ib 1) (Nat.sub 8 (Nat.add ib 1)) acc)
    let errF := Int.mul (Int.ofNat (sumFAll 8 0)) Kd12
    -- Sum |dA(k)| * Kn^k * Kd^(12-k), |dB(k)| * ..., |dC(k)| * ... (k = 1..12 for C)
    let rec sumY (P1 P2 : Poly1DInt) : Nat → Int → Int
      | 0, acc => acc
      | k + 1, acc =>
        let dk := Int.sub (Int.mul s1 (get1D P1 k)) (Int.mul s2 (get1D P2 k))
        let term := Int.mul (Int.ofNat (Int.natAbs dk)) (Int.mul (intPow Kn k) (intPow Kd (Nat.sub 12 k)))
        sumY P1 P2 k (Int.add acc term)
    let errA := sumY A1 A2 6 0
    let errB := sumY B1 B2 5 0
    -- For C, exclude k = 0 (already folded into constDiff!)
    let rec sumC : Nat → Int → Int
      | 0, acc => acc
      | k + 1, acc =>
        let idx := Nat.add k 1
        let dk := Int.sub (Int.mul s1 (get1D C1 idx)) (Int.mul s2 (get1D C2 idx))
        let term := Int.mul (Int.ofNat (Int.natAbs dk)) (Int.mul (intPow Kn idx) (intPow Kd (Nat.sub 12 idx)))
        sumC k (Int.add acc term)
    let errC := sumC 12 0
    let errTot := Int.add (Int.add errF errA) (Int.add errB errC)
    intLe errTot constDiff
  )

/-! ## 0-BnB 3-Vertex Affine Tail Checker (`checkTail3D`, `y ≥ K`, `j = 1..12`) -/

/-- Exact binomial coefficient `C(n, k)` for `n ≤ 12`. -/
def binom12 : Nat → Nat → Nat
  | _, 0         => 1
  | 0, _ + 1     => 0
  | n + 1, k + 1 => Nat.add (binom12 n k) (binom12 n (Nat.add k 1))

/-- Fold all `ep3` terms with `t_q ≤ K` (full weight `θ = 1`) into `(C_tail, denT)`. -/
def foldTailEp3s (C0 : Poly1DInt) (den0 : Nat) (K : RatQ) : List Ep3Spec → Option (Poly1DInt × Nat)
  | [] => some (C0, den0)
  | e :: es =>
    if Nat.beq e.t.den 0 || Nat.beq e.wDen 0 then none
    else if Nat.beq e.wNum 0 || !ratLe e.t K then
      foldTailEp3s C0 den0 K es
    else
      let td := e.t.den
      let td2 := Nat.mul td td
      let td3 := Nat.mul td2 td
      let de := Nat.mul e.wDen td3
      let g := Nat.gcd den0 de
      let sC := Nat.div de g
      let sE := Nat.div den0 g
      let d' := Nat.mul den0 sC
      let C1 := if Nat.beq sC 1 then C0 else scale1D (Int.ofNat sC) C0
      let fac := Int.ofNat (Nat.mul e.wNum sE)
      let tn := e.t.num
      let tn2 := Int.mul tn tn
      let tn3 := Int.mul tn2 tn
      let tdI := Int.ofNat td; let td2I := Int.ofNat td2; let td3I := Int.ofNat td3
      let C2 := addMonom1D C1 0 (Int.mul fac (Int.neg tn3))
      let C3 := addMonom1D C2 1 (Int.mul fac (Int.mul 3 (Int.mul tdI tn2)))
      let C4 := addMonom1D C3 2 (Int.mul fac (Int.mul (-3) (Int.mul td2I tn)))
      let C5 := addMonom1D C4 3 (Int.mul fac td3I)
      foldTailEp3s C5 d' K es

/-- Exact 0-BnB 3-vertex affine check for all tail derivatives `j = 1..12` at `y = K`:
for every `j ∈ {1..12}`, verifies `a · A^(j)(K)/j! + b · B^(j)(K)/j! + C_tail^(j)(K)/j! ≥ 0`
at all 3 vertices `(-1, 0), (1, 0), (0, 1)` of `T₀` (36 pure-`Int` checks). -/
def checkTail3D (spec : Poly3DSpec) : Bool :=
  if !checkSpecWF spec then false
  else
    let A0 := yTermsToDense spec.aTerms
    let B0 := yTermsToDense spec.bTerms
    let C0 := yTermsToDense spec.cTerms
    match foldTailEp3s C0 spec.denP spec.K spec.ep3s with
    | none => false
    | some (C_tail, denT) =>
      -- Scale A0, B0 from spec.denP to denT (denP divides denT)
      let sc := Int.ofNat (Nat.div denT spec.denP)
      let A_tail := scale1D sc A0
      let B_tail := scale1D sc B0
      let Kn := spec.K.num
      let Kd := Int.ofNat spec.K.den
      -- Compute Kd^(12 - j) * (1/j!) d^j/dy^j P(K) = ∑_{k=j}^{12} c_k * C(k,j) * Kn^(k-j) * Kd^(12-k)
      let tcoeff (P : Poly1DInt) (j : Nat) : Int :=
        let rec go : Nat → Int → Int
          | 0, acc => acc
          | step + 1, acc =>
            let k := Nat.add j step
            let ck := get1D P k
            let term := Int.mul ck (Int.mul (Int.ofNat (binom12 k j))
              (Int.mul (intPow Kn (Nat.sub k j)) (intPow Kd (Nat.sub 12 k))))
            go step (Int.add acc term)
        go (Nat.sub 13 j) 0
      let rec checkJ : Nat → Bool
        | 0 => true
        | m + 1 =>
          let j := Nat.add m 1
          let aj := tcoeff A_tail j
          let bj := tcoeff B_tail j
          let cj := tcoeff C_tail j
          intLe 0 (Int.sub cj aj)
          && intLe 0 (Int.add cj aj)
          && intLe 0 (Int.add cj bj)
          && checkJ m
      checkJ 12

/-! ## Top-Level Entry Points (`checkPanel3D`, `checkPoly3D`) -/

/-- Verify `evalFull spec a b y ≥ 0` on `T₀ × [panel.ya, panel.yb]` (`0 ≤ ya ≤ yb`),
checking `specT ≤ spec` on `T₀ × [0, yb]` and running `panel.tree` on `T₀ × [ya, yb]`. -/
def checkPanel3D (spec : Poly3DSpec) (panel : PanelCert3D) : Bool :=
  Nat.blt 0 panel.ya.den && Nat.blt 0 panel.yb.den
  && intLe 0 panel.ya.num && ratLe panel.ya panel.yb
  && checkStateLowerBoundOn spec panel.specT panel.yb
  && (
    let F_d := fTermsToDense panel.specT.fTerms
    let A_d := yTermsToDense panel.specT.aTerms
    let B_d := yTermsToDense panel.specT.bTerms
    let C_d := yTermsToDense panel.specT.cTerms
    checkSplitTree ctx160 panel.specT F_d A_d B_d C_d baseLines panel.ya panel.yb panel.tree
  )

/-- Master 3D positivity checker for `spec` on ALL of `T₀ × [0, ∞)`:
1. Verifies `specT ≤ spec` on `T₀ × [0, K]` (`checkStateLowerBoundOn`).
2. Verifies `specT ≥ 0` on `T₀ × [0, K]` via `SplitTree` (`checkSplitTree`).
3. Verifies tail `y ≥ K` (`j = 1..12`) directly on exact `spec` via 0-BnB 3-vertex affine check (`checkTail3D`). -/
def checkPoly3D (spec : Poly3DSpec) (cert : Poly3DCert) : Bool :=
  let zeroQ : RatQ := ⟨0, 1⟩
  checkStateLowerBoundOn spec cert.specT spec.K
  && checkTail3D spec
  && (
    let F_d := fTermsToDense cert.specT.fTerms
    let A_d := yTermsToDense cert.specT.aTerms
    let B_d := yTermsToDense cert.specT.bTerms
    let C_d := yTermsToDense cert.specT.cTerms
    checkSplitTree ctx160 cert.specT F_d A_d B_d C_d baseLines zeroQ spec.K cert.tree
  )

end YuQ9.Cert.Poly3D


