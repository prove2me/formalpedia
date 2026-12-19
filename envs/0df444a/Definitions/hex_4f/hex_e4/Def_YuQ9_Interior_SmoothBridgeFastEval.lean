-- Prove2me | Definitions.hex_4f.hex_e4.Def_YuQ9_Interior_SmoothBridgeFastEval
-- name    : YuQ9_Interior_SmoothBridgeFastEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T03:14:07.618733+00:00
-- url     : https://prove2.me/theorems/4fe4c731-5ce7-5a3f-921e-fa3f937a01bd
-- title:
--   YuQ9.Interior.SmoothBridgeFastEval: verbatim lift of upstream YuQ9/Interior/SmoothBridgeFastEval.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Interior/SmoothBridgeFastEval.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 36 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_b3.hex_b3.Def_YuQ9_Interior_SmoothBridgeEvalB

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Interior.SmoothBridgeFastEval`: Low-RAM Chunked Pure-`Init` Smooth Bridge Evaluator

Zero-rebuild, low-RAM (`< 1 GiB` peak RSS), fast pure-`Init` evaluator complementing
`YuQ9.Interior.SmoothBridgeEval` (which remains untouched so `Slab{00..02,32..36}` require zero
rebuilds):

1. **Quadratic-grid `erfLinErrQuadBall`**: replaces the slow uniform `N = 64..128` Riemann sum
   with quadratic knots `w_k = (k / N)^2 · W₁` (`N = 20` default), beating `N = 256` uniform in
   accuracy while cutting kernel time by `~5–6×`!
2. **Eliminates 2 dead `B.erf` calls per panel** (`erfDeriv6Only` / `erfDeriv10Only`) — definitionally
   equal (`rfl`) to `(erfDerivs6 ...).2` / `(erfDerivs10 ...).2` without forcing `B.erf` on `ivB`.
3. **Hoists `PreState` once per chunk**: consolidates `acc4.{fTerms, bTerms, aTerms, cTerms}`,
   `betaStarBall`, `expY` constants, and `lorenzHinges` once per chunk instead of per panel.
4. **Zero `PanelCert3D` inside `decide +kernel` + witnessed-bound chunk decomposition**: checks
   spec-only `PanelSpecItem` chunks (`≤ 8–10` panels per `theorem`) against explicit `B` upper bounds
   `(rhsBound, dM1Bound, d0Bound, dP1Bound)`, so Lean frees the kernel WHNF cache after every chunk
   and keeps peak RSS `< 1 GiB` even on `200+`-panel `LowBeta` shards!

Soundness proofs live in `YuQ9/Interior/SmoothBridgeFastSound.lean`.
-/

set_option autoImplicit false

namespace YuQ9.Interior.SmoothBridgeFast

open YuHalf.Cert (B)
open YuQ9.Cert (QInt Box3D qAddN qSubN qMulN intBle intBlt intBeq)
open YuQ9.Cert.Base97Eval (RatPair BoxParams SrcState erfLinUniformConsts erfShiftPlainBall
  erfShiftBall erfPanelTermBall erfTailBall betaStarBall evalDualExpectGap)
open YuQ9.Cert.Poly3D (Poly3DSpec PanelCert3D RatQ)
open YuQ9.Cert.LeafPolyBridge
open YuQ9.Interior.SmoothBridge

/-! ## 1. Arbitrary Non-Uniform Knot-List `erfLin` Error Bound (`erfLinErrKnotsBall`) -/

/-- Accumulate `erfPanelTermBall` over `[curW, k_1], [k_1, k_2], ..., [k_m, w1B]` for any
strictly increasing list of positive rational interior knots `0 < k_1 < ... < k_m < w1B`. -/
def erfDiscKnotsAux (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B : B)
    (curB : B) (isPosCur : Bool) (acc : B) : List RatPair → B
  | [] =>
    bsel (B.lt curB w1B)
      (B.withStrict (erfPanelTermBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB curB w1B isPosCur)
        fun term => B.add acc term)
      ⟨0, 0, false⟩
  | k :: rest =>
    let kOk := YuQ9.Cert.Base97Eval.qLt (0, 1) k
    bsel kOk
      (let kB := YuQ9.Cert.Base97Eval.qToB k
       bsel (B.lt curB kB)
         (B.withStrict (erfPanelTermBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB curB kB isPosCur)
           fun term =>
           B.withStrict (B.add acc term) fun acc' =>
           erfDiscKnotsAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B kB true acc' rest)
         ⟨0, 0, false⟩)
      ⟨0, 0, false⟩

/-- Total non-uniform knot-list discretization error `(2 / π) ∑ erfPanelTerm` on `[0, w1B]`
with interior knots `knots`. -/
def erfDiscKnotsBall (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B : B)
    (knots : List RatPair) : B :=
  let sumB := erfDiscKnotsAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B B.zero false B.zero knots
  B.mul (B.div B.two B.piBall) sumB

/-- Certified `Ball96Ext` upper bound for `|E[T_r c · erf(β₀ Y) - c · erf(β_* Y)]|` using an
arbitrary strictly increasing rational knot list `knots` inside `(0, u₁ / α)`. -/
def erfLinErrKnotsBall (beta0B rLoB rHiB bLoB alphaB vLoB vHiB : B)
    (u1B : B := B.ofRat 11 10) (knots : List RatPair := []) : B :=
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
                B.withStrict (erfDiscKnotsBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B knots) fun eDisc =>
                B.withStrict (erfTailBall beta0B w1B) fun eTail =>
                B.mul cNorm (B.add (B.add eShift eDisc) eTail))
               ⟨0, 0, false⟩)
          ⟨0, 0, false⟩))
    ⟨0, 0, false⟩

/-- Accumulate certified `Ball96` expectation RHS upper bound for `erf_lin` terms using the
non-uniform knot-list `erfLinErrKnotsBall` (`knots` shared across `erfLin` terms of the leaf). -/
def foldErfLinRhsKnots (bp : BoxParams) (knots : List RatPair) : List ErfLinUse → B → Bool × B
  | [], acc => (true, acc)
  | u :: rest, acc =>
    let ok := band (YuQ9.Cert.Base97Eval.qLt (0, 1) u.beta0)
              (band (YuQ9.Cert.Base97Eval.qLe (0, 1) u.wPos) (YuQ9.Cert.Base97Eval.qLe (0, 1) u.wNeg))
    if bnot ok then (false, acc)
    else
      let errB := (erfLinErrKnotsBall (YuQ9.Cert.Base97Eval.qToB u.beta0)
        bp.rLoB bp.rHiB bp.bLoB bp.bHiB bp.vLoB bp.vHiB (B.ofRat 11 10) knots).upperBall
      if bnot errB.ok then (false, acc)
      else
        let wSum := B.add (YuQ9.Cert.Base97Eval.qToB u.wPos) (YuQ9.Cert.Base97Eval.qToB u.wNeg)
        foldErfLinRhsKnots bp knots rest (B.add acc (B.mul wSum errB))

/-! ## 2. Dead-`B.erf`-Free Higher Derivatives & Hoisted Per-State Context (`PreState`) -/

/-- Compute ONLY the 6th derivative of `erf(β z)` (`= (erfDerivs6 bB zB).2` by `rfl`),
without evaluating `B.erf (bB * zB)`. -/
def erfDeriv6Only (bB b2B scB zB : B) : B :=
  let (_, _, _, _, _, d5) := expDerivs5 b2B zB
  let _ := bB
  B.mul scB d5

/-- Compute ONLY the 10th derivative of `erf(β z)` (`= (erfDerivs10 bB zB).2` by `rfl`),
without evaluating `B.erf (bB * zB)`. -/
def erfDeriv10Only (bB b2B scB zB : B) : B :=
  let (ds, _) := expDerivs10 b2B zB
  let _ := bB
  B.mul scB ds.v9

/-- Precomputed `exp_y` entry `(gB, wNetB, wNetAbsB)`. -/
structure ExpYPre where
  gB      : B
  wNetB   : B
  wNetAbs : B

/-- Precomputed `erf_lin` entry hoisting `b0B, b0SqB, sc0B, bStB, bStSqB, scStB, wNetB, wNetAbs`. -/
structure ErfLinPre where
  b0B     : B
  b0SqB   : B
  sc0B    : B
  bStB    : B
  bStSqB  : B
  scStB   : B
  wNetB   : B
  wNetAbs : B

def precomputeExpY : List ExpYUse → List ExpYPre
  | [] => []
  | u :: rest =>
    let gB := YuQ9.Cert.Base97Eval.qToB u.g
    let wNetB := B.sub (YuQ9.Cert.Base97Eval.qToB u.wPos) (YuQ9.Cert.Base97Eval.qToB u.wNeg)
    ⟨gB, wNetB, wNetB.absMax⟩ :: precomputeExpY rest

def precomputeErfLin (bp : BoxParams) (st : SrcState) : List ErfLinUse → List ErfLinPre
  | [] => []
  | u :: rest =>
    let b0B := YuQ9.Cert.Base97Eval.qToB u.beta0
    let b0SqB := B.sq b0B
    let sc0B := B.scalePow2 (B.mul b0B B.invSqrtPiBall) 1
    let wNetB := B.sub (YuQ9.Cert.Base97Eval.qToB u.wPos) (YuQ9.Cert.Base97Eval.qToB u.wNeg)
    let (bStB, bStSqB, scStB) := match st with
      | .zero => (B.zero, B.zero, B.zero)
      | _ =>
        let bSt := betaStarBall b0B bp.rLoB bp.rHiB bp.vLoB bp.vHiB
        (bSt, B.sq bSt, B.scalePow2 (B.mul bSt B.invSqrtPiBall) 1)
    ⟨b0B, b0SqB, sc0B, bStB, bStSqB, scStB, wNetB, wNetB.absMax⟩ :: precomputeErfLin bp st rest

/-- Pre-sum all 44 bivariate slots `1 ≤ ia + ib ≤ 8` of `accL` once per state. -/
def buildBiSlotsAux (accL : List (Nat × Nat × QInt)) (ia : Nat) : Nat → List (Nat × Nat × QInt)
  | 0 =>
    if Nat.beq ia 0 then []
    else [(ia, 0, sumBiQ ia 0 accL QInt.zero)]
  | ib + 1 =>
    (ia, ib + 1, sumBiQ ia (ib + 1) accL QInt.zero) :: buildBiSlotsAux accL ia ib

def buildBiSlotsLoop (accL : List (Nat × Nat × QInt)) : Nat → List (Nat × Nat × QInt)
  | 0 => buildBiSlotsAux accL 0 8
  | ia + 1 => buildBiSlotsAux accL (ia + 1) (Nat.sub 8 (ia + 1)) ++ buildBiSlotsLoop accL ia

def buildBiSlots (accL : List (Nat × Nat × QInt)) : List (Nat × Nat × QInt) :=
  buildBiSlotsLoop accL 8

def checkBiSlotsFast (fSlots : List (Nat × Nat × QInt)) (specL : List (Nat × Nat × Int))
    (denP : Nat) : Bool :=
  fSlots.all fun e => qEqIntDiv e.2.2 (sumBiSpec e.1 e.2.1 specL 0) denP

/-- Pre-sum univariate slots `1..deg` of `accL` once per state. -/
def buildUniSlots (accL : List (Nat × QInt)) : Nat → List (Nat × QInt)
  | 0 => []
  | iy + 1 => (iy + 1, sumUniQ (iy + 1) accL QInt.zero) :: buildUniSlots accL iy

def checkUniSlotsFast (uSlots : List (Nat × QInt)) (specL : List (Nat × Int))
    (denP : Nat) : Bool :=
  uSlots.all fun e => qEqIntDiv e.2 (sumUniSpec e.1 specL 0) denP

/-- Hoisted state context precomputed once per `(lf, st)` chunk. -/
structure PreState where
  ok       : Bool
  acc4     : DualPolyAcc
  fSlots   : List (Nat × Nat × QInt)
  bSlots   : List (Nat × QInt)
  aVecB    : Vec6
  c1B      : B
  c2B      : B
  c3B      : B
  c4B      : B
  c5B      : B
  c6B      : B
  c7B      : B
  c8B      : B
  c9B      : B
  c10Q     : QInt
  c11Q     : QInt
  c12Q     : QInt
  lorenzH  : List (QInt × QInt × QInt × QInt)
  expPre   : List ExpYPre
  erfPre   : List ErfLinPre

def mkPreState (bp : BoxParams) (fTable : List FourierCutEntry) (lf : SmoothLeafData)
    (st : SrcState) : PreState :=
  match buildBaseDualAcc bp fTable lf.base st with
  | (false, _) =>
    ⟨false, DualPolyAcc.invalid, [], [], Vec6.zero,
     B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero,
     QInt.zero, QInt.zero, QInt.zero, [], [], []⟩
  | (true, acc4) =>
    let ep3Valid := lf.base.ep3.all fun tw => band (Nat.blt 0 tw.1.2) (Nat.blt 0 tw.2.2)
    let keysOk :=
      band ep3Valid
      (band (acc4.fTerms.all biKeyOk)
      (band (acc4.aTerms.all (uniKeyOk 5))
      (band (acc4.bTerms.all (uniKeyOk 4))
            (acc4.cTerms.all (uniKeyOk 12)))))
    let fSlots := buildBiSlots acc4.fTerms
    let bSlots := buildUniSlots acc4.bTerms 4
    let aVecB : Vec6 :=
      ⟨B.zero,
       qIntToB (sumUniQ 1 acc4.aTerms QInt.zero),
       qIntToB (sumUniQ 2 acc4.aTerms QInt.zero),
       qIntToB (sumUniQ 3 acc4.aTerms QInt.zero),
       qIntToB (sumUniQ 4 acc4.aTerms QInt.zero),
       qIntToB (sumUniQ 5 acc4.aTerms QInt.zero)⟩
    let c1B  := qIntToB (sumUniQ 1  acc4.cTerms QInt.zero)
    let c2B  := qIntToB (sumUniQ 2  acc4.cTerms QInt.zero)
    let c3B  := qIntToB (sumUniQ 3  acc4.cTerms QInt.zero)
    let c4B  := qIntToB (sumUniQ 4  acc4.cTerms QInt.zero)
    let c5B  := qIntToB (sumUniQ 5  acc4.cTerms QInt.zero)
    let c6B  := qIntToB (sumUniQ 6  acc4.cTerms QInt.zero)
    let c7B  := qIntToB (sumUniQ 7  acc4.cTerms QInt.zero)
    let c8B  := qIntToB (sumUniQ 8  acc4.cTerms QInt.zero)
    let c9B  := qIntToB (sumUniQ 9  acc4.cTerms QInt.zero)
    let c10Q := sumUniQ 10 acc4.cTerms QInt.zero
    let c11Q := sumUniQ 11 acc4.cTerms QInt.zero
    let c12Q := sumUniQ 12 acc4.cTerms QInt.zero
    let lh := expandLorenzHinges (rpToQ bp.r0) lf.base.lorenz
    let expPre := precomputeExpY lf.expY
    let erfPre := precomputeErfLin bp st lf.erfLin
    ⟨keysOk, acc4, fSlots, bSlots, aVecB,
     c1B, c2B, c3B, c4B, c5B, c6B, c7B, c8B, c9B,
     c10Q, c11Q, c12Q, lh, expPre, erfPre⟩

/-! ## 3. Fast Per-Panel Taylor-(9, 5) Check Using `PreState` -/

/-- Check if any `(t, w) ∈ ep3` is active (`t ≤ ya`). -/
def hasActiveEp3 (yBound : RatQ) : List (RatPair × RatPair) → Bool
  | [] => false
  | (t, _) :: rest => bor (ratQLe ⟨t.1, t.2⟩ yBound) (hasActiveEp3 yBound rest)

def foldExpYTaylorFast (ymB ivB h10Fac : B) :
    List ExpYPre → Vec10 × B → Vec10 × B
  | [], acc => acc
  | u :: rest, (c1d, rem1d) =>
    let (dsM, _) := expDerivs10 u.gB ymB
    let (_, d10Iv) := expDerivs10 u.gB ivB
    let c1d' := Vec10.addScaled c1d u.wNetB dsM
    let rem1d' := B.add rem1d (B.mul (B.mul u.wNetAbs d10Iv.absMax) h10Fac)
    foldExpYTaylorFast ymB ivB h10Fac rest (c1d', rem1d')

def foldErfLinTaylorFast (st : SrcState) (ymB ivB h6Fac h10Fac : B) :
    List ErfLinPre → Vec10 × Vec6 × B × B → Vec10 × Vec6 × B × B
  | [], acc => acc
  | u :: rest, (c1d, ca, rem1d, rema) =>
    let e0A := B.erf (B.mul u.b0B ymB)
    let (d0, d1, d2, d3, d4, _) := expDerivs5 u.b0SqB ymB
    let dsAM : Vec6 := ⟨e0A, B.mul u.sc0B d0, B.mul u.sc0B d1, B.mul u.sc0B d2, B.mul u.sc0B d3, B.mul u.sc0B d4⟩
    let e6Bound := erfDeriv6Only u.b0B u.b0SqB u.sc0B ivB
    let ca' := Vec6.addScaled ca u.wNetB dsAM
    let rema' := B.add rema (B.mul (B.mul u.wNetAbs e6Bound.absMax) h6Fac)
    match st with
    | .zero =>
      foldErfLinTaylorFast st ymB ivB h6Fac h10Fac rest (c1d, ca', rem1d, rema')
    | .neg1 =>
      let e0C := B.erf (B.mul u.bStB ymB)
      let (dsC, _) := expDerivs10 u.bStSqB ymB
      let dsCM : Vec10 := ⟨e0C, B.mul u.scStB dsC.v0, B.mul u.scStB dsC.v1, B.mul u.scStB dsC.v2,
        B.mul u.scStB dsC.v3, B.mul u.scStB dsC.v4, B.mul u.scStB dsC.v5, B.mul u.scStB dsC.v6,
        B.mul u.scStB dsC.v7, B.mul u.scStB dsC.v8⟩
      let e10Iv := erfDeriv10Only u.bStB u.bStSqB u.scStB ivB
      let c1d' := Vec10.addScaled c1d u.wNetB dsCM
      let rem1d' := B.add rem1d (B.mul (B.mul u.wNetAbs e10Iv.absMax) h10Fac)
      foldErfLinTaylorFast st ymB ivB h6Fac h10Fac rest (c1d', ca', rem1d', rema')
    | .pos1 =>
      let wcB := B.neg u.wNetB
      let e0C := B.erf (B.mul u.bStB ymB)
      let (dsC, _) := expDerivs10 u.bStSqB ymB
      let dsCM : Vec10 := ⟨e0C, B.mul u.scStB dsC.v0, B.mul u.scStB dsC.v1, B.mul u.scStB dsC.v2,
        B.mul u.scStB dsC.v3, B.mul u.scStB dsC.v4, B.mul u.scStB dsC.v5, B.mul u.scStB dsC.v6,
        B.mul u.scStB dsC.v7, B.mul u.scStB dsC.v8⟩
      let e10Iv := erfDeriv10Only u.bStB u.bStSqB u.scStB ivB
      let c1d' := Vec10.addScaled c1d wcB dsCM
      let rem1d' := B.add rem1d (B.mul (B.mul wcB.absMax e10Iv.absMax) h10Fac)
      foldErfLinTaylorFast st ymB ivB h6Fac h10Fac rest (c1d', ca', rem1d', rema')

/-- Spec-only panel record (ZERO `PanelCert3D` AST payload!). -/
structure PanelSpecItem where
  ya    : RatQ
  yb    : RatQ
  pspec : Poly3DSpec

/-- Fast single-panel check using hoisted `PreState` and dead-`B.erf`-free higher derivatives. -/
def checkSmoothPanelFast (ps : PreState) (ep3 : List (RatPair × RatPair)) (st : SrcState)
    (item : PanelSpecItem) : Bool × B :=
  let ya := item.ya
  let yb := item.yb
  let pspec := item.pspec
  let polyOk :=
    band ps.ok
    (band (Nat.blt 0 pspec.denP)
    (band (Nat.blt 0 ya.den)
    (band (Nat.blt 0 yb.den)
    (band (intBle 0 ya.num)
    (band (ratQLe ya yb)
    (band (pspec.fTerms.all specBiKeyOk)
    (band (checkBiSlotsFast ps.fSlots pspec.fTerms pspec.denP)
    (band (pspec.bTerms.all (specUniKeyOk 1 4))
    (band (checkUniSlotsFast ps.bSlots pspec.bTerms pspec.denP)
    (band (checkRhcMatch ps.acc4 pspec.rhcs)
    (band (checkHingeList ps.lorenzH pspec.hinges)
    (band pspec.ep3s.isEmpty
    (band (pspec.aTerms.all (specUniKeyOk 0 5))
    (band (pspec.cTerms.all (specUniKeyOk 0 12))
    (band (qEqIntDiv ps.c10Q (sumUniSpec 10 pspec.cTerms 0) pspec.denP)
    (band (qEqIntDiv ps.c11Q (sumUniSpec 11 pspec.cTerms 0) pspec.denP)
          (qEqIntDiv ps.c12Q (sumUniSpec 12 pspec.cTerms 0) pspec.denP)))))))))))))))))
  if bnot polyOk then (false, ⟨0, 0, false⟩)
  else
    let (c1B, c2B, c3B, c00Ep3) :=
      if hasActiveEp3 ya ep3 then
        let (cTermsEp3, c00) := addActiveEp3 ya ep3 ps.acc4.cTerms ps.acc4.c00B
        (qIntToB (sumUniQ 1 cTermsEp3 QInt.zero),
         qIntToB (sumUniQ 2 cTermsEp3 QInt.zero),
         qIntToB (sumUniQ 3 cTermsEp3 QInt.zero),
         c00)
      else
        (ps.c1B, ps.c2B, ps.c3B, ps.acc4.c00B)
    let specA := fun k => B.ofRat (sumUniSpec k pspec.aTerms 0) pspec.denP
    let pa : Vec6 :=
      ⟨specA 0,
       B.sub (specA 1) ps.aVecB.v1,
       B.sub (specA 2) ps.aVecB.v2,
       B.sub (specA 3) ps.aVecB.v3,
       B.sub (specA 4) ps.aVecB.v4,
       B.sub (specA 5) ps.aVecB.v5⟩
    let specC := fun k => B.ofRat (sumUniSpec k pspec.cTerms 0) pspec.denP
    let pc : Vec10 :=
      ⟨B.zero,
       B.sub (specC 1) c1B,
       B.sub (specC 2) c2B,
       B.sub (specC 3) c3B,
       B.sub (specC 4) ps.c4B,
       B.sub (specC 5) ps.c5B,
       B.sub (specC 6) ps.c6B,
       B.sub (specC 7) ps.c7B,
       B.sub (specC 8) ps.c8B,
       B.sub (specC 9) ps.c9B⟩
    let yaB := B.ofRat ya.num ya.den
    let ybB := B.ofRat yb.num yb.den
    let ymB := B.scalePow2 (B.add yaB ybB) (-1)
    let hB  := B.scalePow2 (B.sub ybB yaB) (-1)
    let ivB := B.hull yaB ybB
    let alpha := shiftPoly6 pa ymB
    let gamma := shiftPoly10 pc ymB
    let h2 := B.sq hB
    let h3 := B.mul h2 hB
    let h4 := B.sq h2
    let h5 := B.mul h4 hB
    let h6 := B.mul h4 h2
    let h7 := B.mul h6 hB
    let h8 := B.sq h4
    let h9 := B.mul h8 hB
    let h10 := B.mul h8 h2
    let h6Fac  := B.mul h6  (B.ofRat 1 720)
    let h10Fac := B.mul h10 (B.ofRat 1 3628800)
    let (c1d1, rem1d1) := foldExpYTaylorFast ymB ivB h10Fac ps.expPre (Vec10.zero, B.zero)
    let (c1d, ca, rem1d, rema) :=
      foldErfLinTaylorFast st ymB ivB h6Fac h10Fac ps.erfPre (c1d1, Vec6.zero, rem1d1, B.zero)
    let errC :=
      B.add (B.mul (B.sub c1d.v1 gamma.v1).absMax hB)
      (B.add (B.mul (B.sub c1d.v2 gamma.v2).absMax h2)
      (B.add (B.mul (B.sub c1d.v3 gamma.v3).absMax h3)
      (B.add (B.mul (B.sub c1d.v4 gamma.v4).absMax h4)
      (B.add (B.mul (B.sub c1d.v5 gamma.v5).absMax h5)
      (B.add (B.mul (B.sub c1d.v6 gamma.v6).absMax h6)
      (B.add (B.mul (B.sub c1d.v7 gamma.v7).absMax h7)
      (B.add (B.mul (B.sub c1d.v8 gamma.v8).absMax h8)
             (B.mul (B.sub c1d.v9 gamma.v9).absMax h9))))))))
    let errA :=
      B.add (B.sub ca.v0 alpha.v0).absMax
      (B.add (B.mul (B.sub ca.v1 alpha.v1).absMax hB)
      (B.add (B.mul (B.sub ca.v2 alpha.v2).absMax h2)
      (B.add (B.mul (B.sub ca.v3 alpha.v3).absMax h3)
      (B.add (B.mul (B.sub ca.v4 alpha.v4).absMax h4)
             (B.mul (B.sub ca.v5 alpha.v5).absMax h5)))))
    let c0Diff := B.sub (specConstB pspec) c00Ep3
    let errTot := B.add (B.add errC rem1d) (B.add errA rema)
    let diffPanel := B.sub (B.add c0Diff errTot) (B.sub c1d.v0 gamma.v0)
    (diffPanel.ok, diffPanel)

/-! ## 4. Witnessed-Bound Decoupled Leaf Checkers (Per-Chunk `decide +kernel`) -/

/-- Check that `auxRhsB ≤ rhsBound` (with `rhsBound.ok = true`) using knot-list `erfLinErrKnotsBall`. -/
def checkSmoothLeafRhsBound (fTable : List FourierCutEntry) (allow1 allow2 : Bool)
    (lf : SmoothLeafData) (knots : List RatPair) (rhsBound : B) : Bool :=
  if bnot rhsBound.ok then false
  else
    let bp := boxToParams lf.base.box allow1 allow2
    if bnot bp.valid then false
    else
    match lf.base.weven with
    | some _ => false
    | none =>
    match foldFourierRhs bp fTable lf.base.fourier B.zero with
    | (false, _) => false
    | (true, rhs1) =>
      match foldEp3Rhs bp lf.base.ep3 rhs1 with
      | (false, _) => false
      | (true, rhs2) =>
        match foldLorenzRhs lf.base.lorenz rhs2 with
        | (false, _) => false
        | (true, rhs3) =>
          match foldExpYRhs bp lf.expY rhs3 with
          | (false, _) => false
          | (true, rhs4) =>
            match foldErfLinRhsKnots bp knots lf.erfLin rhs4 with
            | (false, _) => false
            | (true, auxRhsB) => B.le auxRhsB rhsBound

/-- Check that `tspec` (`y ≥ tspec.K`) satisfies `diffTail ≤ dBound` (with `dBound.ok = true`). -/
def checkSmoothTailBound (fTable : List FourierCutEntry) (allow1 allow2 : Bool)
    (lf : SmoothLeafData) (st : SrcState) (tspec : Poly3DSpec) (dBound : B) : Bool :=
  if bnot dBound.ok then false
  else
    let bp := boxToParams lf.base.box allow1 allow2
    if bnot bp.valid then false
    else
    match buildBaseDualAcc bp fTable lf.base st with
    | (false, _) => false
    | (true, acc4) =>
      let lh := expandLorenzHinges (rpToQ bp.r0) lf.base.lorenz
      let (okT, diffT) := checkSmoothTail bp acc4 lf.base.ep3 lf.expY lf.erfLin lh st tspec.K tspec
      band okT (B.le diffT dBound)

/-- Check every panel in a chunk satisfies `checkSmoothPanelFast` and `diffPanel ≤ dBound`. -/
def checkSmoothPanelsChunkAux (ps : PreState) (ep3 : List (RatPair × RatPair)) (st : SrcState)
    (dBound : B) : List PanelSpecItem → Bool
  | [] => true
  | item :: rest =>
    let (okP, diffP) := checkSmoothPanelFast ps ep3 st item
    if bnot (band okP (B.le diffP dBound)) then false
    else checkSmoothPanelsChunkAux ps ep3 st dBound rest

def checkSmoothPanelsChunkBound (fTable : List FourierCutEntry) (allow1 allow2 : Bool)
    (lf : SmoothLeafData) (st : SrcState) (chunk : List PanelSpecItem) (dBound : B) : Bool :=
  if bnot dBound.ok then false
  else
    let bp := boxToParams lf.base.box allow1 allow2
    if bnot bp.valid then false
    else
      let ps := mkPreState bp fTable lf st
      if bnot ps.ok then false
      else checkSmoothPanelsChunkAux ps lf.base.ep3 st dBound chunk

/-- Check that a list of `PanelSpecItem` contiguously covers `[0, K]` (`ya_0 = 0`, `yb_i = ya_{i+1}`, `yb_{m-1} = K`). -/
def checkPanelRangeCoverAux (K : RatQ) : RatQ → List PanelSpecItem → Bool
  | curY, [] => ratQEq curY K
  | curY, item :: rest =>
    if bnot (band (ratQEq curY item.ya) (ratQLe item.ya item.yb)) then false
    else checkPanelRangeCoverAux K item.yb rest

def checkPanelRangeCover (K : RatQ) (items : List PanelSpecItem) : Bool :=
  band (Nat.blt 0 K.den) (band (intBle 0 K.num) (checkPanelRangeCoverAux K ⟨0, 1⟩ items))

/-- Check that the expectation gap closes from the witnessed bounds `(rhsBound, dM1, d0, dP1)`. -/
def checkSmoothLeafGapBound (allow1 allow2 : Bool) (lf : SmoothLeafData)
    (rhsBound dM1Bound d0Bound dP1Bound : B) : Bool :=
  if bnot (band rhsBound.ok (band dM1Bound.ok (band d0Bound.ok dP1Bound.ok))) then false
  else
    let bp := boxToParams lf.base.box allow1 allow2
    if bnot bp.valid then false
    else
      let deltaConstB := B.max B.zero (B.max dM1Bound dP1Bound)
      let deltaDB := B.sub d0Bound deltaConstB
      let bridgeRhsB := B.add deltaConstB
        (B.max (B.mul deltaDB bp.bLoB) (B.mul deltaDB bp.bHiB))
      evalDualExpectGap bp lf.base.eqs lf.base.lam (B.add rhsBound bridgeRhsB)

/-- Pure-`Init` tail certification witness for a smooth state (ZERO `PanelCert3D` inside `decide`). -/
def TailSpecCertified (tspec : Poly3DSpec) : Prop :=
  ∃ tc : PanelCert3D,
    YuQ9.Cert.Poly3D.checkTail3D tspec = true ∧
    YuQ9.Cert.Poly3D.checkPanel3D tspec tc = true ∧
    tc.ya = tspec.K ∧ tc.yb = tspec.K

/-- Pure-`Init` certification witness for a spec-only panel list (ZERO `PanelCert3D` inside `decide`). -/
def PanelSpecsCertified : List PanelSpecItem → Prop
  | [] => True
  | s :: rest =>
    (∃ pc : PanelCert3D, pc.ya = s.ya ∧ pc.yb = s.yb ∧ YuQ9.Cert.Poly3D.checkPanel3D s.pspec pc = true) ∧
    PanelSpecsCertified rest

/-- Pure-`Init` chunk-level witness bundle allowing each `≤ 8`-panel chunk to be its own `theorem`. -/
def PanelChunksBoundOk (fTable : List FourierCutEntry) (allow1 allow2 : Bool)
    (lf : SmoothLeafData) (st : SrcState) (dBound : B) : List (List PanelSpecItem) → Prop
  | [] => True
  | ch :: rest =>
    checkSmoothPanelsChunkBound fTable allow1 allow2 lf st ch dBound = true ∧
    PanelChunksBoundOk fTable allow1 allow2 lf st dBound rest

/-- Pure-`Init` complete state witness bundle for one discrete source state `st ∈ {-1, 0, +1}`. -/
inductive SmoothStateFastBundle (fTable : List FourierCutEntry) (allow1 allow2 : Bool)
    (lf : SmoothLeafData) (st : SrcState) (dBound : B) : Prop where
  | mk (tspec : Poly3DSpec) (chunks : List (List PanelSpecItem))
      (htailOk  : checkSmoothTailBound fTable allow1 allow2 lf st tspec dBound = true)
      (htailC   : TailSpecCertified tspec)
      (hcoverOk : checkPanelRangeCover tspec.K chunks.flatten = true)
      (hcertsOk : PanelSpecsCertified chunks.flatten)
      (hchunks  : PanelChunksBoundOk fTable allow1 allow2 lf st dBound chunks)

/-- Pure-`Init` complete leaf witness bundle connecting `DataSmoothB*` directly to `SmoothLeafCertified`! -/
inductive SmoothLeafFastBundle (fTable : List FourierCutEntry) (allow1 allow2 : Bool)
    (lf : SmoothLeafData) : Prop where
  | mk (knots : List RatPair) (rhsBound dM1Bound d0Bound dP1Bound : B)
      (hrhsOk : checkSmoothLeafRhsBound fTable allow1 allow2 lf knots rhsBound = true)
      (hM1    : SmoothStateFastBundle fTable allow1 allow2 lf .neg1 dM1Bound)
      (h0     : SmoothStateFastBundle fTable allow1 allow2 lf .zero d0Bound)
      (hP1    : SmoothStateFastBundle fTable allow1 allow2 lf .pos1 dP1Bound)
      (hgapOk : checkSmoothLeafGapBound allow1 allow2 lf rhsBound dM1Bound d0Bound dP1Bound = true)

/-- Pure-`Init` shard-level bundle over `List SmoothLeafData`. -/
def SmoothShardFastBundle (fTable : List FourierCutEntry) (allow1 allow2 : Bool) :
    List SmoothLeafData → Prop
  | [] => True
  | lf :: rest => SmoothLeafFastBundle fTable allow1 allow2 lf ∧
                  SmoothShardFastBundle fTable allow1 allow2 rest

end YuQ9.Interior.SmoothBridgeFast


