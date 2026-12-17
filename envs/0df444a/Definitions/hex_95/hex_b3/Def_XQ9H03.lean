-- Prove2me | Definitions.hex_95.hex_b3.Def_XQ9H03
-- name    : XQ9H03
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T16:28:07.104842+00:00
-- url     : https://prove2.me/theorems/95b312eb-1d21-5133-9566-471f293351ff

import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_61.hex_ed.Def_YuQ9_E700
import Definitions.hex_0e.hex_ed.Def_YuHalf_C2002
import Definitions.hex_36.hex_a5.Def_YuQ9_E701
import Definitions.hex_d9.hex_84.Def_YuQ9_E702
import Definitions.hex_c2.hex_6d.Def_YuQ9_E794c
import Definitions.hex_ed.hex_c6.Def_YuQ9_E795
import Definitions.hex_59.hex_01.Def_YuQ9_E796
import Definitions.hex_b9.hex_95.Def_XQ9H00R
/-! upstream: YuQ9.Cert.FourierEval -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.FourierEval`: Pure-`Init` Witness-Driven Checkers for All Fourier Engines

Pure Lean 4 computational kernel (`Init` + `YuHalf.Cert.Ball96` + `YuQ9.Cert.Ball96Ext` +
`YuQ9.Cert.FourierEvalCore` — **ZERO Mathlib imports**) certifying:

1. **Cosine-Lattice `cos2pi` (Proposition 4.2):** `checkCos2Pi` & `checkCos2PiExcl`.
2. **`NEW_c` Direct-`c` Boxcar Neyman–Pearson:** `evalDirectC` (flat, exclusion, & 2D tilted).
3. **Mode 4 `S_4`-Lagrange Direct-`c` & Minority Fibers (Theorem 4.3, `w1d_tilt = 4`):**
   `evalS4Side`, `evalS4DirectTilted`, and `evalS4FiberDelta`.
4. **Theorem 4.1 `F̃_±` Side Engines (`FREE`, `SPLIT`, `m-BIG`):**
   `evalSideBound`, symmetric & asymmetric convex-tangent pairs, rectangular pair fallback,
   and `m-BIG` excess-slicing `x_+ + x_- ≤ x_b`.
5. **1D `x̃` / `x̃_V` Interval Exclusion & Linear Panel Envelopes** (5-vertex polygon maximization
   `poly5MaxUb` + `g_loc = m + 1` exact cancellation).
6. **2D Adaptive Sub-Cell Grid Partition Checkers:**
   - `checkPlaneCut`: checks a global 2D affine upper bound `F(S) + gB (β - B_lo) + gV (v - V_lo) ≤ U`
     uniformly across all tilt modes `w1d_tilt ∈ {0, 1, 2, 3, 4}` via `Engines.fit_2d_plane_cell_le`.
   - `checkBoxExcl`: checks complete box exclusion (`fourier_w1d`) across a 2D sub-cell grid.
7. **Unified `FourierCutKind` & Row-Bundle Checker** (`checkFourierCut`, `checkFourierExcl`).

Real-number soundness proofs live in `YuQ9/Cert/FourierSoundEngines.lean` and
`YuQ9/Cert/FourierSound.lean`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierEval

open YuHalf.Cert

/-! ## 1. `cos2pi` Cosine-Lattice Checker (Proposition 4.2) -/

/-- Witness for one even cardinality `k ≥ 2` in Proposition 4.2 (`cos2pi`). -/
inductive Cos2PiKCert where
  /-- Trivial empty domain: `min(V_hi, k · B_hi²) ≤ k / 16`. -/
  | empty
  /-- Full exclusion of `(k / 16, min(V_hi, k · B_hi²)]` via the 3-region check
      (`r2Cuts` are strict monotone interior/endpoint cuts covering `[k/4, min(V_lo, uMax)]`). -/
  | excl (r2Cuts : List QPair)
  /-- Lower bound `U_lb` with `G_k < P_min` on `(k / 16, min(U_lb, uMax)]`.
      If `pruned = true`, checks `B_hi² · V_hi < U_lb² / k`; else checks `s4Min ≤ U_lb² / k`. -/
  | lb (uLb : QPair) (r2Cuts : List QPair) (pruned : Bool)

/-- Check consecutive region-2 panels `[t_a, t_b]` for `G_k(vLo, k, U) < pMin`, covering
`[prev, endQ]` (`k/4 ≤ prev ≤ endQ ≤ vLo`). -/
def checkCos2PiR2Loop (vLoB pMinB : B) (k : Nat) (prev : QPair) (endQ : QPair) :
    List QPair → Bool
  | [] => qLe endQ prev
  | nxt :: rest =>
    let nxtClamped := qMin nxt endQ
    let panelOk :=
      band (qLe prev nxtClamped)
        (bsel (qEq prev nxtClamped) true
          (B.lt (cos2piGkPanelUb vLoB k (qToB prev) (qToB nxtClamped)) pMinB))
    band panelOk (checkCos2PiR2Loop vLoB pMinB k nxtClamped endQ rest)

/-- Check `G_k(vLo, k, U) < pMin` on all of `(k / 16, uMaxQ]` using the 3-region theorem
`Cos2Pi.cos2pi_three_region_exclude`. -/
def checkCos2PiThreeRegion (vLoQ uMaxQ : QPair) (vLoB pMinB : B) (k : Nat)
    (r2Cuts : List QPair) : Bool :=
  let q16 : QPair := (Int.ofNat k, 16)
  let q4  : QPair := (Int.ofNat k, 4)
  -- Region 1: right endpoint `u1 = min(k/4, uMax)` when `k/16 < u1`
  let u1 := qMin q4 uMaxQ
  let ok1 := bsel (qLt q16 u1) (B.lt (cos2piGkPtB vLoB k (qToB u1)) pMinB) true
  -- Region 2: `(k/4, min(vLo, uMax)]`
  let uMid := qMin vLoQ uMaxQ
  let ok2 := bsel (qLt q4 uMid) (checkCos2PiR2Loop vLoB pMinB k q4 uMid r2Cuts) true
  -- Region 3: left endpoint `u3 = max(k/4, vLo)` when `u3 ≤ uMax`
  let u3 := qMax q4 vLoQ
  let ok3 := bsel (qLe u3 uMaxQ) (B.lt (cos2piGkPtB vLoB k (qToB u3)) pMinB) true
  band (band ok1 ok2) ok3

/-- Check a single even `k = 2 * idx` (`k ≥ 2`) witness. -/
def checkCos2PiOneK (bHiQ vLoQ vHiQ s4MinQ : QPair) (vLoB pMinB : B) (exclOnly : Bool)
    (k : Nat) (cert : Cos2PiKCert) : Bool :=
  let kQ : QPair := (Int.ofNat k, 1)
  let q16 : QPair := (Int.ofNat k, 16)
  let uDom := qMin vHiQ (qMul kQ (qSq bHiQ))
  let s4Cap := qMul (qSq bHiQ) vHiQ
  match cert with
  | .empty => qLe uDom q16
  | .excl r2Cuts =>
    bsel (qLe uDom q16) true (checkCos2PiThreeRegion vLoQ uDom vLoB pMinB k r2Cuts)
  | .lb uLb r2Cuts pruned =>
    let uBound := qMin uLb uDom
    let domOk := band (qNonneg uLb)
      (bsel (qLe uBound q16) true (checkCos2PiThreeRegion vLoQ uBound vLoB pMinB k r2Cuts))
    let s4k := qDiv (qSq uLb) kQ
    let valOk :=
      bsel pruned (qLt s4Cap s4k)
        (bsel exclOnly false (qLe s4MinQ s4k))
    band domOk valOk

/-- Walk list of even `k = 2, 4, ..., 2 * m`. -/
def checkCos2PiLoop (bHiQ vLoQ vHiQ s4MinQ : QPair) (vLoB pMinB : B) (exclOnly : Bool)
    (k : Nat) : List Cos2PiKCert → Bool
  | [] => qLe vHiQ (Int.ofNat k, 16)
  | c :: rest =>
    band (checkCos2PiOneK bHiQ vLoQ vHiQ s4MinQ vLoB pMinB exclOnly k c)
         (checkCos2PiLoop bHiQ vLoQ vHiQ s4MinQ vLoB pMinB exclOnly (Nat.add k 2) rest)

/-- Check `Cos2Pi` (Proposition 4.2) for `s4MinQ ≤ S₄(c)` (when `exclOnly = false`) or full
box exclusion (`exclOnly = true`). Covers `[bLo, bHi] × [vLo, vHi]`. -/
def checkCos2Pi (bLoQ bHiQ vLoQ vHiQ s4MinQ : QPair) (exclOnly : Bool)
    (kCerts : List Cos2PiKCert) : Bool :=
  let boxOk :=
    band (band (qNonneg bLoQ) (band (qLe bLoQ bHiQ) (qLt bHiQ (3, 4))))
         (band (qPos vLoQ) (band (qLe vLoQ vHiQ) (bsel exclOnly true (qOk s4MinQ))))
  let bLoB := qToB bLoQ
  let vLoB := qToB vLoQ
  let pMin := cos2piPminB bLoB vLoB
  let k0Val := B.exp (B.neg (B.mul twoPiSqB vLoB))
  band boxOk
    (band (band (B.pos pMin) (B.lt k0Val pMin))
          (checkCos2PiLoop bHiQ vLoQ vHiQ s4MinQ vLoB pMin exclOnly 2 kCerts))

/-! ## 2. `NEW_c` Direct-`c` Checker (`NewCAux`) -/

/-- Witness for one `NEW_c` boxcar-averaged Neyman–Pearson bound (`0 ≤ a < b, s > 0`). -/
structure DirectCCert where
  a        : QPair
  b        : QPair
  s        : QPair
  nPanels  : Nat := 64
  nK       : Nat := 3
  useCubic : Bool := true

/-- Output of `evalDirectCTilted`: certifies either `excluded = true`, OR
`2 S₄(c) ≥ d0Lb + gBLb · (β - bLo) + gVLb · (v - vLo)` uniformly on `[bLo, bHi] × [vLo, vHi]`. -/
structure DirectCOut where
  d0Lb     : B
  gBLb     : B
  gVLb     : B
  excluded : Bool
  ok       : Bool

/-- Evaluate `NEW_c` witness on `[bLoQ, bHiQ] × [vLoQ, vHiQ]`. -/
def evalDirectC (bLoQ bHiQ vLoQ : QPair) (c : DirectCCert) : DirectCOut :=
  let bad : DirectCOut := ⟨badB, badB, badB, false, false⟩
  let validArgs :=
    band (band (qNonneg bLoQ) (band (qLe bLoQ bHiQ) (qLe bHiQ qOne)))
         (band (band (qPos vLoQ) (qNonneg c.a))
               (band (qLt c.a c.b) (band (qPos c.s) (band (Nat.blt 0 c.nPanels) (Nat.blt 0 c.nK)))))
  bsel validArgs
    (let amaxQ := qMin bHiQ (qSub qOne bLoQ)
     bsel (qLe amaxQ qZero)
       ⟨B.zero, B.zero, B.zero, true, true⟩
       (let bLo := qToB bLoQ
        let vLo := qToB vLoQ
        let amax := qToB amaxQ
        let svl := B.sqrt vLo
        let delta := (B.div amax svl).upperBall
        let aB := qToB c.a
        let bB := qToB c.b
        let sB := qToB c.s
        let sig2 := B.add B.one (B.sq sB)
        let sig := B.sqrt sig2
        let mu := B.scalePow2 (B.add aB bB) (-1)
        let width := B.sub bB aB
        let tCut := B.div B.halfPiBall delta
        let gAb := (gAbB aB bB sig).upperBall
        let iExp := iExpTotAbUb tCut sig2 width
        let k0 := (B.add (B.mul mu (B.sub B.one bLo)) (B.add gAb iExp)).upperBall
        let lhs := (B.sub svl k0).lowerBall
        let mBody := iBodyAbUb delta aB bB sB c.nPanels
        let mCos2 := iCosIntervalUb B.zero delta sB c.nK
        let mCos := bsel c.useCubic (bestUb (iCosCubicUb delta sB width c.nK) mCos2) mCos2
        let cMax := (B.add mBody mCos).upperBall
        let cOk := band (band (band delta.ok k0.ok) (band lhs.ok cMax.ok)) (B.pos cMax)
        bsel cOk
          (let s4Min := (B.div lhs cMax).lowerBall
           let isExcl := B.lt (B.sq delta) s4Min
           bsel isExcl
             ⟨B.zero, B.zero, B.zero, true, true⟩
             (let twoDivC := B.div B.two cMax
              let v2 := B.sq vLo
              let d0Raw := (B.mul twoDivC (B.mul v2 lhs)).lowerBall
              let gB := posPartB (B.mul (B.mul twoDivC mu) v2).lowerBall
              let convOk := B.le (B.scalePow2 k0 1) (B.mul q15_4B svl)
              let gVRaw := B.mul twoDivC
                (B.sub (B.mul q5_2B (B.mul vLo svl)) (B.scalePow2 (B.mul k0 vLo) 1))
              let gV := bsel (band convOk (B.nonneg gVRaw)) gVRaw.lowerBall B.zero
              bsel (B.nonneg lhs)
                ⟨(posPartB d0Raw).lowerBall, gB.lowerBall, gV, false,
                  band (band d0Raw.ok gB.ok) gV.ok⟩
                bad))
          bad))
    bad

/-! ## 3. `S_4`-Lagrange Witness & Secant Evaluator (`S4Lagrange`, Theorem 4.3) -/

/-- Witness data defining one `S4Lagrange` model `Φ_{μ,Δ,τ}` + panel partition. -/
structure S4ModelSpec where
  mu     : QPair
  delta  : QPair
  tau    : QPair
  nBody  : Nat := 48
  tCap   : QPair := (10, 1)
  t0     : QPair
  panels : List S4TailPanel

/-- Evaluated `S4Lagrange` side result:
Either `excluded = true` (contradiction on `[bLo, bHi] × [vMin, vMax]`), OR
both `s0Lb ≤ ∑ u_j⁴` AND `(v² √v - k0Ub v²) / cSecUb + muTiltLb (β - bLo) ≤ v² ∑ u_j⁴`! -/
structure S4SideOut where
  s0Lb     : B
  k0Ub     : B
  cSecUb   : B
  muTiltLb : B
  excluded : Bool
  ok       : Bool

/-- Build & check an `S4Lagrange` **exclusion** (`s4_box_exclusion`: `F_cap(S_cap) < lhs_min`). -/
def checkS4SideExcl (bLoB vMinB amaxB : B) (spec : S4ModelSpec) : Bool :=
  let cond := band (band (B.pos vMinB) (B.pos amaxB)) (B.nonneg bLoB)
  bsel cond
    (let dHi := (B.div amaxB (B.sqrt vMinB)).upperBall
     let sCap := (B.sq dHi).upperBall
     let m := buildS4Model dHi spec.mu spec.delta spec.tau spec.nBody (qToB spec.tCap)
                spec.t0 spec.panels
     let muB := qToB spec.mu
     let lhsMin := B.sub (B.sub (B.sqrt vMinB) (B.mul muB (B.sub B.one bLoB))) m.gHi
     band m.ok (B.lt (evalFcapUb m sCap) lhsMin))
    false

/-- Evaluate `S4Lagrange` secant inversion (`secant_inversion_sound`) on `[bLo, bHi] × [vMin, vMax]`.
If `useCapS1 = true`, sets `S₁ := S_cap = dHi²` (exact corner check, skipping `lhs_max` post-check). -/
def evalS4SideSecant (bLoB bHiB vMinB vMaxB amaxB : B) (spec : S4ModelSpec)
    (s0Q s1Q : QPair) (useCapS1 : Bool) : S4SideOut :=
  let bad : S4SideOut := ⟨badB, badB, badB, badB, false, false⟩
  let cond := band (band (B.pos vMinB) (B.le vMinB vMaxB))
                   (band (band (B.pos amaxB) (B.nonneg bLoB)) (B.le bLoB bHiB))
  bsel cond
    (let svMin := B.sqrt vMinB
     let svMax := B.sqrt vMaxB
     let dHi := (B.div amaxB svMin).upperBall
     let sCap := (B.sq dHi).upperBall
     let m := buildS4Model dHi spec.mu spec.delta spec.tau spec.nBody (qToB spec.tCap)
                spec.t0 spec.panels
     let muB := qToB spec.mu
     let lhsMin := B.sub (B.sub svMin (B.mul muB (B.sub B.one bLoB))) m.gHi
     let lhsMax := (B.sub (B.sub svMax (B.mul muB (B.sub B.one bHiB))) m.gHi).upperBall
     bsel m.ok
       (bsel (B.lt (evalFcapUb m sCap) lhsMin)
         ⟨B.zero, B.zero, B.one, B.zero, true, true⟩
         (let s0B := (qToB s0Q).lowerBall
          let s0Ok := band (qNonneg s0Q) (B.le s0B sCap)
          let s1B := bsel useCapS1 sCap (qToB s1Q).upperBall
          let s1Ok := band (bsel useCapS1 true (qPos s1Q))
                           (band (B.lt s0B s1B) (B.le s1B sCap))
          let f0 := (evalFcapUb m s0B).upperBall
          let f0Lt := B.lt f0 lhsMin
          let cSec := evalFtildeSlopeUb m s0B s1B
          let cPos := B.pos cSec
          let postOk := bsel useCapS1 true
            (B.le lhsMax (B.add f0 (B.mul cSec (B.sub s1B s0B))))
          let k0 := (B.sub (B.add (B.add (B.mul muB (B.sub B.one bLoB)) m.gHi) f0)
                           (B.mul cSec s0B)).upperBall
          let muTilt := (B.div (B.mul muB (B.sq vMinB)) cSec).lowerBall
          let allOk :=
            band (band (band s0Ok s1Ok) (band f0Lt cPos))
                 (band postOk (band k0.ok muTilt.ok))
          bsel allOk
            ⟨s0B, k0, cSec, muTilt, false, true⟩
            bad))
       bad)
    bad

/-- Evaluate `S4Lagrange` direct-`c` (flat or tilted 2D tangent) lower bound on `2 S₄(c)`. -/
def evalS4Direct (bLoQ bHiQ vLoQ vHiQ : QPair) (spec : S4ModelSpec)
    (s0Q s1Q : QPair) (useCapS1 : Bool) (useFlat : Bool) : DirectCOut :=
  let bad : DirectCOut := ⟨badB, badB, badB, false, false⟩
  let okBox := band (band (qNonneg bLoQ) (band (qLe bLoQ bHiQ) (qLe bHiQ qOne)))
                    (band (qPos vLoQ) (qLe vLoQ vHiQ))
  bsel okBox
    (let amaxQ := qMin bHiQ (qSub qOne bLoQ)
     bsel (qLe amaxQ qZero)
       ⟨B.zero, B.zero, B.zero, true, true⟩
       (let bLo := qToB bLoQ
        let bHi := qToB bHiQ
        let vLo := qToB vLoQ
        let vHi := qToB vHiQ
        let amax := qToB amaxQ
        let out := evalS4SideSecant bLo bHi vLo vHi amax spec s0Q s1Q useCapS1
        bsel out.ok
          (bsel out.excluded
            ⟨B.zero, B.zero, B.zero, true, true⟩
            (bsel useFlat
              (let d0 := (B.scalePow2 (B.mul (B.sq vLo) out.s0Lb) 1).lowerBall
               ⟨d0, B.zero, B.zero, false, d0.ok⟩)
              (let svl := B.sqrt vLo
               let twoDivC := B.div B.two out.cSecUb
               let d0 := (B.mul twoDivC (B.mul (B.sq vLo) (B.sub svl out.k0Ub))).lowerBall
               let gB := (B.scalePow2 out.muTiltLb 1).lowerBall
               let convOk := B.le (B.scalePow2 out.k0Ub 1) (B.mul q15_4B svl)
               let gVRaw := B.mul twoDivC
                 (B.sub (B.mul q5_2B (B.mul vLo svl)) (B.scalePow2 (B.mul out.k0Ub vLo) 1))
               let gV := gVRaw.lowerBall
               bsel (band convOk (band (band d0.ok gB.ok) gV.ok))
                 ⟨d0, gB, gV, false, true⟩ bad)))
          bad))
    bad

/-! ## 4. Single-Side `F̃_±` Fourier–Khintchine Witnesses (`FREE`, `SPLIT`, `m-BIG`) -/

/-- Default `SPLIT` excess sub-interval fractions on `[u_B, δ]`. -/
def defaultSplitFracs : List QPair :=
  [(0, 1), (1, 64), (1, 25), (1, 10), (1, 5), (3, 8), (3, 5), (4, 5), (1, 1)]

/-- Single-side witness for Theorem 4.1 (`F̃_+` or `F̃_-`). -/
inductive SideCert where
  /-- Standard free-`s` Khintchine bound (`Khintchine.free_s_S4_lower_bound`). -/
  | free (s : QPair) (nK : Nat := 3)
  /-- `SPLIT` bound (`Engines.split_S4_lower_bound`) with multiplier `mult ≥ 1`. -/
  | split (s mult : QPair) (fracs : List QPair := defaultSplitFracs) (nK : Nat := 3)
  /-- `m-BIG` (`m ≥ 1`) top-`m` coordinate drop (`Engines.mbig_S4_lower_bound`). -/
  | mbig (m : Nat) (s : QPair) (nK : Nat := 3)

/-- Output of evaluating one `SideCert` on `w ∈ [wLo, wHi]`:
`(w² √w - cAUb · w²) / mUb - eUb · xExcess ≤ pow_sum c 4`. -/
structure SideParams where
  cAUb : B
  mUb  : B
  eUb  : B
  ok   : Bool

/-- Loop over `SPLIT` excess fractions `[f₀, f₁, ..., f_r]` computing `E₂ = max (g_ub - M_eff) u_h⁴ / (u_l - u_B)²`. -/
def splitExcessLoop (uBB spanB sB mEffB : B) (nK : Nat) (prevQ : QPair) (e2Acc : B)
    (isFirst : Bool) : List QPair → (B × Bool)
  | [] => (e2Acc, qEq prevQ qOne)
  | fq :: rest =>
    let ul := B.add uBB (B.mul spanB (qToB prevQ))
    let uh := B.add uBB (B.mul spanB (qToB fq))
    let stepOk := band (qLe prevQ fq) (qLe fq qOne)
    bsel stepOk
      (let gUb := (B.add (iBodyPanelUb ul uh sB) (iCosIntervalUb ul uh sB nK)).upperBall
       bsel gUb.ok
         (bsel (B.le gUb mEffB)
           (splitExcessLoop uBB spanB sB mEffB nK fq e2Acc false rest)
           (bsel isFirst (badB, false)
             (let diff := B.sub ul uBB
              bsel (B.pos diff)
                (let num := B.mul (B.sub gUb mEffB) (B.powNat uh.upperBall 4)
                 let val := (B.div num (B.sq diff)).upperBall
                 splitExcessLoop uBB spanB sB mEffB nK fq (maxUb e2Acc val) false rest)
                (badB, false))))
         (badB, false))
      (badB, false)

/-- Shared helper for `FREE` side bound (`SideCert.free`). -/
def evalFreeSide (wLoB mRawHiB : B) (sQ : QPair) (nK : Nat) : SideParams :=
  let ok0 := band (band (B.pos wLoB) (B.nonneg mRawHiB))
                  (band (qPos sQ) (Nat.blt 0 nK))
  bsel ok0
    (let sB := qToB sQ
     let dHi := (B.div mRawHiB (B.sqrt wLoB)).upperBall
     bsel (B.pos dHi)
       (let cA := (B.add B.sqrt2DivPiBall (aFreeUb dHi sB)).upperBall
        let mUb := mFreeUb dHi sB nK
        ⟨cA, mUb, B.zero, band (band cA.ok mUb.ok) (B.pos mUb)⟩)
       ⟨badB, badB, badB, false⟩)
    ⟨badB, badB, badB, false⟩

/-- Evaluate `SideCert` yielding `(cAUb, mUb, eUb)` (note `xsHiB` is the upper bound on
that side's excess `xExcessPos` or `xExcessNeg` used by `mbig`!). -/
def evalSideBound (wLoB wHiB bHiB mRawHiB xsHiB : B) : SideCert → SideParams
  | .free sQ nK => evalFreeSide wLoB mRawHiB sQ nK
  | .split sQ multQ fracs nK =>
    let ok0 := band (band (band (B.pos wLoB) (B.le wLoB wHiB)) (B.nonneg bHiB))
                    (band (B.pos mRawHiB) (band (qPos sQ) (band (qLe qOne multQ) (Nat.blt 0 nK))))
    bsel ok0
      (let sB := qToB sQ
       let sw := B.sqrt wLoB
       let dHi := (B.div mRawHiB sw).upperBall
       let uB := (B.div bHiB sw).upperBall
       let cA := (B.add B.sqrt2DivPiBall (aFreeUb dHi sB)).upperBall
       bsel (B.le dHi uB)
         (let mB := bsel (B.pos uB) (mFreeUb uB sB nK) (mFreeUb dHi sB nK)
          ⟨cA, mB, B.zero, band (band cA.ok mB.ok) (B.pos mB)⟩)
         (bsel (B.pos uB)
           (let mB := mFreeUb uB sB nK
            let mEff := (B.mul mB (qToB multQ)).upperBall
            let span := B.sub dHi uB
            let (e2, loopOk) :=
              match fracs with
              | f0 :: rest => bsel (qEq f0 qZero) (splitExcessLoop uB span sB mEff nK f0 B.zero true rest) (badB, false)
              | [] => (badB, false)
            let wCap := (B.min wHiB B.one).upperBall
            let eUb := (B.div (B.mul wCap e2) mEff).upperBall
            let allOk := band (band (band cA.ok mEff.ok) (band (B.pos mEff) loopOk))
                              (band e2.ok (band wCap.ok eUb.ok))
            ⟨cA, mEff, eUb, allOk⟩)
           ⟨badB, badB, badB, false⟩))
      ⟨badB, badB, badB, false⟩
  | .mbig m sQ nK =>
    bsel (Nat.beq m 0)
      (evalFreeSide wLoB (B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg xsHiB))) sQ nK)
      (let ok0 := band (band (B.pos wLoB) (B.nonneg bHiB))
                       (band (B.nonneg xsHiB) (band (qPos sQ) (Nat.blt 0 nK)))
       bsel ok0
         (let sB := qToB sQ
          let sw := B.sqrt wLoB
          let mR := B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg xsHiB))
          let dHi := (B.div mR sw).upperBall
          let hR := B.min (B.scalePow2 bHiB 1)
                          (B.add bHiB (B.sqrtNonneg (B.div xsHiB (B.ofInt (Int.ofNat (Nat.add m 1))))))
          let hHi := (B.div hR sw).upperBall
          let mB := B.ofInt (Int.ofNat m)
          let vb1 := B.mul (B.ofInt (Int.ofNat (Nat.mul 4 m))) (B.sq bHiB)
          let vb2 := B.sq (B.add (B.mul (B.sqrt mB) bHiB) (B.sqrtNonneg xsHiB))
          let vbRaw := bestUb vb1 vb2
          let wSmLo := (B.sub B.one (B.div vbRaw wLoB)).lowerBall
          bsel (band (band (B.pos dHi) (B.pos hHi)) (B.pos wSmLo))
            (let sqWsm := B.sqrt wSmLo
             let hEff := (B.div hHi sqWsm).upperBall
             let tCut := B.div B.halfPiBall dHi
             let s2 := B.sq sB
             let sig2 := B.add B.one s2
             let cA := (B.add (B.mul B.sqrt2DivPiBall (B.sqrt sig2))
                              (B.add (iExpUb tCut sig2) (iExpUb tCut (B.add wSmLo s2)))).upperBall
             let mBody := iBodyUb5 dHi sB
             let sP := B.div sB sqWsm
             let cCos := iCosIntervalUb B.zero hEff sP nK
             let mCosSm := (B.div cCos (B.mul wSmLo sqWsm)).upperBall
             let mUb := (B.add mBody mCosSm).upperBall
             ⟨cA, mUb, B.zero, band (band cA.ok mUb.ok) (B.pos mUb)⟩)
            ⟨badB, badB, badB, false⟩)
         ⟨badB, badB, badB, false⟩)

/-! ## 5. Convex-Tangent Pair Combiners (`fPow52`) & `Δ`-Panel Checkers -/

/-- `fPow52 cA u = u² √u - cA u²`. -/
def fPow52B (cA u : B) : B :=
  B.mul (B.sq u) (B.sub (B.sqrt u) cA)

/-- `fPow52' cA u = (5/2) u √u - 2 cA u`. -/
def fPow52DerivB (cA u : B) : B :=
  B.sub (B.mul (B.mul q5_2B u) (B.sqrt u)) (B.scalePow2 (B.mul cA u) 1)

/-- Convexity check `2 cA ≤ (15/4) √uLo` for `fPow52 cA` on `[uLo, ∞)`. -/
def fPow52ConvexOk (cA uLo : B) : Bool :=
  band (B.pos uLo) (B.le (B.scalePow2 cA 1) (B.mul q15_4B (B.sqrt uLo)))

/-- Lower-bound `(L0, Sw, eMax)` representing:
`L0 + Sw · (w - wLo) - eMax · W1d ≤ pow_sum coeffPos 4 + pow_sum coeffNeg 4`
for ALL `w ≥ wLo` and `|Δ| ∈ [D0, D1]`. -/
structure PairLinOut where
  l0Lb  : B
  swLb  : B
  eMax  : B
  excluded : Bool
  ok    : Bool

/-- Asymmetric convex-tangent pair (`Engines.convex_tangent_pair_asym`) with expansion point
`ds ∈ [D0, D1]`. Sound for ALL `w ≥ wLo`, `Δ ∈ [D0, D1]`. -/
def combineAsymPair (wLoB d0B d1B dsB cAp mP cAm mM eMaxB : B) : PairLinOut :=
  let wp0 := B.add wLoB d0B
  let wm1 := B.sub wLoB d1B
  let ok0 := band (band (B.le d0B dsB) (B.le dsB d1B))
                  (band (band (B.pos mP) (B.pos mM))
                        (band (fPow52ConvexOk cAp wp0) (fPow52ConvexOk cAm wm1)))
  bsel ok0
    (let up := B.add wLoB dsB
     let um := B.sub wLoB dsB
     let sp := B.div (fPow52DerivB cAp up) mP
     let sm := B.div (fPow52DerivB cAm um) mM
     let sd := B.sub sp sm
     let dMin := B.min (B.mul sd (B.sub d0B dsB)) (B.mul sd (B.sub d1B dsB))
     let l0 := (B.add (B.add (B.div (fPow52B cAp up) mP) (B.div (fPow52B cAm um) mM)) dMin).lowerBall
     let sw := (B.add sp sm).lowerBall
     ⟨l0, sw, eMaxB, false, band (band l0.ok sw.ok) eMaxB.ok⟩)
    ⟨badB, badB, badB, false, false⟩

/-- Symmetric convex-tangent pair (`Engines.convex_tangent_pair_sym`) with shared `(cA, M, e)`. -/
def combineSymPair (wLoB d0B d1B cA mUb eUb : B) : PairLinOut :=
  let uLo := B.sub wLoB d1B
  let ok0 := band (band (B.nonneg d0B) (B.le d0B d1B))
                  (band (B.pos mUb) (fPow52ConvexOk cA uLo))
  bsel ok0
    (let wp0 := B.add wLoB d0B
     let wm0 := B.sub wLoB d0B
     let fpSum := B.add (fPow52DerivB cA wp0) (fPow52DerivB cA wm0)
     let fSum := B.add (fPow52B cA wp0) (fPow52B cA wm0)
     let l0 := (B.div fSum mUb).lowerBall
     let sw := (B.div fpSum mUb).lowerBall
     ⟨l0, sw, eUb, false, band (band l0.ok sw.ok) eUb.ok⟩)
    ⟨badB, badB, badB, false, false⟩

/-- Independent single-side (rectangular `Δ`-boxed) pair fallback:
`wp ≥ wLo + D0` and `wm ≥ wLo - D1` separately using `fPow52_tangent_le` (clamped at `0`
whenever a side is not positive/convex). -/
def evalSingleSideAt (uLoB cA mUb : B) : (B × B × Bool) :=
  bsel (fPow52ConvexOk cA uLoB)
    (let f0 := B.div (fPow52B cA uLoB) mUb
     let fp := B.div (fPow52DerivB cA uLoB) mUb
     bsel (B.nonneg fp) (f0.lowerBall, fp.lowerBall, band f0.ok fp.ok)
       (B.zero, B.zero, true))
    (B.zero, B.zero, true)

/-- Witness for one `Δ`-panel `[D0, D1]` under `F̃_±` (`w = bLo² + vLo + x̃`). -/
inductive FtildeDeltaWitness where
  /-- Trivial Parseval exclusion: `wLo + D0 > 1`. -/
  | overOne
  /-- Shared convex-tangent pair (`FREE`/`SPLIT`) on `[wLo - D1, wHi + D1]`. -/
  | symPair (side : SideCert)
  /-- Asymmetric convex-tangent pair with distinct sides & expansion point `ds ∈ [D0, D1]`. -/
  | asymPair (posSide negSide : SideCert) (ds : QPair)
  /-- Independent rectangular `Δ`-boxed tangent pair (`pos` at `wLo + D0`, `neg` at `wLo - D1`). -/
  | rectPair (posSide negSide : SideCert)
  /-- `m-BIG` excess-slicing: splits `x_+ ∈ [0, x_b]` using explicit cuts `(tHi, posSide, negSide, ds)`.
      On slice `[tLo, tHi]`, `x_+ ≤ tHi` AND `x_- ≤ x_b - tLo`. -/
  | mbigSlices (slices : List (QPair × SideCert × SideCert × QPair))

/-- Linear objective checker on `x̃ ∈ [xa, xb]` for **exclusion**: verifies
`l0 + sw · (x̃ - xa) - (c14 + eMax) · x̃ > s4Base` at BOTH `x̃ = xa` and `x̃ = xb`. -/
def checkFtildeExclPair (xaB xbB c14B s4BaseB : B) (p : PairLinOut) : Bool :=
  bsel p.ok
    (bsel p.excluded true
      (let cLin := B.add p.eMax c14B
       let gXa := B.sub (B.sub p.l0Lb (B.mul cLin xaB)) s4BaseB
       let gSl := B.sub p.swLb cLin
       let gMin := bsel (B.nonneg gSl) gXa (B.add gXa (B.mul gSl (B.sub xbB xaB)))
       B.pos gMin))
    false

/-- Exact 5-vertex polygon maximization (`Engines.poly5_max_linear`) of
`L(x, y) = c₀ + c_x · (x - x_a) + c_y · y` over
`{(x, y) : x_a ≤ x ≤ x_b, 0 ≤ y ≤ min(dw_max, x)}`. -/
def poly5MaxUb (xaQ xbQ dwMaxQ : QPair) (c0B cxB cyB : B) : B :=
  let xa := qToB xaQ
  let evalPt (xQ yQ : QPair) : B :=
    B.add (B.add c0B (B.mul cxB (B.sub (qToB xQ) xa))) (B.mul cyB (qToB yQ))
  let v1 := evalPt xaQ qZero
  let v2 := evalPt xbQ qZero
  let v3 := evalPt xaQ (qMin xaQ dwMaxQ)
  let v4 := evalPt xbQ (qMin xbQ dwMaxQ)
  let base := maxUb (maxUb v1 v2) (maxUb v3 v4)
  bsel (band (qLt xaQ dwMaxQ) (qLt dwMaxQ xbQ))
    (maxUb base (evalPt dwMaxQ dwMaxQ))
    base

/-- Check `m · W1d - 2 S₄(c) + g_loc · dw0 ≤ uLim` on `(x̃, dw0)` polygon from a `PairLinOut`
(`2 S₄(c) ≥ l0 - 2 bHi⁴ + sw · (x̃ - xa) - (14 bHi² + eMax) W1d`). -/
def evalFtildePoly5Ub (xaQ xbQ dwMaxQ mQ gLocQ : QPair) (twoBHi4B c14B : B) (p : PairLinOut) : B :=
  bsel p.ok
    (let mB := qToB mQ
     let gB := qToB gLocQ
     let xaB := qToB xaQ
     let cw := (B.add c14B p.eMax).upperBall
     let dBase := B.sub p.l0Lb twoBHi4B
     let c0 := (B.sub (B.mul (B.add mB cw) xaB) dBase).upperBall
     let cx := (B.sub (B.add mB cw) p.swLb).upperBall
     let cy := (B.sub gB (B.add mB cw)).upperBall
     poly5MaxUb xaQ xbQ dwMaxQ c0 cx cy)
    badB

/-- Check `m-BIG` excess slice list `(tHi, pSide, nSide, ds)` for `FtildeDeltaWitness.mbigSlices`.
Returns the WORST (smallest margin) `evalFtildeExcl` / `evalFtildePoly5Ub`. -/
def checkMbigSlicesExcl (wLoB wHiB bHiB mRawHiB xaB xbB c14B s4BaseB d0B d1B : B)
    (xbQ tLoQ : QPair) : List (QPair × SideCert × SideCert × QPair) → Bool
  | [] => qLe xbQ tLoQ
  | (tHiQ, pCert, mCert, dsQ) :: rest =>
    let ordOk := band (qLe tLoQ tHiQ) (qLe tHiQ xbQ)
    let xpHi := qToB tHiQ
    let xmHi := qToB (qSub xbQ tLoQ)
    let sp := evalSideBound (B.add wLoB d0B) (B.add wHiB d1B) bHiB mRawHiB xpHi pCert
    let sm := evalSideBound (B.sub wLoB d1B) (B.sub wHiB d0B) bHiB mRawHiB xmHi mCert
    let pair := bsel (band sp.ok sm.ok)
      (combineAsymPair wLoB d0B d1B (qToB dsQ) sp.cAUb sp.mUb sm.cAUb sm.mUb
        (maxUb sp.eUb sm.eUb))
      ⟨badB, badB, badB, false, false⟩
    band (band ordOk (checkFtildeExclPair xaB xbB c14B s4BaseB pair))
         (checkMbigSlicesExcl wLoB wHiB bHiB mRawHiB xaB xbB c14B s4BaseB d0B d1B xbQ tHiQ rest)

def evalMbigSlicesPoly5 (wLoB wHiB bHiB mRawHiB twoBHi4B c14B d0B d1B : B)
    (xaQ xbQ dwMaxQ mQ gLocQ tLoQ : QPair) (acc : B) :
    List (QPair × SideCert × SideCert × QPair) → (B × Bool)
  | [] => (acc, qLe xbQ tLoQ)
  | (tHiQ, pCert, mCert, dsQ) :: rest =>
    let ordOk := band (qLe tLoQ tHiQ) (qLe tHiQ xbQ)
    let xpHi := qToB tHiQ
    let xmHi := qToB (qSub xbQ tLoQ)
    let sp := evalSideBound (B.add wLoB d0B) (B.add wHiB d1B) bHiB mRawHiB xpHi pCert
    let sm := evalSideBound (B.sub wLoB d1B) (B.sub wHiB d0B) bHiB mRawHiB xmHi mCert
    let pair := bsel (band sp.ok sm.ok)
      (combineAsymPair wLoB d0B d1B (qToB dsQ) sp.cAUb sp.mUb sm.cAUb sm.mUb
        (maxUb sp.eUb sm.eUb))
      ⟨badB, badB, badB, false, false⟩
    let u := evalFtildePoly5Ub xaQ xbQ dwMaxQ mQ gLocQ twoBHi4B c14B pair
    bsel (band ordOk u.ok)
      (evalMbigSlicesPoly5 wLoB wHiB bHiB mRawHiB twoBHi4B c14B d0B d1B
        xaQ xbQ dwMaxQ mQ gLocQ tHiQ (maxUb acc u) rest)
      (badB, false)

/-- Check ONE `FtildeDeltaWitness` for `x̃`-panel **exclusion** on `|Δ| ∈ [d0Q, d1Q]`. -/
def checkFtildeDeltaExcl (bHiB wLoB wHiB mRawHiB xaB xbB c14B s4BaseB : B)
    (xbQ d0Q d1Q : QPair) (wit : FtildeDeltaWitness) : Bool :=
  let d0B := qToB d0Q
  let d1B := qToB d1Q
  let ordOk := band (qNonneg d0Q) (qLe d0Q d1Q)
  bsel ordOk
    (match wit with
     | .overOne => B.lt B.one (B.add wLoB d0B)
     | .symPair side =>
       let s := evalSideBound (B.sub wLoB d1B) (B.add wHiB d1B) bHiB mRawHiB xbB side
       let pair := bsel s.ok (combineSymPair wLoB d0B d1B s.cAUb s.mUb s.eUb)
                     ⟨badB, badB, badB, false, false⟩
       checkFtildeExclPair xaB xbB c14B s4BaseB pair
     | .asymPair pSide nSide dsQ =>
       let sp := evalSideBound (B.add wLoB d0B) (B.add wHiB d1B) bHiB mRawHiB xbB pSide
       let sm := evalSideBound (B.sub wLoB d1B) (B.sub wHiB d0B) bHiB mRawHiB xbB nSide
       let pair := bsel (band sp.ok sm.ok)
         (combineAsymPair wLoB d0B d1B (qToB dsQ) sp.cAUb sp.mUb sm.cAUb sm.mUb
           (maxUb sp.eUb sm.eUb))
         ⟨badB, badB, badB, false, false⟩
       checkFtildeExclPair xaB xbB c14B s4BaseB pair
     | .rectPair pSide nSide =>
       let wp := B.add wLoB d0B
       let wm := B.sub wLoB d1B
       let sp := evalSideBound wp (B.add wHiB d1B) bHiB mRawHiB xbB pSide
       let sm := evalSideBound wm (B.sub wHiB d0B) bHiB mRawHiB xbB nSide
       bsel (band sp.ok sm.ok)
         (let (lp, fpp, okp) := evalSingleSideAt wp sp.cAUb sp.mUb
          let (lm, fpm, okm) := evalSingleSideAt wm sm.cAUb sm.mUb
          let pair : PairLinOut :=
            ⟨(B.add lp lm).lowerBall, (B.add fpp fpm).lowerBall,
              maxUb sp.eUb sm.eUb, false, band okp okm⟩
          checkFtildeExclPair xaB xbB c14B s4BaseB pair)
         false
     | .mbigSlices slices =>
       match slices with
       | [] => false
       | _ :: _ => checkMbigSlicesExcl wLoB wHiB bHiB mRawHiB xaB xbB c14B s4BaseB d0B d1B xbQ qZero slices)
    false

/-- Evaluate ONE `FtildeDeltaWitness` upper bound on `m · W1d - 2 S₄(c) + g_loc · dw0` for
`|Δ| ∈ [d0Q, d1Q]`. `d0BaseB` is the flat lower bound `2 S₄(c) ≥ d0BaseB` (`cos2pi` / `NEW_c`). -/
def checkFtildeDeltaLinUb (bHiB wLoB wHiB mRawHiB twoBHi4B c14B xbB d0BaseB uLimB : B)
    (xaQ xbQ dwMaxQ mQ gLocQ d0Q d1Q : QPair) (wit : FtildeDeltaWitness) : Bool :=
  let d0B := qToB d0Q
  let d1B := qToB d1Q
  let ordOk := band (qNonneg d0Q) (qLe d0Q d1Q)
  -- Trivial check from flat `d0BaseB`
  let flatUb := poly5MaxUb xaQ xbQ dwMaxQ (B.sub (B.mul (qToB mQ) (qToB xaQ)) d0BaseB)
                  (qToB mQ) (B.sub (qToB gLocQ) (qToB mQ))
  let okFlat := B.le flatUb uLimB
  bsel ordOk
    (bsel okFlat true
      (match wit with
       | .overOne => B.lt B.one (B.add wLoB d0B)
       | .symPair side =>
         let s := evalSideBound (B.sub wLoB d1B) (B.add wHiB d1B) bHiB mRawHiB xbB side
         let pair := bsel s.ok (combineSymPair wLoB d0B d1B s.cAUb s.mUb s.eUb)
                       ⟨badB, badB, badB, false, false⟩
         B.le (evalFtildePoly5Ub xaQ xbQ dwMaxQ mQ gLocQ twoBHi4B c14B pair) uLimB
       | .asymPair pSide nSide dsQ =>
         let sp := evalSideBound (B.add wLoB d0B) (B.add wHiB d1B) bHiB mRawHiB xbB pSide
         let sm := evalSideBound (B.sub wLoB d1B) (B.sub wHiB d0B) bHiB mRawHiB xbB nSide
         let pair := bsel (band sp.ok sm.ok)
           (combineAsymPair wLoB d0B d1B (qToB dsQ) sp.cAUb sp.mUb sm.cAUb sm.mUb
             (maxUb sp.eUb sm.eUb))
           ⟨badB, badB, badB, false, false⟩
         B.le (evalFtildePoly5Ub xaQ xbQ dwMaxQ mQ gLocQ twoBHi4B c14B pair) uLimB
       | .rectPair pSide nSide =>
         let wp := B.add wLoB d0B
         let wm := B.sub wLoB d1B
         let sp := evalSideBound wp (B.add wHiB d1B) bHiB mRawHiB xbB pSide
         let sm := evalSideBound wm (B.sub wHiB d0B) bHiB mRawHiB xbB nSide
         bsel (band sp.ok sm.ok)
           (let (lp, fpp, okp) := evalSingleSideAt wp sp.cAUb sp.mUb
            let (lm, fpm, okm) := evalSingleSideAt wm sm.cAUb sm.mUb
            let pair : PairLinOut :=
              ⟨(B.add lp lm).lowerBall, (B.add fpp fpm).lowerBall,
                maxUb sp.eUb sm.eUb, false, band okp okm⟩
            B.le (evalFtildePoly5Ub xaQ xbQ dwMaxQ mQ gLocQ twoBHi4B c14B pair) uLimB)
           false
       | .mbigSlices slices =>
         match slices with
         | [] => false
         | _ :: _ =>
           let (u, okS) := evalMbigSlicesPoly5 wLoB wHiB bHiB mRawHiB twoBHi4B c14B d0B d1B
                             xaQ xbQ dwMaxQ mQ gLocQ qZero (B.ofInt (-1000)) slices
           band okS (B.le u uLimB)))
    false

/-- Single `Δ`-interval `[dPrev, dHi]` witness for `F̃_±`. -/
structure FtildeDeltaPanel where
  dHi : QPair
  wit : FtildeDeltaWitness

/-- Maximum `|Δ|` bound on an `x̃`-panel `[xa, xb]`: `min(2 √(vHi · xb), 1 - wLo)`. -/
def dMaxFtildeUb (vHiB wLoB xbB : B) : B :=
  let d1 := B.scalePow2 (B.sqrtNonneg (B.mul vHiB xbB)) 1
  let d2 := B.sub B.one wLoB
  bestUb d1 d2

/-- Walk `Δ`-panels covering `[0, dMax]` for `x̃`-panel **exclusion**. -/
def checkFtildeDeltaCoverExcl (bHiB wLoB wHiB mRawHiB xaB xbB c14B s4BaseB dMaxB : B)
    (xbQ dPrevQ : QPair) : List FtildeDeltaPanel → Bool
  | [] => B.le dMaxB (qToB dPrevQ)
  | p :: rest =>
    band (checkFtildeDeltaExcl bHiB wLoB wHiB mRawHiB xaB xbB c14B s4BaseB xbQ dPrevQ p.dHi p.wit)
         (checkFtildeDeltaCoverExcl bHiB wLoB wHiB mRawHiB xaB xbB c14B s4BaseB dMaxB xbQ p.dHi rest)

/-- Check ONE `x̃`-panel `[xaQ, xbQ]` is **excluded**. -/
def checkXtildePanelExcl (bLoQ bHiQ vLoQ vHiQ xaQ xbQ : QPair)
    (dPanels : List FtildeDeltaPanel) : Bool :=
  let bLo := qToB bLoQ
  let bHi := qToB bHiQ
  let vLo := qToB vLoQ
  let vHi := qToB vHiQ
  let xa := qToB xaQ
  let xb := qToB xbQ
  let w0Lo := B.add (B.sq bLo) vLo
  let wLo := B.add w0Lo xa
  let ordOk := band (qNonneg xaQ) (qLe xaQ xbQ)
  bsel ordOk
    (bsel (B.lt B.one wLo) true
      (let wHi := B.add w0Lo xb
       let dMax := dMaxFtildeUb vHi wLo xb
       bsel (B.negPred dMax) true
         (let bHi2 := B.sq bHi
          let bHi4 := B.sq bHi2
          let s4Base := (B.scalePow2 (B.add bHi4 (B.mul bHi2 vHi)) 1).upperBall
          let c14 := (B.mul (B.ofInt 14) bHi2).upperBall
          let mRaw := (B.min (B.scalePow2 bHi 1) (B.add bHi (B.sqrtNonneg xb))).upperBall
          match dPanels with
          | [] => false
          | _ :: _ => checkFtildeDeltaCoverExcl bHi wLo wHi mRaw xa xb c14 s4Base dMax xbQ qZero dPanels)))
    false

/-- A single `x̃`-exclusion panel `[xPrev, xHi]`. -/
structure XtildeExclPanel where
  xHi     : QPair
  dPanels : List FtildeDeltaPanel

/-- Check `x̃`-exclusion cover spanning `[xStartQ, xEndUbB]` (with `dMax` per panel). -/
def checkXtildeExclLoop (bLoQ bHiQ vLoQ vHiQ : QPair) (xPrevQ : QPair) (xEndQ : QPair) :
    List XtildeExclPanel → Bool
  | [] => qLe xEndQ xPrevQ
  | p :: rest =>
    band (band (qLe xPrevQ p.xHi) (checkXtildePanelExcl bLoQ bHiQ vLoQ vHiQ xPrevQ p.xHi p.dPanels))
         (checkXtildeExclLoop bLoQ bHiQ vLoQ vHiQ p.xHi xEndQ rest)

/-- Upper bound `β(1 - β)` on `[bLoQ, bHiQ] ⊆ [0, 1]`. -/
def b1mbMaxQ (bLoQ bHiQ : QPair) : QPair :=
  bsel (band (qLe bLoQ (1, 2)) (qLe (1, 2) bHiQ))
    (1, 4)
    (qMax (qMul bLoQ (qSub qOne bLoQ)) (qMul bHiQ (qSub qOne bHiQ)))

/-- Trivial Parseval upper bound on `x̃ = W1d + (β² - bLo²) + (v - vLo)`:
`min((b1mbMax + (bHi² - bLo²) + (vHi - vLo)), 1 - bLo² - vLo)`.
(Actually also `≤ (bHi - bLo²) + (vHi - vLo)` since `β(1 - β) + β² = β ≤ bHi`!) -/
def trivXtildeMaxQ (bLoQ bHiQ vLoQ vHiQ : QPair) : QPair :=
  let dw0Max := qAdd (qSub (qSq bHiQ) (qSq bLoQ)) (qSub vHiQ vLoQ)
  let c1 := qAdd (b1mbMaxQ bLoQ bHiQ) dw0Max
  let c2 := qSub qOne (qAdd (qSq bLoQ) vLoQ)
  let c3 := qAdd (qSub bHiQ (qSq bLoQ)) (qSub vHiQ vLoQ)
  qMin c1 (qMin c2 c3)

/-- Trivial upper bound on `x̃_V = W1d + (v - vLo)`:
`min(b1mbMax + (vHi - vLo), 1 - bLo² - vLo)`. -/
def trivXtildeVMaxQ (bLoQ bHiQ vLoQ vHiQ : QPair) : QPair :=
  let c1 := qAdd (b1mbMaxQ bLoQ bHiQ) (qSub vHiQ vLoQ)
  let c2 := qSub qOne (qAdd (qSq bLoQ) vLoQ)
  qMin c1 c2

/-! ## 6. Mode 4 Minority-Fiber `S_4`-Lagrange `Δ`-Panels (`x̃_V = W1d + (v - vLo)`) -/

/-- Witness for one `Δ`-panel `[d0, d1]` under minority-fiber `S4Lagrange` (`w1d_tilt = 4`). -/
inductive S4FiberDeltaWitness where
  /-- Trivial Parseval exclusion: `vLo + x_a + d0 > 1 - bLo²`. -/
  | overCap
  /-- Exclusion of positive fiber `h_+` via `s4_box_exclusion`. -/
  | exclPos (spec : S4ModelSpec)
  /-- Exclusion of negative fiber `h_-` via `s4_box_exclusion`. -/
  | exclNeg (spec : S4ModelSpec)
  /-- Joint `S4Lagrange` pair (flat `S₀`: `vp_min² S0p + vm_min² S0m` OR asymmetric convex tangent!). -/
  | pair (posSpec negSpec : S4ModelSpec) (s0p s1p s0m s1m ds : QPair)
         (pCap mCap useFlat : Bool)
  /-- Positive-fiber-only `S4Lagrange` bound (drops `pow_sum fibNeg 4 ≥ 0`). -/
  | posOnly (posSpec : S4ModelSpec) (s0p s1p : QPair) (pCap useFlat : Bool)

/-- A single `Δ`-panel `[dPrev, dHi]` for `S4Lagrange` fibers. -/
structure S4FiberDeltaPanel where
  dHi : QPair
  wit : S4FiberDeltaWitness

/-- Exact `c_oth = 12 bHi² + 2 min(bHi², xb)` from `S4Lagrange.xV_shift_absorption`. -/
def s4CothB (bHiB xbB : B) : B :=
  let b2 := B.sq bHiB
  (B.add (B.mul (B.ofInt 12) b2) (B.scalePow2 (B.min b2 xbB) 1)).upperBall

/-- Evaluate `S4FiberDeltaWitness` for `x̃_V`-panel **exclusion** on `|Δ| ∈ [d0Q, d1Q]`. -/
def checkS4FiberDeltaExcl (bLoB bHiB vLoB vCapB amaxB cOthB s4BaseB xaB xbB : B)
    (d0Q d1Q : QPair) (wit : S4FiberDeltaWitness) : Bool :=
  let okOrd := band (qNonneg d0Q) (qLe d0Q d1Q)
  let d0B := qToB d0Q
  let d1B := qToB d1Q
  let vMidLo := B.add vLoB xaB
  let vpMin := B.add vMidLo d0B
  let vmMin := B.sub vMidLo d1B
  let vpMax := B.min (B.add (B.add vLoB xbB) d1B) vCapB
  let vmMax := B.min (B.sub (B.add vLoB xbB) d0B) vCapB
  bsel okOrd
    (match wit with
     | .overCap => B.lt vCapB vpMin
     | .exclPos spec =>
       bsel (B.lt vCapB vpMin) true (checkS4SideExcl bLoB vpMin amaxB spec)
     | .exclNeg spec =>
       bsel (B.lt vCapB vpMin) true
         (band (B.pos vmMin) (checkS4SideExcl bLoB vmMin amaxB spec))
     | .pair pSpec nSpec s0p s1p s0m s1m dsQ pCap mCap useFlat =>
       bsel (B.lt vCapB vpMin) true
         (let op := evalS4SideSecant bLoB bHiB vpMin vpMax amaxB pSpec s0p s1p pCap
          let om := evalS4SideSecant bLoB bHiB vmMin vmMax amaxB nSpec s0m s1m mCap
          bsel (band op.ok op.excluded) true
            (bsel (band om.ok om.excluded) true
              (bsel (band op.ok om.ok)
                (bsel useFlat
                  (let flatLo := B.add (B.mul (B.sq vpMin) op.s0Lb) (B.mul (B.sq vmMin) om.s0Lb)
                   B.lt (B.add s4BaseB (B.mul cOthB xbB)) flatLo)
                  (let pair := combineAsymPair vMidLo d0B d1B (qToB dsQ)
                                 op.k0Ub op.cSecUb om.k0Ub om.cSecUb B.zero
                   checkFtildeExclPair xaB xbB cOthB s4BaseB pair))
                false)))
     | .posOnly pSpec s0p s1p pCap useFlat =>
       bsel (B.lt vCapB vpMin) true
         (let op := evalS4SideSecant bLoB bHiB vpMin vpMax amaxB pSpec s0p s1p pCap
          bsel op.ok
            (bsel op.excluded true
              (bsel useFlat
                (B.lt (B.add s4BaseB (B.mul cOthB xbB)) (B.mul (B.sq vpMin) op.s0Lb))
                (let (l0p, fpp, okp) := evalSingleSideAt vpMin op.k0Ub op.cSecUb
                 let pair : PairLinOut := ⟨l0p, fpp, B.zero, false, okp⟩
                 checkFtildeExclPair xaB xbB cOthB s4BaseB pair)))
            false))
    false

/-- Check `Δ`-panel cover for `x̃_V`-panel **exclusion**. -/
def checkS4FiberDeltaCoverExcl (bLoB bHiB vLoB vCapB amaxB cOthB s4BaseB xaB xbB dMaxB : B)
    (dPrevQ : QPair) : List S4FiberDeltaPanel → Bool
  | [] => B.le dMaxB (qToB dPrevQ)
  | p :: rest =>
    band (checkS4FiberDeltaExcl bLoB bHiB vLoB vCapB amaxB cOthB s4BaseB xaB xbB dPrevQ p.dHi p.wit)
         (checkS4FiberDeltaCoverExcl bLoB bHiB vLoB vCapB amaxB cOthB s4BaseB xaB xbB dMaxB p.dHi rest)

/-- Check ONE `x̃_V`-panel `[xaQ, xbQ]` is **excluded** via minority-fiber `S4Lagrange`. -/
def checkXtildeVPanelExcl (bLoQ bHiQ vLoQ vHiQ xaQ xbQ : QPair)
    (dPanels : List S4FiberDeltaPanel) : Bool :=
  let bLo := qToB bLoQ
  let bHi := qToB bHiQ
  let vLo := qToB vLoQ
  let vHi := qToB vHiQ
  let xa := qToB xaQ
  let xb := qToB xbQ
  let vCap := B.sub B.one (B.sq bLo)
  let vMidLo := B.add vLo xa
  let ordOk := band (qNonneg xaQ) (qLe xaQ xbQ)
  bsel ordOk
    (bsel (B.lt vCap vMidLo) true
      (let d1 := B.scalePow2 (B.sqrtNonneg (B.mul vHi xb)) 1
       let d2 := B.sub vCap vMidLo
       let dMax := bestUb d1 d2
       bsel (B.negPred dMax) true
         (let cOth := s4CothB bHi xb
          let s4Base := (B.scalePow2 (B.mul (B.sq bHi) vLo) 1).upperBall
          let amax := (B.min (B.min (B.scalePow2 bHi 1) (B.add bHi (B.sqrtNonneg xb)))
                             (B.sub B.one bLo)).upperBall
          match dPanels with
          | [] => false
          | _ :: _ => checkS4FiberDeltaCoverExcl bLo bHi vLo vCap amax cOth s4Base xa xb dMax qZero dPanels)))
    false

/-- Single `x̃_V`-exclusion panel `[xPrev, xHi]`. -/
structure XtildeVExclPanel where
  xHi     : QPair
  dPanels : List S4FiberDeltaPanel

def checkXtildeVExclLoop (bLoQ bHiQ vLoQ vHiQ : QPair) (xPrevQ xEndQ : QPair) :
    List XtildeVExclPanel → Bool
  | [] => qLe xEndQ xPrevQ
  | p :: rest =>
    band (band (qLe xPrevQ p.xHi) (checkXtildeVPanelExcl bLoQ bHiQ vLoQ vHiQ xPrevQ p.xHi p.dPanels))
         (checkXtildeVExclLoop bLoQ bHiQ vLoQ vHiQ p.xHi xEndQ rest)

/-- Check ONE `S4FiberDeltaWitness` upper bound on
`m · W1d - 2 S₄(c) + gB_loc · (β - bLo) + gV_loc · (v - vLo) ≤ uLim`
for `(x̃_V, dv)` with `x̃_V ∈ [xaQ, xbQ]`, `dv = v - vLo ∈ [0, min(dvMax, x̃_V)]`.
Note `d0BaseB, gBBaseB, gVBaseB` is an optional flat/tilted `2 S₄(c)` lower bound from
direct-`c` / `cos2pi`. -/
def checkS4FiberDeltaLinUb (bLoB bHiB vLoB vCapB amaxB cOthB xaB xbB d0BaseB gBLocB uLimB : B)
    (xaQ xbQ dvMaxQ mQ gVLocQ d0Q d1Q : QPair) (wit : S4FiberDeltaWitness) : Bool :=
  let okOrd := band (qNonneg d0Q) (qLe d0Q d1Q)
  let d0B := qToB d0Q
  let d1B := qToB d1Q
  let vMidLo := B.add vLoB xaB
  let vpMin := B.add vMidLo d0B
  let vmMin := B.sub vMidLo d1B
  let vpMax := B.min (B.add (B.add vLoB xbB) d1B) vCapB
  let vmMax := B.min (B.sub (B.add vLoB xbB) d0B) vCapB
  let mB := qToB mQ
  let gVB := qToB gVLocQ
  let checkWithPair (l0 sw muTilt : B) : Bool :=
    let gBShift := B.mul (posPartB (B.sub gBLocB muTilt)) (B.sub bHiB bLoB)
    let c0 := (B.add (B.sub (B.mul (B.add mB cOthB) xaB) l0) gBShift).upperBall
    let cx := (B.sub (B.add mB cOthB) sw).upperBall
    let cy := (B.sub gVB (B.add mB cOthB)).upperBall
    B.le (poly5MaxUb xaQ xbQ dvMaxQ c0 cx cy) uLimB
  bsel okOrd
    (let flatShift := B.mul (posPartB gBLocB) (B.sub bHiB bLoB)
     let flatUb := poly5MaxUb xaQ xbQ dvMaxQ
       (B.add (B.sub (B.mul mB xaB) d0BaseB) flatShift) mB (B.sub gVB mB)
     bsel (B.le flatUb uLimB) true
       (match wit with
        | .overCap => B.lt vCapB vpMin
        | .exclPos spec =>
          bsel (B.lt vCapB vpMin) true (checkS4SideExcl bLoB vpMin amaxB spec)
        | .exclNeg spec =>
          bsel (B.lt vCapB vpMin) true
            (band (B.pos vmMin) (checkS4SideExcl bLoB vmMin amaxB spec))
        | .pair pSpec nSpec s0p s1p s0m s1m dsQ pCap mCap useFlat =>
          bsel (B.lt vCapB vpMin) true
            (let op := evalS4SideSecant bLoB bHiB vpMin vpMax amaxB pSpec s0p s1p pCap
             let om := evalS4SideSecant bLoB bHiB vmMin vmMax amaxB nSpec s0m s1m mCap
             bsel (band op.ok op.excluded) true
               (bsel (band om.ok om.excluded) true
                 (bsel (band op.ok om.ok)
                   (bsel useFlat
                     (let flatLo := (B.add (B.mul (B.sq vpMin) op.s0Lb)
                                           (B.mul (B.sq vmMin) om.s0Lb)).lowerBall
                      checkWithPair flatLo B.zero B.zero)
                     (let pair := combineAsymPair vMidLo d0B d1B (qToB dsQ)
                                    op.k0Ub op.cSecUb om.k0Ub om.cSecUb B.zero
                      let muSum := (B.add op.muTiltLb om.muTiltLb).lowerBall
                      band pair.ok (checkWithPair pair.l0Lb pair.swLb muSum)))
                   false)))
        | .posOnly pSpec s0p s1p pCap useFlat =>
          bsel (B.lt vCapB vpMin) true
            (let op := evalS4SideSecant bLoB bHiB vpMin vpMax amaxB pSpec s0p s1p pCap
             bsel op.ok
               (bsel op.excluded true
                 (bsel useFlat
                   (checkWithPair (B.mul (B.sq vpMin) op.s0Lb).lowerBall B.zero B.zero)
                   (let (l0p, fpp, okp) := evalSingleSideAt vpMin op.k0Ub op.cSecUb
                    band okp (checkWithPair l0p fpp op.muTiltLb))))
               false)))
    false

/-! ## 7. Sub-Cell Exclusion & Local Affine Cut Checkers -/

/-- Certificate proving NO balanced monotone `FourierSection` exists in `[bLo, bHi] × [vLo, vHi]`. -/
inductive CellExclCert where
  /-- Parseval contradiction: `bLo + vLo > 1`. -/
  | parseval
  /-- Cosine-lattice `cos2pi` (Proposition 4.2) exclusion. -/
  | cos2pi (kCerts : List Cos2PiKCert)
  /-- `NEW_c` boxcar-averaged Neyman–Pearson exclusion (`s4_min > δ²`). -/
  | directC (c : DirectCCert)
  /-- `S4Lagrange` direct-`c` exclusion (`F_cap(S_cap) < lhs_min`). -/
  | s4Direct (spec : S4ModelSpec)
  /-- `F̃_±` exclusion of ALL `x̃ ∈ [0, trivXtildeMax]`. -/
  | xtildeAll (panels : List XtildeExclPanel)
  /-- Minority-fiber `S4Lagrange` exclusion of ALL `x̃_V ∈ [0, trivXtildeVMax]`. -/
  | xtildeVAll (panels : List XtildeVExclPanel)

/-- Verify `CellExclCert` on `[bLoQ, bHiQ] × [vLoQ, vHiQ]`. -/
def checkCellExcl (bLoQ bHiQ vLoQ vHiQ : QPair) : CellExclCert → Bool
  | .parseval =>
    band (band (qOk bLoQ) (qOk vLoQ)) (qLt qOne (qAdd bLoQ vLoQ))
  | .cos2pi kCerts =>
    checkCos2Pi bLoQ bHiQ vLoQ vHiQ qZero true kCerts
  | .directC c =>
    let out := evalDirectC bLoQ bHiQ vLoQ c
    band out.ok out.excluded
  | .s4Direct spec =>
    let boxOk := band (band (qNonneg bLoQ) (band (qLe bLoQ bHiQ) (qLe bHiQ qOne)))
                      (band (qPos vLoQ) (qLe vLoQ vHiQ))
    bsel boxOk
      (let amaxQ := qMin bHiQ (qSub qOne bLoQ)
       bsel (qLe amaxQ qZero) true
         (checkS4SideExcl (qToB bLoQ) (qToB vLoQ) (qToB amaxQ) spec))
      false
  | .xtildeAll panels =>
    let boxOk := band (band (qNonneg bLoQ) (band (qLe bLoQ bHiQ) (qLe bHiQ qOne)))
                      (band (qNonneg vLoQ) (band (qLe vLoQ vHiQ) (qLe vHiQ qOne)))
    let xEnd := trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ
    band boxOk (bsel (qLt xEnd qZero) true
      (match panels with | [] => false | _ :: _ => checkXtildeExclLoop bLoQ bHiQ vLoQ vHiQ qZero xEnd panels))
  | .xtildeVAll panels =>
    let boxOk := band (band (qNonneg bLoQ) (band (qLe bLoQ bHiQ) (qLe bHiQ qOne)))
                      (band (qPos vLoQ) (band (qLe vLoQ vHiQ) (qLe vHiQ qOne)))
    let xEnd := trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ
    band boxOk (bsel (qLt xEnd qZero) true
      (match panels with | [] => false | _ :: _ => checkXtildeVExclLoop bLoQ bHiQ vLoQ vHiQ qZero xEnd panels))

/-- Optional flat lower bound `d0 ≤ 2 S₄(c)` usable inside a `2 S₄(c)` panel. -/
inductive D0FlatCert where
  | zero
  | cos2pi (s4Min : QPair) (kCerts : List Cos2PiKCert)
  | directC (c : DirectCCert)
  | s4Direct (spec : S4ModelSpec) (s0 s1 : QPair) (useCapS1 : Bool)

def evalD0Flat (bLoQ bHiQ vLoQ vHiQ : QPair) : D0FlatCert → (B × Bool)
  | .zero => (B.zero, true)
  | .cos2pi s4Min kCerts =>
    let ok := band (qNonneg s4Min) (checkCos2Pi bLoQ bHiQ vLoQ vHiQ s4Min false kCerts)
    ((B.scalePow2 (qToB s4Min) 1).lowerBall, ok)
  | .directC c =>
    let out := evalDirectC bLoQ bHiQ vLoQ c
    bsel (band out.ok (bsel out.excluded false (B.nonneg out.d0Lb)))
      (out.d0Lb, true) (badB, false)
  | .s4Direct spec s0 s1 useCap =>
    let out := evalS4Direct bLoQ bHiQ vLoQ vHiQ spec s0 s1 useCap true
    bsel (band out.ok (bsel out.excluded false (B.nonneg out.d0Lb)))
      (out.d0Lb, true) (badB, false)

/-- Local `W₁(d)` upper bound certificate on a sub-cell `[bLo, bHi] × [vLo, vHi]`. -/
inductive W1dCellCert where
  /-- Trivial Parseval bound `W₁(d) ≤ min(max β(1-β), 1 - bLo² - vLo)` (`gB = gV = 0`). -/
  | triv
  /-- `x̃` exclusion of `[uTilde, trivXtildeMax]`.
      - `tilted = false`: `W₁(d) ≤ uTilde` (`gB = gV = 0`)
      - `tilted = true`: `W₁(d) + 2 bLo (β - bLo) + (v - vLo) ≤ uTilde` (`gB = 2 bLo, gV = 1`). -/
  | xtildeCap (uTilde : QPair) (tilted : Bool) (tail : List XtildeExclPanel)
  /-- `x̃_V` exclusion of `[uTildeV, trivXtildeVMax]` (Mode 4 `S4Lagrange`).
      - `tilted = false`: `W₁(d) ≤ uTildeV` (`gB = gV = 0`)
      - `tilted = true`: `W₁(d) + (v - vLo) ≤ uTildeV` (`gB = 0, gV = 1`). -/
  | xtildeVCap (uTildeV : QPair) (tilted : Bool) (tail : List XtildeVExclPanel)

/-- Returns `(uLoc, gBLoc, gVLoc, ok)` certifying
`S.W1d + gBLoc (β - bLo) + gVLoc (v - vLo) ≤ uLoc`. -/
def evalW1dCell (bLoQ bHiQ vLoQ vHiQ : QPair) : W1dCellCert → (B × B × B × Bool)
  | .triv =>
    let uQ := qMin (b1mbMaxQ bLoQ bHiQ) (qSub qOne (qAdd (qSq bLoQ) vLoQ))
    let u := posPartB (qToB uQ)
    (u.upperBall, B.zero, B.zero, qOk uQ)
  | .xtildeCap uT tilted tail =>
    let xEnd := trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ
    let okU := band (qNonneg uT)
      (bsel (qLe xEnd uT) true (checkXtildeExclLoop bLoQ bHiQ vLoQ vHiQ uT xEnd tail))
    let uB := (qToB uT).upperBall
    let gB := bsel tilted (qToB (qMul (2, 1) bLoQ)).lowerBall B.zero
    let gV := bsel tilted B.one B.zero
    (uB, gB, gV, band okU (band uB.ok gB.ok))
  | .xtildeVCap uTV tilted tail =>
    let xEnd := trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ
    let okU := band (qNonneg uTV)
      (bsel (qLe xEnd uTV) true (checkXtildeVExclLoop bLoQ bHiQ vLoQ vHiQ uTV xEnd tail))
    let uB := (qToB uTV).upperBall
    let gV := bsel tilted B.one B.zero
    (uB, B.zero, gV, band okU uB.ok)

/-- Single `x̃`-panel `[xPrev, xHi]` for bounding `m W₁(d) - 2 S₄(c) + g_loc dw0 ≤ uLim`. -/
structure XtildeLinPanel where
  xHi     : QPair
  dPanels : List FtildeDeltaPanel

def checkFtildeDeltaCoverLin (bHiB wLoB wHiB mRawHiB twoBHi4B c14B xbB d0BaseB uLimB dMaxB : B)
    (xaQ xbQ dwMaxQ mQ gLocQ dPrevQ : QPair) : List FtildeDeltaPanel → Bool
  | [] => B.le dMaxB (qToB dPrevQ)
  | p :: rest =>
    band (checkFtildeDeltaLinUb bHiB wLoB wHiB mRawHiB twoBHi4B c14B xbB d0BaseB uLimB
            xaQ xbQ dwMaxQ mQ gLocQ dPrevQ p.dHi p.wit)
         (checkFtildeDeltaCoverLin bHiB wLoB wHiB mRawHiB twoBHi4B c14B xbB d0BaseB uLimB dMaxB
            xaQ xbQ dwMaxQ mQ gLocQ p.dHi rest)

def checkXtildeLinLoop (bLoQ bHiQ vLoQ vHiQ mQ gLocQ : QPair) (d0BaseB uLimB : B)
    (xPrevQ xEndQ : QPair) : List XtildeLinPanel → Bool
  | [] => qLe xEndQ xPrevQ
  | p :: rest =>
    let xaQ := xPrevQ
    let xbQ := p.xHi
    let ordOk := qLe xaQ xbQ
    let dwMaxQ := qAdd (qSub (qSq bHiQ) (qSq bLoQ)) (qSub vHiQ vLoQ)
    let bLo := qToB bLoQ; let bHi := qToB bHiQ
    let vLo := qToB vLoQ; let vHi := qToB vHiQ
    let w0Lo := B.add (B.sq bLo) vLo
    let xaB := qToB xaQ; let xbB := qToB xbQ
    let wLo := B.add w0Lo xaB; let wHi := B.add w0Lo xbB
    let bHi2 := B.sq bHi
    let twoBHi4 := (B.scalePow2 (B.sq bHi2) 1).upperBall
    let c14 := (B.mul (B.ofInt 14) bHi2).upperBall
    let mRaw := (B.min (B.scalePow2 bHi 1) (B.add bHi (B.sqrtNonneg xbB))).upperBall
    let panelOk :=
      bsel (B.lt B.one wLo) true
        (let dMax := dMaxFtildeUb vHi wLo xbB
         bsel (B.negPred dMax) true
           (match p.dPanels with
            | [] => false
            | _ :: _ => checkFtildeDeltaCoverLin bHi wLo wHi mRaw twoBHi4 c14 xbB d0BaseB uLimB dMax
                xaQ xbQ dwMaxQ mQ gLocQ qZero p.dPanels))
    band (band ordOk panelOk)
         (checkXtildeLinLoop bLoQ bHiQ vLoQ vHiQ mQ gLocQ d0BaseB uLimB xbQ xEndQ rest)

/-- Single `x̃_V`-panel `[xPrev, xHi]` for bounding `m W₁(d) - 2 S₄(c) + gB(β - bLo) + gV(v - vLo) ≤ uLim`. -/
structure XtildeVLinPanel where
  xHi     : QPair
  dPanels : List S4FiberDeltaPanel

def checkS4FiberDeltaCoverLin (bLoB bHiB vLoB vCapB amaxB cOthB xaB xbB d0BaseB gBLocB uLimB dMaxB : B)
    (xaQ xbQ dvMaxQ mQ gVLocQ dPrevQ : QPair) : List S4FiberDeltaPanel → Bool
  | [] => B.le dMaxB (qToB dPrevQ)
  | p :: rest =>
    band (checkS4FiberDeltaLinUb bLoB bHiB vLoB vCapB amaxB cOthB xaB xbB d0BaseB gBLocB uLimB
            xaQ xbQ dvMaxQ mQ gVLocQ dPrevQ p.dHi p.wit)
         (checkS4FiberDeltaCoverLin bLoB bHiB vLoB vCapB amaxB cOthB xaB xbB d0BaseB gBLocB uLimB dMaxB
            xaQ xbQ dvMaxQ mQ gVLocQ p.dHi rest)

def checkXtildeVLinLoop (bLoQ bHiQ vLoQ vHiQ mQ gVLocQ : QPair) (d0BaseB gBLocB uLimB : B)
    (xPrevQ xEndQ : QPair) : List XtildeVLinPanel → Bool
  | [] => qLe xEndQ xPrevQ
  | p :: rest =>
    let xaQ := xPrevQ; let xbQ := p.xHi
    let ordOk := qLe xaQ xbQ
    let dvMaxQ := qSub vHiQ vLoQ
    let bLo := qToB bLoQ; let bHi := qToB bHiQ
    let vLo := qToB vLoQ; let vHi := qToB vHiQ
    let vCap := B.sub B.one (B.sq bLo)
    let xaB := qToB xaQ; let xbB := qToB xbQ
    let vMidLo := B.add vLo xaB
    let panelOk :=
      bsel (B.lt vCap vMidLo) true
        (let dMax := bestUb (B.scalePow2 (B.sqrtNonneg (B.mul vHi xbB)) 1) (B.sub vCap vMidLo)
         bsel (B.negPred dMax) true
           (let cOth := s4CothB bHi xbB
            let amax := (B.min (B.min (B.scalePow2 bHi 1) (B.add bHi (B.sqrtNonneg xbB)))
                               (B.sub B.one bLo)).upperBall
            match p.dPanels with
            | [] => false
            | _ :: _ => checkS4FiberDeltaCoverLin bLo bHi vLo vCap amax cOth xaB xbB d0BaseB gBLocB uLimB dMax
                xaQ xbQ dvMaxQ mQ gVLocQ qZero p.dPanels))
    band (band ordOk panelOk)
         (checkXtildeVLinLoop bLoQ bHiQ vLoQ vHiQ mQ gVLocQ d0BaseB gBLocB uLimB xbQ xEndQ rest)

/-- Local certificate for coupled objective `m · W₁(d) - 2 S₄(c)` (`m ≥ 0`; note `m = 0` is
the pure `d0` row `117` `-2 S₄(c)`!). -/
inductive CoupledCellCert where
  /-- Pure lower bound `2 S₄(c) ≥ 0` + `m · wCap` (covers trivial `m = 0` or low-`β²+v` cells). -/
  | splitZero (wCap : W1dCellCert)
  /-- Flat `cos2pi` `d0 ≥ 2 s4Min` + `m · wCap`. -/
  | splitCos2Pi (s4Min : QPair) (kCerts : List Cos2PiKCert) (wCap : W1dCellCert)
  /-- Tilted `NEW_c` (`2 S₄(c) ≥ d0 + gB_dir(β - bLo) + gV_dir(v - vLo)`) + `m · wCap`. -/
  | splitDirectC (c : DirectCCert) (wCap : W1dCellCert)
  /-- Tilted `S4Lagrange` direct-`c` (`2 S₄(c) ≥ d0 + gB(β - bLo) + gV(v - vLo)`) + `m · wCap`. -/
  | splitS4Direct (spec : S4ModelSpec) (s0 s1 : QPair) (useCapS1 useFlat : Bool)
                  (wCap : W1dCellCert)
  /-- Coupled `x̃`-panel cover on `[0, uTilde]` (`g_loc ≥ 0`, e.g. `0` or `m + 1`) + tail
      exclusion on `[uTilde, trivXtildeMax]`, certifying `≤ uLocQ` via 5-vertex `poly5MaxUb`. -/
  | xtildePanels (gLoc uLoc uTilde : QPair) (d0Base : D0FlatCert)
                 (linPanels : List XtildeLinPanel) (tailExcl : List XtildeExclPanel)
  /-- Mode 4 coupled `x̃_V`-panel cover on `[0, uTildeV]` (`gB_loc, gV_loc ≥ 0`) + tail
      exclusion on `[uTildeV, trivXtildeVMax]`, certifying `≤ uLocQ`. -/
  | xtildeVPanels (gBLoc gVLoc uLoc uTildeV : QPair) (d0Base : D0FlatCert)
                  (linPanels : List XtildeVLinPanel) (tailExcl : List XtildeVExclPanel)

/-- Evaluate `CoupledCellCert` for slope `mQ ≥ 0` on `[bLoQ, bHiQ] × [vLoQ, vHiQ]`.
Returns `(uLoc, gBLoc, gVLoc, ok)` with exact `m W₁(d) - 2 S₄(c) + gBLoc(β - bLo) + gVLoc(v - vLo) ≤ uLoc`. -/
def evalCoupledCell (bLoQ bHiQ vLoQ vHiQ mQ : QPair) : CoupledCellCert → (B × B × B × Bool)
  | .splitZero wCap =>
    let (uw, gwB, gwV, okw) := evalW1dCell bLoQ bHiQ vLoQ vHiQ wCap
    let mB := qToB mQ
    ((B.mul mB uw).upperBall, (B.mul mB gwB).lowerBall, (B.mul mB gwV).lowerBall,
      band (qNonneg mQ) okw)
  | .splitCos2Pi s4Min kCerts wCap =>
    let (uw, gwB, gwV, okw) := evalW1dCell bLoQ bHiQ vLoQ vHiQ wCap
    let okc := band (qNonneg s4Min) (checkCos2Pi bLoQ bHiQ vLoQ vHiQ s4Min false kCerts)
    let mB := qToB mQ
    let d0 := (B.scalePow2 (qToB s4Min) 1).lowerBall
    let u := (B.sub (B.mul mB uw) d0).upperBall
    (u, (B.mul mB gwB).lowerBall, (B.mul mB gwV).lowerBall,
      band (band (qNonneg mQ) okw) (band okc u.ok))
  | .splitDirectC c wCap =>
    let (uw, gwB, gwV, okw) := evalW1dCell bLoQ bHiQ vLoQ vHiQ wCap
    let d := evalDirectC bLoQ bHiQ vLoQ c
    let okd := band d.ok (bsel d.excluded false true)
    let mB := qToB mQ
    let u := (B.sub (B.mul mB uw) d.d0Lb).upperBall
    let gB := (B.add (B.mul mB gwB) d.gBLb).lowerBall
    let gV := (B.add (B.mul mB gwV) d.gVLb).lowerBall
    (u, gB, gV, band (band (qNonneg mQ) okw) (band okd (band u.ok (band gB.ok gV.ok))))
  | .splitS4Direct spec s0 s1 useCap useFlat wCap =>
    let (uw, gwB, gwV, okw) := evalW1dCell bLoQ bHiQ vLoQ vHiQ wCap
    let d := evalS4Direct bLoQ bHiQ vLoQ vHiQ spec s0 s1 useCap useFlat
    let okd := band d.ok (bsel d.excluded false true)
    let mB := qToB mQ
    let u := (B.sub (B.mul mB uw) d.d0Lb).upperBall
    let gB := (B.add (B.mul mB gwB) d.gBLb).lowerBall
    let gV := (B.add (B.mul mB gwV) d.gVLb).lowerBall
    (u, gB, gV, band (band (qNonneg mQ) okw) (band okd (band u.ok (band gB.ok gV.ok))))
  | .xtildePanels gLoc uLoc uT d0Base linPanels tailExcl =>
    let xEnd := trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ
    let (d0B, okD0) := evalD0Flat bLoQ bHiQ vLoQ vHiQ d0Base
    let okTail := bsel (qLe xEnd uT) true (checkXtildeExclLoop bLoQ bHiQ vLoQ vHiQ uT xEnd tailExcl)
    let uLimB := qToB uLoc
    let okLin := match linPanels with
      | [] => false
      | _ :: _ => checkXtildeLinLoop bLoQ bHiQ vLoQ vHiQ mQ gLoc d0B uLimB qZero uT linPanels
    let gBB := (qToB (qMul (qMul (2, 1) bLoQ) gLoc)).lowerBall
    let gVB := (qToB gLoc).lowerBall
    let okAll := band (band (band (qNonneg mQ) (qNonneg gLoc)) (band (qOk uLoc) (qNonneg uT)))
                      (band okD0 (band okTail okLin))
    (uLimB.upperBall, gBB, gVB, band okAll (band gBB.ok gVB.ok))
  | .xtildeVPanels gBLoc gVLoc uLoc uTV d0Base linPanels tailExcl =>
    let xEnd := trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ
    let (d0B, okD0) := evalD0Flat bLoQ bHiQ vLoQ vHiQ d0Base
    let okTail := bsel (qLe xEnd uTV) true (checkXtildeVExclLoop bLoQ bHiQ vLoQ vHiQ uTV xEnd tailExcl)
    let uLimB := qToB uLoc
    let gBB := qToB gBLoc
    let gVB := qToB gVLoc
    let okLin := match linPanels with
      | [] => false
      | _ :: _ => checkXtildeVLinLoop bLoQ bHiQ vLoQ vHiQ mQ gVLoc d0B gBB uLimB qZero uTV linPanels
    let okAll := band (band (band (qNonneg mQ) (qOk gBLoc)) (band (qOk gVLoc) (band (qOk uLoc) (qNonneg uTV))))
                      (band okD0 (band okTail okLin))
    (uLimB.upperBall, gBB, gVB, band okAll (band gBB.ok gVB.ok))

/-! ## 8. Top-Level 2D Sub-Cell Partition Checkers (`checkFourierCut` & `checkFourierExcl`) -/

/-- Exact objective selector for a 2D affine Fourier cut on `[B_lo, B_hi] × [V_lo, V_hi]`. -/
inductive FourierObj where
  /-- Pure `W₁(d)` upper bound: `S.W1d + gB (β - B_lo) + gV (v - V_lo) ≤ U` (Rows 98, 115, 116). -/
  | w1d
  /-- Coupled `(m · W₁(d) - 2 S₄(c))` upper bound (`m ≥ 0`): `m = 0` is Row 117 (`-2 S₄(c) ≤ -d0_min`);
      `m ∈ {2/5, 4/5, 7/5, 11/5, 7/2}` are Rows 118–132. -/
  | coupled (m : QPair)

/-- Per-sub-cell certificate for a 2D grid partition of `[B_lo, B_hi] × [V_lo, V_hi]`. -/
inductive CutCellCert where
  | excluded (c : CellExclCert)
  | w1d (c : W1dCellCert)
  | coupled (c : CoupledCellCert)

/-- Check exact re-tilt bound (`Engines.fit_2d_plane_cell_le`):
`uLoc + gB(bi - B_lo) + gV(vj - V_lo) + max(0, gB - gB_loc)(bi1 - bi) + max(0, gV - gV_loc)(vj1 - vj) ≤ U`. -/
def checkRetiltCell (bLoG vLoG bi bi1 vj vj1 gBG gVG uGlob : QPair) (uLoc gBLoc gVLoc : B) : Bool :=
  let gBB := qToB gBG; let gVB := qToB gVG
  let shiftB := B.mul gBB (qToB (qSub bi bLoG))
  let shiftV := B.mul gVB (qToB (qSub vj vLoG))
  let penB := B.mul (posPartB (B.sub gBB gBLoc)) (qToB (qSub bi1 bi))
  let penV := B.mul (posPartB (B.sub gVB gVLoc)) (qToB (qSub vj1 vj))
  let rhs := B.add (B.add (B.add uLoc shiftB) shiftV) (B.add penB penV)
  B.le rhs (qToB uGlob)

/-- Complete rectangular sub-cell `β × v` row checker. -/
def checkCutRow (obj : FourierObj) (bLoG vLoG bi bi1 gBG gVG uGlob : QPair)
    (vPrev : QPair) : List QPair → List CutCellCert → Bool
  | [], [] => false
  | [vLast], [cell] =>
    band (qLe vPrev vLast)
      (match obj, cell with
       | _, .excluded ce => checkCellExcl bi bi1 vPrev vLast ce
       | .w1d, .w1d cw =>
         let (uL, gBL, gVL, ok) := evalW1dCell bi bi1 vPrev vLast cw
         band ok (checkRetiltCell bLoG vLoG bi bi1 vPrev vLast gBG gVG uGlob uL gBL gVL)
       | .coupled mQ, .coupled cc =>
         let (uL, gBL, gVL, ok) := evalCoupledCell bi bi1 vPrev vLast mQ cc
         band ok (checkRetiltCell bLoG vLoG bi bi1 vPrev vLast gBG gVG uGlob uL gBL gVL)
       | _, _ => false)
  | vNext :: vRest, cell :: cRest =>
    let okCell :=
      band (qLe vPrev vNext)
        (match obj, cell with
         | _, .excluded ce => checkCellExcl bi bi1 vPrev vNext ce
         | .w1d, .w1d cw =>
           let (uL, gBL, gVL, ok) := evalW1dCell bi bi1 vPrev vNext cw
           band ok (checkRetiltCell bLoG vLoG bi bi1 vPrev vNext gBG gVG uGlob uL gBL gVL)
         | .coupled mQ, .coupled cc =>
           let (uL, gBL, gVL, ok) := evalCoupledCell bi bi1 vPrev vNext mQ cc
           band ok (checkRetiltCell bLoG vLoG bi bi1 vPrev vNext gBG gVG uGlob uL gBL gVL)
         | _, _ => false)
    band okCell (checkCutRow obj bLoG vLoG bi bi1 gBG gVG uGlob vNext vRest cRest)
  | _, _ => false

/-- Verify a finite non-empty ascending list of cuts spans `[lo, hi]` (`cuts = [c₁, ..., c_m]`
with `c_m == hi`). -/
def lastCutEq (lo hi : QPair) : List QPair → Bool
  | [] => false
  | [x] => band (qLe lo x) (qEq x hi)
  | x :: rest => band (qLe lo x) (lastCutEq x hi rest)

def checkCutGrid (obj : FourierObj) (bLoG vLoG gBG gVG uGlob : QPair)
    (vCuts : List QPair) (bPrev : QPair) : List QPair → List (List CutCellCert) → Bool
  | [], [] => true
  | bNext :: bRest, row :: rRest =>
    band (band (qLe bPrev bNext)
               (checkCutRow obj bLoG vLoG bPrev bNext gBG gVG uGlob vLoG vCuts row))
         (checkCutGrid obj bLoG vLoG gBG gVG uGlob vCuts bNext bRest rRest)
  | _, _ => false

/-- Complete certificate for ONE global 2D affine Fourier cut on `[bLo, bHi] × [vLo, vHi]`. -/
structure FourierCutCert where
  obj   : FourierObj
  bLo   : QPair
  bHi   : QPair
  vLo   : QPair
  vHi   : QPair
  uGlob : QPair
  gB    : QPair
  gV    : QPair
  /-- Interior-and-right `β`-cuts `[b₁, ..., b_nB]` (with `b_nB = bHi`, anchored at `b₀ = bLo`). -/
  bCuts : List QPair
  /-- Interior-and-right `v`-cuts `[v₁, ..., v_nV]` (with `v_nV = vHi`, anchored at `v₀ = vLo`). -/
  vCuts : List QPair
  /-- `nB` rows, each containing `nV` `CutCellCert` entries. -/
  grid  : List (List CutCellCert)

/-- **Top-Level Pure-`Init` Affine Cut Checker** (handles ALL `w1d_tilt ∈ {0, 1, 2, 3, 4}`!).
Checks:
- `obj = .w1d`      ⇒ `W₁(d) + gB (β - bLo) + gV (v - vLo) ≤ uGlob`
- `obj = .coupled m` ⇒ `m W₁(d) - 2 S₄(c) + gB (β - bLo) + gV (v - vLo) ≤ uGlob`. -/
def checkFourierCut (cert : FourierCutCert) : Bool :=
  let boxOk :=
    band (band (qNonneg cert.bLo) (band (qLe cert.bLo cert.bHi) (qLe cert.bHi qOne)))
         (band (qNonneg cert.vLo) (band (qLe cert.vLo cert.vHi) (qLe cert.vHi qOne)))
  let objOk := match cert.obj with | .w1d => true | .coupled m => qNonneg m
  let paramOk := band (qOk cert.uGlob) (band (qOk cert.gB) (qOk cert.gV))
  let spanOk := band (lastCutEq cert.bLo cert.bHi cert.bCuts)
                     (lastCutEq cert.vLo cert.vHi cert.vCuts)
  band (band (band boxOk objOk) (band paramOk spanOk))
       (checkCutGrid cert.obj cert.bLo cert.vLo cert.gB cert.gV cert.uGlob
         cert.vCuts cert.bLo cert.bCuts cert.grid)

/-- Complete box-exclusion checker row loop. -/
def checkExclRow (bi bi1 vPrev : QPair) : List QPair → List CellExclCert → Bool
  | [], [] => true
  | vNext :: vRest, ce :: cRest =>
    band (band (qLe vPrev vNext) (checkCellExcl bi bi1 vPrev vNext ce))
         (checkExclRow bi bi1 vNext vRest cRest)
  | _, _ => false

def checkExclGrid (vCuts : List QPair) (vLo bPrev : QPair) :
    List QPair → List (List CellExclCert) → Bool
  | [], [] => true
  | bNext :: bRest, row :: rRest =>
    band (band (qLe bPrev bNext) (checkExclRow bPrev bNext vLo vCuts row))
         (checkExclGrid vCuts vLo bNext bRest rRest)
  | _, _ => false

/-- Complete certificate for **`fourier_w1d` box exclusion** on `[bLo, bHi] × [vLo, vHi]`. -/
structure FourierExclCert where
  bLo   : QPair
  bHi   : QPair
  vLo   : QPair
  vHi   : QPair
  bCuts : List QPair
  vCuts : List QPair
  grid  : List (List CellExclCert)

/-- **Top-Level Pure-`Init` Box-Exclusion Checker (`fourier_w1d`).** -/
def checkFourierExcl (cert : FourierExclCert) : Bool :=
  let boxOk :=
    band (band (qNonneg cert.bLo) (band (qLe cert.bLo cert.bHi) (qLe cert.bHi qOne)))
         (band (qNonneg cert.vLo) (band (qLe cert.vLo cert.vHi) (qLe cert.vHi qOne)))
  let spanOk := band (lastCutEq cert.bLo cert.bHi cert.bCuts)
                     (lastCutEq cert.vLo cert.vHi cert.vCuts)
  band (band boxOk spanOk) (checkExclGrid cert.vCuts cert.vLo cert.bLo cert.bCuts cert.grid)

/-! ## 9. Standard Slope Table & Row-Level Verification Convenience -/

/-- The 5 coupled `(W₁(d), E[Y⁴])` slopes used in rows `118..132` (`exact_fourier_w1d.EY4_SLOPES`). -/
def ey4Slope : Nat → QPair
  | 0 => (2, 5)
  | 1 => (4, 5)
  | 2 => (7, 5)
  | 3 => (11, 5)
  | _ => (7, 2)

end YuQ9.Cert.FourierEval
/-! upstream: YuQ9.Cert.FourierSoundCore -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.FourierSoundCore`: Core Soundness Lemmas for `FourierEvalCore`

Establishes real-number soundness (`Bmem`, `BUb`, `BLb`) of:
1. Exact rational `QPair` operations and predicates.
2. One-sided ball bounds `BUb`/`BLb`, `bestUb`/`maxUb`/`posPartB`, and constant enclosures.
3. Gaussian tail `iExpExactB`, `iExpAsymUb`, `iExpUb`, `iExpDiffUb` (`GaussianAux.I_exp_eq`).
4. Body integral `mBodyClosedB`, `iBodyPanelUb`, `iBodyUb5` (`BodyAux.body_poly_bound` + `M₁..M₃, R₁`).
5. `NEW_c` `gTildeB`, `gAbB`, `iExpTotAbUb`, `iBodyAbUb` (`NewCAux`).
6. `cos2pi` `cos2piPminB`, `cos2piGkPtB`, `cos2piGkPanelUb` (`Cos2Pi`).
7. `S_4`-Lagrange primitives `g2ptB`, `m1AntiderivB`, `r1TailB`, `psiKValB`, `psiKDerivB`,
   `psiKLobeMinLb`, `supLagrangePanelUb` (`S4Lagrange`).
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open Real MeasureTheory Set Finset
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier

/-! ## 1. `QPair` Real Denotation & Exact Rational Comparison Soundness -/

/-- Exact real value of a `QPair = (n, d)`. -/
noncomputable def ratReal (q : QPair) : ℝ := (q.1 : ℝ) / (q.2 : ℝ)

lemma qOk_iff (q : QPair) : qOk q = true ↔ 0 < q.2 := by
  unfold qOk
  exact ⟨fun h => Nat.blt_eq.mp h, fun h => Nat.blt_eq.mpr h⟩

lemma qOk_pos_cast {q : QPair} (hq : qOk q = true) : (0 : ℝ) < (q.2 : ℝ) :=
  Nat.cast_pos.mpr ((qOk_iff q).mp hq)

lemma ratReal_zero : ratReal qZero = 0 := by unfold ratReal qZero; norm_num
lemma ratReal_one : ratReal qOne = 1 := by unfold ratReal qOne; norm_num
lemma qOk_zero : qOk qZero = true := by decide
lemma qOk_one : qOk qOne = true := by decide

lemma qLe_sound {a b : QPair} (h : qLe a b = true) :
    qOk a = true ∧ qOk b = true ∧ ratReal a ≤ ratReal b := by
  unfold qLe at h
  obtain ⟨hab, hle⟩ := band_eq_true_iff.mp h
  obtain ⟨ha, hb⟩ := band_eq_true_iff.mp hab
  refine ⟨ha, hb, ?_⟩
  have hda : (0 : ℝ) < (a.2 : ℝ) := qOk_pos_cast ha
  have hdb : (0 : ℝ) < (b.2 : ℝ) := qOk_pos_cast hb
  have hint : a.1 * Int.ofNat b.2 ≤ b.1 * Int.ofNat a.2 := by
    unfold intLe at hle; exact of_decide_eq_true hle
  have hcast : (a.1 : ℝ) * (b.2 : ℝ) ≤ (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast hint
  unfold ratReal
  rwa [div_le_div_iff₀ hda hdb]

lemma qLt_sound {a b : QPair} (h : qLt a b = true) :
    qOk a = true ∧ qOk b = true ∧ ratReal a < ratReal b := by
  unfold qLt at h
  obtain ⟨hab, hlt⟩ := band_eq_true_iff.mp h
  obtain ⟨ha, hb⟩ := band_eq_true_iff.mp hab
  refine ⟨ha, hb, ?_⟩
  have hda : (0 : ℝ) < (a.2 : ℝ) := qOk_pos_cast ha
  have hdb : (0 : ℝ) < (b.2 : ℝ) := qOk_pos_cast hb
  have hint : a.1 * Int.ofNat b.2 < b.1 * Int.ofNat a.2 := by
    unfold intLt at hlt; exact of_decide_eq_true hlt
  have hcast : (a.1 : ℝ) * (b.2 : ℝ) < (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast hint
  unfold ratReal
  rwa [div_lt_div_iff₀ hda hdb]

lemma qEq_sound {a b : QPair} (h : qEq a b = true) :
    qOk a = true ∧ qOk b = true ∧ ratReal a = ratReal b := by
  unfold qEq at h
  obtain ⟨hab, heq⟩ := band_eq_true_iff.mp h
  obtain ⟨ha, hb⟩ := band_eq_true_iff.mp hab
  refine ⟨ha, hb, ?_⟩
  have hda : (0 : ℝ) < (a.2 : ℝ) := qOk_pos_cast ha
  have hdb : (0 : ℝ) < (b.2 : ℝ) := qOk_pos_cast hb
  have hint : a.1 * Int.ofNat b.2 = b.1 * Int.ofNat a.2 := by
    unfold intEq at heq; exact of_decide_eq_true heq
  have hcast : (a.1 : ℝ) * (b.2 : ℝ) = (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast hint
  unfold ratReal
  rwa [div_eq_div_iff hda.ne' hdb.ne']

lemma qLe_complete {a b : QPair} (ha : qOk a = true) (hb : qOk b = true)
    (hle : ratReal a ≤ ratReal b) : qLe a b = true := by
  have hda : (0 : ℝ) < (a.2 : ℝ) := qOk_pos_cast ha
  have hdb : (0 : ℝ) < (b.2 : ℝ) := qOk_pos_cast hb
  unfold ratReal at hle
  rw [div_le_div_iff₀ hda hdb] at hle
  have hint : a.1 * Int.ofNat b.2 ≤ b.1 * Int.ofNat a.2 := by exact_mod_cast hle
  unfold qLe intLe
  rw [band_eq_true_iff, band_eq_true_iff]
  exact ⟨⟨ha, hb⟩, decide_eq_true hint⟩

lemma qLe_false_gt {a b : QPair} (ha : qOk a = true) (hb : qOk b = true)
    (h : qLe a b = false) : ratReal b < ratReal a := by
  by_contra hle; push Not at hle
  have := qLe_complete ha hb hle; rw [this] at h; cases h

lemma qLt_false_ge {a b : QPair} (ha : qOk a = true) (hb : qOk b = true)
    (h : qLt a b = false) : ratReal b ≤ ratReal a := by
  by_contra hlt; push Not at hlt
  have hda := qOk_pos_cast ha; have hdb := qOk_pos_cast hb
  unfold ratReal at hlt; rw [div_lt_div_iff₀ hda hdb] at hlt
  have hint : a.1 * Int.ofNat b.2 < b.1 * Int.ofNat a.2 := by exact_mod_cast hlt
  have htrue : qLt a b = true := by
    unfold qLt intLt
    rw [band_eq_true_iff, band_eq_true_iff]
    exact ⟨⟨ha, hb⟩, decide_eq_true hint⟩
  rw [htrue] at h; cases h

lemma qPos_sound {q : QPair} (h : qPos q = true) : qOk q = true ∧ 0 < ratReal q := by
  unfold qPos at h
  obtain ⟨hq, hlt⟩ := band_eq_true_iff.mp h
  refine ⟨hq, div_pos ?_ (qOk_pos_cast hq)⟩
  unfold intLt at hlt; exact_mod_cast of_decide_eq_true hlt

lemma qNonneg_sound {q : QPair} (h : qNonneg q = true) : qOk q = true ∧ 0 ≤ ratReal q := by
  unfold qNonneg at h
  obtain ⟨hq, hle⟩ := band_eq_true_iff.mp h
  refine ⟨hq, div_nonneg ?_ (qOk_pos_cast hq).le⟩
  unfold intLe at hle; exact_mod_cast of_decide_eq_true hle

lemma qOk_add {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    qOk (qAdd a b) = true := by
  rw [qOk_iff] at ha hb ⊢; exact Nat.mul_pos ha hb

lemma qOk_sub {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    qOk (qSub a b) = true := by
  rw [qOk_iff] at ha hb ⊢; exact Nat.mul_pos ha hb

lemma qOk_mul {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    qOk (qMul a b) = true := by
  rw [qOk_iff] at ha hb ⊢; exact Nat.mul_pos ha hb

lemma qOk_sq {a : QPair} (ha : qOk a = true) : qOk (qSq a) = true := qOk_mul ha ha

lemma qOk_min {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    qOk (qMin a b) = true := by
  unfold qMin; cases qLe a b <;> simp [bsel, ha, hb]

lemma qOk_max {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    qOk (qMax a b) = true := by
  unfold qMax; cases qLe a b <;> simp [bsel, ha, hb]

lemma ratReal_add {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    ratReal (qAdd a b) = ratReal a + ratReal b := by
  have hda := (qOk_pos_cast ha).ne'; have hdb := (qOk_pos_cast hb).ne'
  unfold ratReal qAdd; simp only [Int.ofNat_eq_natCast, Nat.mul_eq]; push_cast; field_simp [hda, hdb]

lemma ratReal_sub {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    ratReal (qSub a b) = ratReal a - ratReal b := by
  have hda := (qOk_pos_cast ha).ne'; have hdb := (qOk_pos_cast hb).ne'
  unfold ratReal qSub; simp only [Int.ofNat_eq_natCast, Nat.mul_eq]; push_cast; field_simp [hda, hdb]

lemma ratReal_mul (a b : QPair) : ratReal (qMul a b) = ratReal a * ratReal b := by
  unfold ratReal qMul; simp only [Nat.mul_eq]; push_cast; ring

lemma ratReal_sq (a : QPair) : ratReal (qSq a) = ratReal a ^ 2 := by
  unfold qSq; rw [ratReal_mul]; ring

lemma ratReal_neg (a : QPair) : ratReal (qNeg a) = -ratReal a := by
  unfold ratReal qNeg; push_cast; ring

lemma ratReal_min {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    ratReal (qMin a b) = min (ratReal a) (ratReal b) := by
  unfold qMin
  cases h : qLe a b
  · rw [bsel_false]; exact (min_eq_right (qLe_false_gt ha hb h).le).symm
  · rw [bsel_true]; exact (min_eq_left (qLe_sound h).2.2).symm

lemma ratReal_max {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    ratReal (qMax a b) = max (ratReal a) (ratReal b) := by
  unfold qMax
  cases h : qLe a b
  · rw [bsel_false]; exact (max_eq_left (qLe_false_gt ha hb h).le).symm
  · rw [bsel_true]; exact (max_eq_right (qLe_sound h).2.2).symm

lemma ratReal_div_pos {a b : QPair} (ha : qOk a = true) (hb : qPos b = true) :
    qOk (qDiv a b) = true ∧ ratReal (qDiv a b) = ratReal a / ratReal b := by
  obtain ⟨hbok, hbp⟩ := qPos_sound hb
  have hda : (0 : ℝ) < (a.2 : ℝ) := qOk_pos_cast ha
  have hdb : (0 : ℝ) < (b.2 : ℝ) := qOk_pos_cast hbok
  have hb1 : 0 < b.1 := by
    have : (0 : ℝ) < (b.1 : ℝ) := (div_pos_iff_of_pos_right hdb).mp hbp
    exact_mod_cast this
  have hnat : 0 < b.1.natAbs := Int.natAbs_pos.mpr (by omega)
  have habsZ : (b.1.natAbs : ℤ) = b.1 := Int.natAbs_of_nonneg (by omega)
  have habs : ((b.1.natAbs : ℕ) : ℝ) = (b.1 : ℝ) := by
    have : ((b.1.natAbs : ℤ) : ℝ) = (b.1 : ℝ) := by rw [habsZ]
    simpa using this
  unfold qDiv
  rw [if_pos hb1]
  refine ⟨by rw [qOk_iff]; exact Nat.mul_pos ((qOk_iff a).mp ha) hnat, ?_⟩
  unfold ratReal; simp only [Int.ofNat_eq_natCast, Nat.mul_eq]; push_cast; rw [habs]
  have hb1r : (b.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : b.1 ≠ 0)
  field_simp [hda.ne', hdb.ne', hb1r]

lemma Bmem_qToB (q : QPair) : Bmem (qToB q) (ratReal q) := by
  unfold qToB
  cases h : qOk q
  · simp only [bsel]; exact Bmem_false _
  · simp only [bsel]; exact Bmem_ofRat q.1 q.2

lemma qToB_ok_iff (q : QPair) : (qToB q).ok = true ↔ qOk q = true := by
  unfold qToB
  cases h : qOk q <;> simp [bsel, B.ofRat_ok]

/-! ## 2. One-Sided Ball Predicates (`BUb` / `BLb`) & Constant Enclosures -/

/-- Upper-bound ball predicate: whenever `a.ok = true`, `y ≤ a.ubOf`. -/
def BUb (a : B) (y : ℝ) : Prop := a.ok = true → y ≤ a.ubOf

/-- Lower-bound ball predicate: whenever `a.ok = true`, `a.lbOf ≤ y`. -/
def BLb (a : B) (y : ℝ) : Prop := a.ok = true → a.lbOf ≤ y

lemma B_lbOf_le_ubOf (a : B) : a.lbOf ≤ a.ubOf := by
  unfold B.lbOf B.ubOf B.rad
  have : (0 : ℝ) ≤ (a.R : ℝ) / 2 ^ 96 := by positivity
  linarith

lemma Bin_lbOf (a : B) : Bin a a.lbOf := (Bin_iff_Icc a a.lbOf).mpr ⟨le_rfl, B_lbOf_le_ubOf a⟩
lemma Bin_ubOf (a : B) : Bin a a.ubOf := (Bin_iff_Icc a a.ubOf).mpr ⟨B_lbOf_le_ubOf a, le_rfl⟩
lemma Bmem_lbOf (a : B) : Bmem a a.lbOf := Bmem_of_Bin (Bin_lbOf a)
lemma Bmem_ubOf (a : B) : Bmem a a.ubOf := Bmem_of_Bin (Bin_ubOf a)

lemma Bmem_half {a : B} {x : ℝ} (h : Bmem a x) : Bmem (B.scalePow2 a (-1)) (x / 2) := by
  have h1 := Bmem_scalePow2 h (-1)
  have heq : x * (2 : ℝ) ^ (-1 : ℤ) = x / 2 := by norm_num; ring
  rwa [heq] at h1

lemma Bmem_double {a : B} {x : ℝ} (h : Bmem a x) : Bmem (B.scalePow2 a 1) (2 * x) := by
  have h1 := Bmem_scalePow2 h 1
  have heq : x * (2 : ℝ) ^ (1 : ℤ) = 2 * x := by norm_num; ring
  rwa [heq] at h1

lemma Bmem_natCast (n : ℕ) : Bmem (B.ofInt (Int.ofNat n)) (n : ℝ) := by
  simpa using Bmem_ofInt (Int.ofNat n)

lemma BUb_of_Bmem {a : B} {y : ℝ} (h : Bmem a y) : BUb a y :=
  fun hok => ((Bin_iff_Icc a y).mp (h hok)).2

lemma BLb_of_Bmem {a : B} {y : ℝ} (h : Bmem a y) : BLb a y :=
  fun hok => ((Bin_iff_Icc a y).mp (h hok)).1

lemma BUb_mono {a : B} {x y : ℝ} (hxy : x ≤ y) (h : BUb a y) : BUb a x :=
  fun hok => hxy.trans (h hok)

lemma BLb_mono {a : B} {x y : ℝ} (hxy : x ≤ y) (h : BLb a x) : BLb a y :=
  fun hok => (h hok).trans hxy

lemma BUb_badB (y : ℝ) : BUb badB y := fun h => by cases h
lemma BLb_badB (y : ℝ) : BLb badB y := fun h => by cases h

lemma BUb_upperBall {a : B} {y : ℝ} (h : BUb a y) : BUb a.upperBall y := by
  intro hok
  rw [(B.upperBall_spec a).2.2]
  exact h hok

lemma BLb_lowerBall {a : B} {y : ℝ} (h : BLb a y) : BLb a.lowerBall y := by
  intro hok
  rw [(B.lowerBall_spec a).2.1]
  exact h hok

lemma BUb_bsel {c : Bool} {a b : B} {y : ℝ}
    (ht : c = true → BUb a y) (hf : c = false → BUb b y) : BUb (bsel c a b) y := by
  cases c <;> simp only [bsel]
  · exact hf rfl
  · exact ht rfl

lemma BLb_bsel {c : Bool} {a b : B} {y : ℝ}
    (ht : c = true → BLb a y) (hf : c = false → BLb b y) : BLb (bsel c a b) y := by
  cases c <;> simp only [bsel]
  · exact hf rfl
  · exact ht rfl

lemma B_le_ok {a b : B} (h : B.le a b = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp (band_eq_true_iff.mp h).1

lemma B_lt_ok {a b : B} (h : B.lt a b = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp (band_eq_true_iff.mp h).1

lemma B_pos_ok {a : B} (h : B.pos a = true) : a.ok = true ∧ 0 < a.lbOf :=
  ⟨(band_eq_true_iff.mp h).1, B.pos_sound h (Bmem_lbOf a)⟩

lemma B_nonneg_ok {a : B} (h : B.nonneg a = true) : a.ok = true ∧ 0 ≤ a.lbOf :=
  ⟨(band_eq_true_iff.mp h).1, B.nonneg_sound h (Bmem_lbOf a)⟩

lemma B_negPred_ok {a : B} (h : B.negPred a = true) : a.ok = true ∧ a.ubOf < 0 :=
  ⟨(B_lt_ok h).1, B.negPred_sound h (Bmem_ubOf a)⟩

lemma B_nonpos_ok {a : B} (h : B.nonpos a = true) : a.ok = true ∧ a.ubOf ≤ 0 :=
  ⟨(B_le_ok h).1, B.nonpos_sound h (Bmem_ubOf a)⟩

lemma B_le_ub_lb {a b : B} {x y : ℝ} (h : B.le a b = true)
    (hx : BUb a x) (hy : BLb b y) : x ≤ y := by
  obtain ⟨ha, hb⟩ := B_le_ok h
  exact (hx ha).trans ((B.le_sound h (Bmem_ubOf a) (Bmem_lbOf b)).trans (hy hb))

lemma B_lt_ub_lb {a b : B} {x y : ℝ} (h : B.lt a b = true)
    (hx : BUb a x) (hy : BLb b y) : x < y := by
  obtain ⟨ha, hb⟩ := B_lt_ok h
  exact (hx ha).trans_lt ((B.lt_sound h (Bmem_ubOf a) (Bmem_lbOf b)).trans_le (hy hb))

lemma B_add_ok_parts {a b : B} (h : (B.add a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

lemma B_sub_ok_parts {a b : B} (h : (B.sub a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

private lemma bsel_ok_const (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by cases c <;> simp [bsel, hx, hy]

private lemma fromNonnegBounds_ok' (lo hi : ℕ) (k : Bool) :
    (B.fromNonnegBounds lo hi k).ok = k := by
  unfold B.fromNonnegBounds; exact rfl

lemma B_mul_ok_parts {a b : B} (h : (B.mul a b).ok = true) : a.ok = true ∧ b.ok = true := by
  have hmk : ∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k := fun _ _ _ => rfl
  have h1 : ∀ k, (B.mulR a b k).ok = k := fun k => by
    unfold B.mulR; exact hmk _ _ k
  have h2 : ∀ k, (B.mulNonnegR a b k).ok = k := fun k => by
    unfold B.mulNonnegR
    exact bsel_ok_const _ _ _ k (hmk _ _ k) (fromNonnegBounds_ok' _ _ k)
  unfold B.mul at h
  rw [bsel_ok_const _ _ _ (band a.ok b.ok) (h2 _) (h1 _)] at h
  exact band_eq_true_iff.mp h

lemma B_div_ok_parts {a b : B} (h : (B.div a b).ok = true) : a.ok = true ∧ b.ok = true := by
  have ⟨h1, h2⟩ := B_mul_ok_parts h
  exact ⟨h1, (band_eq_true_iff.mp h2).1⟩

lemma B_max_ok_parts {a b : B} (h : (B.max a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

lemma B_min_ok_parts {a b : B} (h : (B.min a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

lemma B_inv_pos_of_ok {a : B} (h : (B.inv a).ok = true) {x : ℝ} (hx : Bmem a x) : x ≠ 0 := by
  unfold B.inv at h
  obtain ⟨ha, hv⟩ := band_eq_true_iff.mp h
  exact ne_zero_of_invV hv (hx ha)

lemma BUb_add {a b : B} {x y : ℝ} (ha : BUb a x) (hb : BUb b y) : BUb (B.add a b) (x + y) := by
  intro hok
  obtain ⟨hao, hbo⟩ := B_add_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.add a b) (a.ubOf + b.ubOf)).mp (Bmem_add (Bmem_ubOf a) (Bmem_ubOf b) hok)).2
  linarith [ha hao, hb hbo]

lemma BLb_add {a b : B} {x y : ℝ} (ha : BLb a x) (hb : BLb b y) : BLb (B.add a b) (x + y) := by
  intro hok
  obtain ⟨hao, hbo⟩ := B_add_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.add a b) (a.lbOf + b.lbOf)).mp (Bmem_add (Bmem_lbOf a) (Bmem_lbOf b) hok)).1
  linarith [ha hao, hb hbo]

lemma BUb_sub {a b : B} {x y : ℝ} (ha : BUb a x) (hb : BLb b y) : BUb (B.sub a b) (x - y) := by
  intro hok
  obtain ⟨hao, hbo⟩ := B_sub_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.sub a b) (a.ubOf - b.lbOf)).mp (Bmem_sub (Bmem_ubOf a) (Bmem_lbOf b) hok)).2
  linarith [ha hao, hb hbo]

lemma BLb_sub {a b : B} {x y : ℝ} (ha : BLb a x) (hb : BUb b y) : BLb (B.sub a b) (x - y) := by
  intro hok
  obtain ⟨hao, hbo⟩ := B_sub_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.sub a b) (a.lbOf - b.ubOf)).mp (Bmem_sub (Bmem_lbOf a) (Bmem_ubOf b) hok)).1
  linarith [ha hao, hb hbo]

lemma BUb_mul_nonneg {a b : B} {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (ha : BUb a x) (hb : BUb b y) : BUb (B.mul a b) (x * y) := by
  intro hok
  obtain ⟨hao, hbo⟩ := B_mul_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.mul a b) (a.ubOf * b.ubOf)).mp (Bmem_mul (Bmem_ubOf a) (Bmem_ubOf b) hok)).2
  exact (mul_le_mul (ha hao) (hb hbo) hy0 (hx0.trans (ha hao))).trans h1

lemma BUb_div_pos {a b : B} {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 < y)
    (ha : BUb a x) (hb : BLb b y) (hbl : 0 < b.lbOf) : BUb (B.div a b) (x / y) := by
  intro hok
  obtain ⟨hao, hbo⟩ := B_div_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.div a b) (a.ubOf / b.lbOf)).mp (Bmem_div (Bmem_ubOf a) (Bmem_lbOf b) hok)).2
  have hdiv : x / y ≤ a.ubOf / b.lbOf := by
    calc x / y ≤ a.ubOf / y := div_le_div_of_nonneg_right (ha hao) hy0.le
      _ ≤ a.ubOf / b.lbOf := div_le_div_of_nonneg_left (hx0.trans (ha hao)) hbl (hb hbo)
  exact hdiv.trans h1

lemma BUb_bestUb {a b : B} {y : ℝ} (ha : BUb a y) (hb : BUb b y) : BUb (bestUb a b) y := by
  unfold bestUb
  cases haok : a.ok
  · rw [bsel_false]; exact BUb_upperBall hb
  · rw [bsel_true]
    cases hbok : b.ok
    · rw [bsel_false]; exact BUb_upperBall ha
    · rw [bsel_true]
      cases Nat.blt (Nat.add a.M a.R) (Nat.add b.M b.R)
      · exact BUb_upperBall hb
      · exact BUb_upperBall ha

lemma BUb_maxUb {a b : B} {x y : ℝ} (ha : BUb a x) (hb : BUb b y) :
    BUb (maxUb a b) (max x y) := by
  intro hok
  unfold maxUb at hok ⊢
  obtain ⟨hao, hbo⟩ := B_max_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.max a b) (max a.ubOf b.ubOf)).mp
    (Bmem_max (Bmem_ubOf a) (Bmem_ubOf b) hok)).2
  rw [(B.upperBall_spec (B.max a b)).2.2]
  exact (max_le_max (ha hao) (hb hbo)).trans h1

lemma BUb_posPartB {a : B} {y : ℝ} (ha : BUb a y) : BUb (posPartB a) (max y 0) := by
  intro hok
  unfold posPartB at hok ⊢
  obtain ⟨hao, _⟩ := B_max_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.max a B.zero) (max a.ubOf 0)).mp
    (Bmem_max (Bmem_ubOf a) Bmem_zero hok)).2
  exact (max_le_max (ha hao) le_rfl).trans h1

lemma Bmem_posPartB {a : B} {x : ℝ} (h : Bmem a x) : Bmem (posPartB a) (max x 0) :=
  Bmem_max h Bmem_zero

lemma posPartB_ubOf_nonneg (a : B) (hok : (posPartB a).ok = true) : 0 ≤ (posPartB a).ubOf := by
  have h1 := ((Bin_iff_Icc (B.max a B.zero) (max a.ubOf 0)).mp
    (Bmem_max (Bmem_ubOf a) Bmem_zero hok)).2
  exact (le_max_right _ _).trans h1

lemma Bmem_twoOverPiB : Bmem twoOverPiB (2 / Real.pi) :=
  Bmem_div Bmem_two Bmem_piBall

lemma Bmem_sqrt2PiB : Bmem sqrt2PiB (Real.sqrt (2 * Real.pi)) := by
  unfold sqrt2PiB
  have h := Bmem_mul Bmem_sqrt2Ball Bmem_sqrtPiBall
  rwa [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h

lemma Bmem_invSqrt2PiB : Bmem invSqrt2PiB (1 / Real.sqrt (2 * Real.pi)) := by
  unfold invSqrt2PiB
  simpa [one_div] using Bmem_inv Bmem_sqrt2PiB

lemma Bmem_sqrtPiDiv2B : Bmem sqrtPiDiv2B (Real.sqrt (Real.pi / 2)) := by
  unfold sqrtPiDiv2B
  have h := Bmem_div Bmem_sqrtPiBall Bmem_sqrt2Ball
  rwa [← Real.sqrt_div Real.pi_pos.le] at h

lemma Bmem_piSqB : Bmem piSqB (Real.pi ^ 2) := Bmem_sq Bmem_piBall
lemma Bmem_twoPiSqB : Bmem twoPiSqB (2 * Real.pi ^ 2) := Bmem_double Bmem_piSqB

lemma Bmem_piCubeB : Bmem piCubeB (Real.pi ^ 3) := by
  unfold piCubeB
  have h := Bmem_mul Bmem_piSqB Bmem_piBall
  rwa [show Real.pi ^ 2 * Real.pi = Real.pi ^ 3 by ring] at h

lemma Bmem_inv12B : Bmem inv12B (1 / 12 : ℝ) := by
  have h := Bmem_ofRat 1 12
  rw [show ((1 : ℤ) : ℝ) / ((12 : ℕ) : ℝ) = (1 / 12 : ℝ) by norm_num] at h
  exact h

lemma Bmem_inv45B : Bmem inv45B (1 / 45 : ℝ) := by
  have h := Bmem_ofRat 1 45
  rw [show ((1 : ℤ) : ℝ) / ((45 : ℕ) : ℝ) = (1 / 45 : ℝ) by norm_num] at h
  exact h

lemma Bmem_inv15B : Bmem inv15B (1 / 15 : ℝ) := by
  have h := Bmem_ofRat 1 15
  rw [show ((1 : ℤ) : ℝ) / ((15 : ℕ) : ℝ) = (1 / 15 : ℝ) by norm_num] at h
  exact h

lemma Bmem_c4BodyB : Bmem c4BodyB (43 / 10000 : ℝ) := by
  have h := Bmem_ofRat 43 10000
  rw [show ((43 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) = (43 / 10000 : ℝ) by norm_num] at h
  exact h

lemma Bmem_c4Body15B : Bmem c4Body15B (15 * 43 / 10000 : ℝ) := by
  have h := Bmem_ofRat 645 10000
  rw [show ((645 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) = (15 * 43 / 10000 : ℝ) by norm_num] at h
  exact h

/-- Constant upper bound `C_max = 1/12 + (π/2)²/45 + (43/10000) (π/2)⁴`. -/
noncomputable def cMaxBodyReal : ℝ :=
  1 / 12 + (Real.pi / 2) ^ 2 / 45 + (43 / 10000 : ℝ) * (Real.pi / 2) ^ 4

lemma cMaxBodyReal_pos : 0 < cMaxBodyReal := by
  unfold cMaxBodyReal; positivity

lemma Bmem_cMaxBodyB : Bmem cMaxBodyB cMaxBodyReal := by
  unfold cMaxBodyB cMaxBodyReal
  rw [B.withStrict_eq]
  have hh2 := Bmem_sq Bmem_halfPiBall
  have h4 : Bmem (B.sq (B.sq B.halfPiBall)) ((Real.pi / 2) ^ 4) := by
    have := Bmem_sq hh2
    rwa [show ((Real.pi / 2) ^ 2) ^ 2 = (Real.pi / 2) ^ 4 by ring] at this
  have h2 := Bmem_mul hh2 Bmem_inv45B
  rw [show (Real.pi / 2) ^ 2 * (1 / 45 : ℝ) = (Real.pi / 2) ^ 2 / 45 by ring] at h2
  have h3 := Bmem_mul Bmem_c4BodyB h4
  have hadd := Bmem_add Bmem_inv12B (Bmem_add h2 h3)
  simpa [add_assoc] using hadd

lemma Bmem_q15_4B : Bmem q15_4B (15 / 4 : ℝ) := by
  have h := Bmem_ofRat 15 4
  rw [show ((15 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = (15 / 4 : ℝ) by norm_num] at h; exact h
lemma Bmem_q5_2B : Bmem q5_2B (5 / 2 : ℝ) := by
  have h := Bmem_ofRat 5 2
  rw [show ((5 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = (5 / 2 : ℝ) by norm_num] at h; exact h
lemma Bmem_q3_5B : Bmem q3_5B (3 / 5 : ℝ) := by
  have h := Bmem_ofRat 3 5
  rw [show ((3 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) = (3 / 5 : ℝ) by norm_num] at h; exact h
lemma Bmem_q3_4B : Bmem q3_4B (3 / 4 : ℝ) := by
  have h := Bmem_ofRat 3 4
  rw [show ((3 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = (3 / 4 : ℝ) by norm_num] at h; exact h

/-! ## 3. Gaussian Tail `I_exp(T, α)` Soundness -/

lemma I_exp_nonneg {T α : ℝ} (_hT : 0 < T) : 0 ≤ I_exp T α := by
  unfold I_exp
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  exact div_nonneg (Real.exp_pos _).le (sq_nonneg t)

lemma I_exp_antitone_left {T₁ T₂ α : ℝ} (hT₁ : 0 < T₁) (h12 : T₁ ≤ T₂) (hα : 0 < α) :
    I_exp T₂ α ≤ I_exp T₁ α := by
  unfold I_exp
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_set (integrableOn_exp_div_sq hT₁ hα)
    (Filter.Eventually.of_forall fun t => div_nonneg (Real.exp_pos _).le (sq_nonneg t))
    (Filter.Eventually.of_forall (Ioi_subset_Ioi h12))

lemma I_exp_antitone_right {T α₁ α₂ : ℝ} (hT : 0 < T) (hα₁ : 0 < α₁) (h12 : α₁ ≤ α₂) :
    I_exp T α₂ ≤ I_exp T α₁ := by
  unfold I_exp
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hα₂ : 0 < α₂ := hα₁.trans_le h12
  refine setIntegral_mono_on (integrableOn_exp_div_sq hT hα₂) (integrableOn_exp_div_sq hT hα₁)
    measurableSet_Ioi fun t _ => ?_
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg t)
  nlinarith [sq_nonneg t]

lemma I_exp_le_asym {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    I_exp T α ≤ (2 / Real.pi) * (Real.exp (-(α * T ^ 2) / 2) / (α * T ^ 3)) := by
  unfold I_exp
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htail_int : IntegrableOn (fun t : ℝ => (1 / T ^ 3) * (t * Real.exp (-(α * t ^ 2) / 2)))
      (Ioi T) volume := by
    have h1 : Integrable (fun t : ℝ => t * Real.exp (-(α * t ^ 2) / 2)) :=
      (integrable_pow_mul_exp_neg_mul_sq 1 (b := α / 2) (by positivity)).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; rw [pow_one]; congr 2; ring)
    exact (h1.const_mul (1 / T ^ 3)).integrableOn
  have hmono : ∫ t in Ioi T, Real.exp (-(α * t ^ 2) / 2) / t ^ 2 ≤
      ∫ t in Ioi T, (1 / T ^ 3) * (t * Real.exp (-(α * t ^ 2) / 2)) := by
    refine setIntegral_mono_on (integrableOn_exp_div_sq hT hα) htail_int measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hT.trans ht
    have hcube : T ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hT.le ht.le 3
    calc Real.exp (-(α * t ^ 2) / 2) / t ^ 2
        = t * Real.exp (-(α * t ^ 2) / 2) / t ^ 3 := by field_simp [ht0.ne']
      _ ≤ t * Real.exp (-(α * t ^ 2) / 2) / T ^ 3 :=
          div_le_div_of_nonneg_left (mul_nonneg ht0.le (Real.exp_pos _).le) (pow_pos hT 3) hcube
      _ = (1 / T ^ 3) * (t * Real.exp (-(α * t ^ 2) / 2)) := by ring
  have hval : ∫ t in Ioi T, t * Real.exp (-(α * t ^ 2) / 2) =
      Real.exp (-(α * T ^ 2) / 2) / α := by
    let F : ℝ → ℝ := fun t => -Real.exp (-(α * t ^ 2) / 2) / α
    have hF' : ∀ t ∈ Ici T, HasDerivAt F (t * Real.exp (-(α * t ^ 2) / 2)) t := by
      intro t _
      have harg : HasDerivAt (fun x : ℝ => -(α * x ^ 2) / 2) (-(α * t)) t := by
        have := ((hasDerivAt_pow 2 t).const_mul α).neg.div_const 2
        exact this.congr_deriv (by simp; ring)
      exact (((Real.hasDerivAt_exp _).comp t harg).neg.div_const α).congr_deriv
        (by field_simp [hα.ne'])
    have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have harg : Filter.Tendsto (fun t : ℝ => -(α * t ^ 2) / 2) Filter.atTop Filter.atBot := by
        have hsq : Filter.Tendsto (fun t : ℝ => t ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        have hm := Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < α / 2 by positivity) hsq
        have hneg := Filter.tendsto_neg_atTop_atBot.comp hm
        exact hneg.congr fun t => by dsimp only [Function.comp_apply]; ring
      have hexp := Real.tendsto_exp_atBot.comp harg
      simpa [F] using (hexp.neg.div_const α)
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' hF'
      (((integrable_pow_mul_exp_neg_mul_sq 1 (b := α / 2) (by positivity)).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; rw [pow_one]; congr 2; ring)).integrableOn)
      htend
    have h1' : ∫ x in Ioi T, x * Real.exp (-(α * x ^ 2) / 2) = 0 - F T := h1
    rw [h1']; dsimp only [F]; ring
  rw [integral_const_mul, hval] at hmono
  calc ∫ t in Ioi T, Real.exp (-(α * t ^ 2) / 2) / t ^ 2
      ≤ (1 / T ^ 3) * (Real.exp (-(α * T ^ 2) / 2) / α) := hmono
    _ = Real.exp (-(α * T ^ 2) / 2) / (α * T ^ 3) := by ring

theorem Bmem_iExpExactB {tB aB : B} {T α : ℝ} (hT : Bmem tB T) (hα : Bmem aB α) :
    Bmem (iExpExactB tB aB) (I_exp T α) := by
  unfold iExpExactB
  cases hcond : band (B.pos tB) (B.pos aB) <;> simp only [bsel]
  · exact Bmem_false _
  · obtain ⟨hpt, hpa⟩ := band_eq_true_iff.mp hcond
    have hTpos : 0 < T := B.pos_sound hpt hT
    have hαpos : 0 < α := B.pos_sound hpa hα
    rw [I_exp_eq hTpos hαpos]
    simp only [B.withStrict_eq]
    have hhalf := Bmem_half hα
    have hsa := Bmem_sqrt hhalf
    have hsT := Bmem_mul hsa hT
    have hsq := Bmem_neg (Bmem_sq hsT)
    have hsq_eq : -((Real.sqrt (α / 2) * T) ^ 2) = -(α * T ^ 2) / 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α / 2)]; ring
    rw [hsq_eq] at hsq
    have hE := Bmem_exp hsq
    have hpi := Bmem_sqrt (Bmem_mul Bmem_piBall hhalf)
    have hpi_eq : Real.pi * (α / 2) = Real.pi * α / 2 := by ring
    rw [hpi_eq] at hpi
    exact Bmem_mul Bmem_twoOverPiB
      (Bmem_sub (Bmem_div hE hT) (Bmem_mul hpi (Bmem_erfc hsT)))

theorem BUb_iExpAsymUb {tB aB : B} {T α : ℝ} (hT : Bmem tB T) (hα : Bmem aB α) :
    BUb (iExpAsymUb tB aB) (I_exp T α) := by
  unfold iExpAsymUb
  cases hcond : band (B.pos tB) (B.pos aB) <;> simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨hpt, hpa⟩ := band_eq_true_iff.mp hcond
    have hTpos : 0 < T := B.pos_sound hpt hT
    have hαpos : 0 < α := B.pos_sound hpa hα
    simp only [B.withStrict_eq]
    have hmul : Bmem (B.scalePow2 (B.mul aB (B.sq tB)) (-1)) (α * T ^ 2 / 2) :=
      Bmem_half (Bmem_mul hα (Bmem_sq hT))
    have hneg : Bmem (B.neg (B.scalePow2 (B.mul aB (B.sq tB)) (-1))) (-(α * T ^ 2) / 2) := by
      have h := Bmem_neg hmul; rwa [show -(α * T ^ 2 / 2) = -(α * T ^ 2) / 2 by ring] at h
    have he := Bmem_exp hneg
    have hval := Bmem_mul Bmem_twoOverPiB (Bmem_div he (Bmem_mul hα (Bmem_powNat hT 3)))
    exact BUb_mono (I_exp_le_asym hTpos hαpos) (BUb_of_Bmem hval)

/-- Outward soundness of `iExpUb`: `tB ≤ T` (`BLb`) and `aB ≤ α` (`BLb`) suffices! -/
theorem BUb_iExpUb_lb {tB aB : B} {T α : ℝ} (hT : BLb tB T) (hα : BLb aB α) :
    BUb (iExpUb tB aB) (I_exp T α) := by
  unfold iExpUb
  cases hcond : band (B.pos tB) (B.pos aB) <;> simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨hpt, hpa⟩ := band_eq_true_iff.mp hcond
    obtain ⟨htok, htpos⟩ := B_pos_ok hpt
    obtain ⟨haok, hapos⟩ := B_pos_ok hpa
    simp only [B.withStrict_eq]
    have h1 := Bmem_iExpExactB (Bmem_lowerBall_lbOf tB) (Bmem_lowerBall_lbOf aB)
    have h2 := BUb_iExpAsymUb (Bmem_lowerBall_lbOf tB) (Bmem_lowerBall_lbOf aB)
    have hbest : BUb (bestUb (iExpExactB tB.lowerBall aB.lowerBall) (iExpAsymUb tB.lowerBall aB.lowerBall))
        (I_exp tB.lbOf aB.lbOf) :=
      BUb_bestUb (BUb_of_Bmem h1) h2
    have hmono : I_exp T α ≤ I_exp tB.lbOf aB.lbOf :=
      (I_exp_antitone_left htpos (hT htok) (hapos.trans_le (hα haok))).trans
        (I_exp_antitone_right htpos hapos (hα haok))
    have hle_max : I_exp T α ≤ max (I_exp tB.lbOf aB.lbOf) 0 := hmono.trans (le_max_left _ _)
    exact BUb_mono hle_max (BUb_posPartB hbest)

theorem BUb_iExpUb {tB aB : B} {T α : ℝ} (hT : Bmem tB T) (hα : Bmem aB α) :
    BUb (iExpUb tB aB) (I_exp T α) :=
  BUb_iExpUb_lb (BLb_of_Bmem hT) (BLb_of_Bmem hα)

lemma I_exp_sub_le_rect {ta tb α : ℝ} (hta : 0 < ta) (hab : ta ≤ tb) (hα : 0 < α) :
    I_exp ta α - I_exp tb α ≤ (2 / Real.pi) * ((tb - ta) * Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2) := by
  have htb : 0 < tb := hta.trans_le hab
  have hdiff : (∫ t in Ioi ta, Real.exp (-(α * t ^ 2) / 2) / t ^ 2) -
      (∫ t in Ioi tb, Real.exp (-(α * t ^ 2) / 2) / t ^ 2) =
      ∫ t in Ioc ta tb, Real.exp (-(α * t ^ 2) / 2) / t ^ 2 := by
    have hunion : Ioc ta tb ∪ Ioi tb = Ioi ta := Set.Ioc_union_Ioi_eq_Ioi hab
    have hdisj : Disjoint (Ioc ta tb) (Ioi tb) := Set.Ioc_disjoint_Ioi_same
    have hint := integrableOn_exp_div_sq hta hα
    have hsum := setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set (hunion ▸ Set.subset_union_left))
      (hint.mono_set (hunion ▸ Set.subset_union_right))
    rw [hunion] at hsum
    linarith [hsum]
  unfold I_exp
  calc (2 / Real.pi) * (∫ t in Ioi ta, Real.exp (-(α * t ^ 2) / 2) / t ^ 2) -
        (2 / Real.pi) * (∫ t in Ioi tb, Real.exp (-(α * t ^ 2) / 2) / t ^ 2)
      = (2 / Real.pi) * ((∫ t in Ioi ta, Real.exp (-(α * t ^ 2) / 2) / t ^ 2) -
          (∫ t in Ioi tb, Real.exp (-(α * t ^ 2) / 2) / t ^ 2)) := by ring
    _ = (2 / Real.pi) * ∫ t in Ioc ta tb, Real.exp (-(α * t ^ 2) / 2) / t ^ 2 := by rw [hdiff]
    _ ≤ (2 / Real.pi) * ((tb - ta) * Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hconst : IntegrableOn (fun _ : ℝ => Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2)
            (Ioc ta tb) volume :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hle : ∫ t in Ioc ta tb, Real.exp (-(α * t ^ 2) / 2) / t ^ 2 ≤
            ∫ _ in Ioc ta tb, Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2 := by
          refine setIntegral_mono_on ((integrableOn_exp_div_sq hta hα).mono_set Ioc_subset_Ioi_self)
            hconst measurableSet_Ioc fun t ht => ?_
          have h1 : Real.exp (-(α * t ^ 2) / 2) ≤ Real.exp (-(α * ta ^ 2) / 2) := by
            apply Real.exp_le_exp.mpr
            have hsq : ta ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hta.le ht.1.le 2
            nlinarith [hα, hsq]
          calc Real.exp (-(α * t ^ 2) / 2) / t ^ 2
              ≤ Real.exp (-(α * ta ^ 2) / 2) / t ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg t)
            _ ≤ Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2 :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos hta)
                  (pow_le_pow_left₀ hta.le ht.1.le 2)
        have hconst_val : ∫ _ in Ioc ta tb, Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2 =
            (tb - ta) * (Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
        rw [hconst_val] at hle
        exact hle.trans_eq (by ring)

theorem BUb_iExpDiffUb {taB tbB aB : B} {ta tb α : ℝ}
    (hta : Bmem taB ta) (htb : Bmem tbB tb) (hα : Bmem aB α) :
    BUb (iExpDiffUb taB tbB aB) (I_exp ta α - I_exp tb α) := by
  unfold iExpDiffUb
  cases hcond : band (band (B.pos taB) (B.le taB tbB)) (B.pos aB) <;> simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨h12, hpa⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hpta, hle⟩ := band_eq_true_iff.mp h12
    have hta_pos : 0 < ta := B.pos_sound hpta hta
    have hab : ta ≤ tb := B.le_sound hle hta htb
    have htb_pos : 0 < tb := hta_pos.trans_le hab
    have hα_pos : 0 < α := B.pos_sound hpa hα
    simp only [B.withStrict_eq]
    have hd1 : BUb (B.sub (iExpExactB taB aB) (iExpExactB tbB aB)) (I_exp ta α - I_exp tb α) :=
      BUb_of_Bmem (Bmem_sub (Bmem_iExpExactB hta hα) (Bmem_iExpExactB htb hα))
    have hd2 : BUb (iExpUb taB aB) (I_exp ta α - I_exp tb α) :=
      BUb_mono (by linarith [I_exp_nonneg (α := α) htb_pos]) (BUb_iExpUb hta hα)
    have hExp : Bmem (B.exp (B.neg (B.scalePow2 (B.mul aB (B.sq taB)) (-1))))
        (Real.exp (-(α * ta ^ 2) / 2)) := by
      have h := Bmem_neg (Bmem_half (Bmem_mul hα (Bmem_sq hta)))
      rw [show -(α * ta ^ 2 / 2) = -(α * ta ^ 2) / 2 by ring] at h
      exact Bmem_exp h
    have hRect := Bmem_mul Bmem_twoOverPiB
      (Bmem_div (Bmem_mul (Bmem_sub htb hta) hExp) (Bmem_sq hta))
    have hd3 : BUb _ (I_exp ta α - I_exp tb α) :=
      BUb_mono (I_exp_sub_le_rect hta_pos hab hα_pos) (BUb_of_Bmem hRect)
    exact BUb_mono (le_max_left _ _) (BUb_posPartB (BUb_bestUb (BUb_bestUb hd1 hd2) hd3))

/-! ## 4. Truncated Gaussian Moments `M₁, M₂, M₃, R₁` & Body Integral `I_body(u; s) / u⁴` -/

lemma M_body_mono_u {u₁ u₂ s : ℝ} (hu₁ : 0 ≤ u₁) (h12 : u₁ ≤ u₂) :
    M_body u₁ s ≤ M_body u₂ s := by
  unfold M_body a0
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hα : 0 < 1 + s ^ 2 := by positivity
  have hu2 : u₁ ^ 2 ≤ u₂ ^ 2 := pow_le_pow_left₀ hu₁ h12 2
  have hu4 : u₁ ^ 4 ≤ u₂ ^ 4 := pow_le_pow_left₀ hu₁ h12 4
  have h1 : u₁ ^ 2 / (15 * (1 + s ^ 2)) ≤ u₂ ^ 2 / (15 * (1 + s ^ 2)) :=
    div_le_div_of_nonneg_right hu2 (by positivity)
  have h2 : (15 * 43 / 10000 : ℝ) * u₁ ^ 4 / (1 + s ^ 2) ^ 2 ≤
      (15 * 43 / 10000 : ℝ) * u₂ ^ 4 / (1 + s ^ 2) ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu4 (by norm_num)) (by positivity)
  linarith

lemma M_body_antitone_s {u s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h12 : s₁ ≤ s₂) :
    M_body u s₂ ≤ M_body u s₁ := by
  unfold M_body a0
  have ha1 : 0 < 1 + s₁ ^ 2 := by positivity
  have ha12 : 1 + s₁ ^ 2 ≤ 1 + s₂ ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 + s₁ ^ 2) ≤ Real.sqrt (1 + s₂ ^ 2) := Real.sqrt_le_sqrt ha12
  have hpref : Real.sqrt (2 / Real.pi) / Real.sqrt (1 + s₂ ^ 2) ^ 3 ≤
      Real.sqrt (2 / Real.pi) / Real.sqrt (1 + s₁ ^ 2) ^ 3 :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (pow_pos (Real.sqrt_pos.mpr ha1) 3)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 3)
  have hfac : 1 / 12 + u ^ 2 / (15 * (1 + s₂ ^ 2)) + (15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s₂ ^ 2) ^ 2 ≤
      1 / 12 + u ^ 2 / (15 * (1 + s₁ ^ 2)) + (15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s₁ ^ 2) ^ 2 := by
    have h1 : u ^ 2 / (15 * (1 + s₂ ^ 2)) ≤ u ^ 2 / (15 * (1 + s₁ ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
    have h2 : (15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s₂ ^ 2) ^ 2 ≤
        (15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s₁ ^ 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha1)
        (pow_le_pow_left₀ ha1.le ha12 2)
    linarith
  exact mul_le_mul hpref hfac (by positivity) (by positivity)

theorem Bmem_mBodyClosedB {uB sB : B} {u s : ℝ} (hu : Bmem uB u) (hs : Bmem sB s) :
    Bmem (mBodyClosedB uB sB) (M_body u s) := by
  unfold mBodyClosedB
  cases hcond : band (B.nonneg uB) (B.nonneg sB)
  · rw [bsel_false]; exact Bmem_false _
  · rw [bsel_true, B.withStrict_eq, B.withStrict_eq, B.withStrict_eq]
    have hsig2 := Bmem_add Bmem_one (Bmem_sq hs)
    have hsig := Bmem_sqrt hsig2
    have hu2 := Bmem_sq hu
    have hu4 : Bmem (B.sq (B.sq uB)) (u ^ 4) := by
      have h := Bmem_sq hu2
      rwa [show (u ^ 2) ^ 2 = u ^ 4 by ring] at h
    have hden : Bmem (B.mul (B.add B.one (B.sq sB)) (B.sqrt (B.add B.one (B.sq sB))))
        (Real.sqrt (1 + s ^ 2) ^ 3) := by
      have h := Bmem_mul hsig2 hsig
      have heq : (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) = Real.sqrt (1 + s ^ 2) ^ 3 := by
        rw [show Real.sqrt (1 + s ^ 2) ^ 3 = Real.sqrt (1 + s ^ 2) ^ 2 * Real.sqrt (1 + s ^ 2) by ring,
          Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2)]
      rwa [heq] at h
    have h15 : Bmem (B.ofInt 15) (15 : ℝ) := by
      have h := Bmem_ofInt 15
      rwa [show ((15 : ℤ) : ℝ) = (15 : ℝ) by norm_num] at h
    have hp1 := Bmem_div hu2 (Bmem_mul h15 hsig2)
    have hp2 : Bmem (B.mul c4Body15B (B.div (B.sq (B.sq uB)) (B.sq (B.add B.one (B.sq sB)))))
        ((15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s ^ 2) ^ 2) := by
      have h := Bmem_mul Bmem_c4Body15B (Bmem_div hu4 (Bmem_sq hsig2))
      rwa [mul_div_assoc'] at h
    have hpref := Bmem_div Bmem_sqrt2DivPiBall hden
    have hsum := Bmem_add Bmem_inv12B (Bmem_add hp1 hp2)
    have hres := Bmem_mul hpref hsum
    have hval : (Real.sqrt (2 / Real.pi) / Real.sqrt (1 + s ^ 2) ^ 3) *
        (1 / 12 + (u ^ 2 / (15 * (1 + s ^ 2)) + (15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s ^ 2) ^ 2)) =
        M_body u s := by
      unfold M_body a0; ring
    rwa [hval] at hres

private lemma integral_Ioc_pow_step {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (k : ℕ) :
    ∫ t in Ioc 0 T, t ^ (k + 2) * Real.exp (-(α * t ^ 2) / 2) =
      ((k + 1 : ℝ) * (∫ t in Ioc 0 T, t ^ k * Real.exp (-(α * t ^ 2) / 2)) -
        T ^ (k + 1) * Real.exp (-(α * T ^ 2) / 2)) / α := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x ^ (k + 1) * Real.exp (-(α * x ^ 2) / 2))
      ((k + 1 : ℝ) * t ^ k * Real.exp (-(α * t ^ 2) / 2) -
        α * (t ^ (k + 2) * Real.exp (-(α * t ^ 2) / 2))) t := by
    intro t
    have h1 := hasDerivAt_pow (k + 1) t
    have harg : HasDerivAt (fun x : ℝ => -(α * x ^ 2) / 2) (-(α * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul α).neg.div_const 2
      exact this.congr_deriv (by simp; ring)
    have h2 := (Real.hasDerivAt_exp _).comp t harg
    refine (h1.mul h2).congr_deriv ?_
    have hpow : t ^ (k + 2) = t ^ (k + 1) * t := by rw [pow_succ]
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    rw [hpow]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (Continuous.intervalIntegrable (by fun_prop) 0 T)
  have h0 : (0 : ℝ) ^ (k + 1) * Real.exp (-(α * 0 ^ 2) / 2) = 0 := by simp
  rw [h0, sub_zero] at hftc
  have hsplit : ∫ t in (0 : ℝ)..T, ((k + 1 : ℝ) * t ^ k * Real.exp (-(α * t ^ 2) / 2) -
      α * (t ^ (k + 2) * Real.exp (-(α * t ^ 2) / 2))) =
      (k + 1 : ℝ) * (∫ t in Ioc 0 T, t ^ k * Real.exp (-(α * t ^ 2) / 2)) -
        α * (∫ t in Ioc 0 T, t ^ (k + 2) * Real.exp (-(α * t ^ 2) / 2)) := by
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 T)
      (Continuous.intervalIntegrable (by fun_prop) 0 T)]
    have ha : (fun t : ℝ => (k + 1 : ℝ) * t ^ k * Real.exp (-(α * t ^ 2) / 2)) =
        fun t => (k + 1 : ℝ) * (t ^ k * Real.exp (-(α * t ^ 2) / 2)) := funext fun t => by ring
    rw [ha, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  rw [hsplit] at hftc
  rw [eq_div_iff hα.ne']
  linarith

lemma integral_Ioi_sq_mul_exp_from {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    ∫ t in Ioi T, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) =
      (Real.sqrt (Real.pi / (2 * α)) * erfcReal (Real.sqrt (α / 2) * T) +
        T * Real.exp (-(α * T ^ 2) / 2)) / α := by
  have h12 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) (Ioi 0) volume :=
    ((integrable_pow_mul_exp_neg_mul_sq 2 (b := α / 2) (by positivity)).congr
      (Filter.Eventually.of_forall fun t => by dsimp only; congr 1; congr 1; ring)).integrableOn
  have hsum : (Set.Ioc (0 : ℝ) T ∪ Set.Ioi T) = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hT
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi_same
  have hsplit : ∫ t in Ioi 0, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) =
      (∫ t in Ioc 0 T, t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) +
      (∫ t in Ioi T, t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) := by
    have h := setIntegral_union hdisj measurableSet_Ioi
      (h12.mono_set (hsum ▸ Set.subset_union_left))
      (h12.mono_set (hsum ▸ Set.subset_union_right))
    simpa only [hsum] using h
  have hfull := integral_Ioi_sq_mul_exp_neg_sq hα
  have hhead := integral_Ioc_sq_mul_exp_neg_sq hα hT
  have hM0 : M1_antideriv α 0 = 0 := by
    unfold M1_antideriv erfReal; simp [erfIntReal_zero]
  rw [hM0, sub_zero] at hhead
  unfold M1_antideriv at hhead
  rw [erfReal_eq_one_sub_erfcReal] at hhead
  have : ∫ t in Ioi T, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) =
      Real.sqrt (Real.pi / (2 * α)) / α -
        (1 / α) * (Real.sqrt (Real.pi / (2 * α)) * (1 - erfcReal (Real.sqrt (α / 2) * T)) -
          T * Real.exp (-(α * T ^ 2) / 2)) := by linarith
  rw [this]; field_simp [hα.ne']; ring

lemma M1_eq_tail_zero {α T : ℝ} :
    M1_antideriv α T =
      (Real.sqrt (Real.pi / (2 * α)) * erfReal (Real.sqrt (α / 2) * T) -
        T * Real.exp (-(α * T ^ 2) / 2)) / α := by
  unfold M1_antideriv; ring

lemma I_body_antitone_s {u s₁ s₂ : ℝ} (hu : u ≠ 0) (hs₁ : 0 ≤ s₁) (h12 : s₁ ≤ s₂) :
    I_body u s₂ ≤ I_body u s₁ := by
  unfold I_body
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : ∀ t ∈ Ioc 0 (Real.pi / (2 * |u|)),
      Real.exp (-((1 + s₂ ^ 2) * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) ≤
      Real.exp (-((1 + s₁ ^ 2) * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) := by
    intro t ht
    have hut : |u * t| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos ht.1]
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u|)).mp ht.2]
    have hnn : 0 ≤ (1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2 := by
      have hcos := (cos_le_exp_neg_sq_div_two hut).2
      have hprod : Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤ 1 := by
        calc Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)
            ≤ Real.exp (u ^ 2 * t ^ 2 / 2) * Real.exp (-((u * t) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp [show u ^ 2 * t ^ 2 / 2 + -((u * t) ^ 2) / 2 = 0 by ring]
      exact div_nonneg (by linarith) (sq_nonneg t)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hnn
    have hs_sq : s₁ ^ 2 ≤ s₂ ^ 2 := pow_le_pow_left₀ hs₁ h12 2
    nlinarith [sq_nonneg t]
  have hint_fn : ∀ s : ℝ, IntegrableOn (fun t : ℝ => Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
      ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2))
      (Ioc 0 (Real.pi / (2 * |u|))) volume := fun s => by
    have hT : 0 < Real.pi / (2 * |u|) := div_pos Real.pi_pos (by positivity)
    have hdom : IntegrableOn (fun t : ℝ => u ^ 4 * (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6))
        (Ioc 0 (Real.pi / (2 * |u|))) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    · exact ((Continuous.continuousOn (by fun_prop)).mul
        ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
          fun t ht => (sq_pos_of_pos ht.1).ne')).aestronglyMeasurable measurableSet_Ioc
    · have hut : |u * t| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos ht.1]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u|)).mp ht.2]
      have hpoly := body_poly_bound hut
      have hcos := (cos_le_exp_neg_sq_div_two hut).2
      have hnn : 0 ≤ 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) := by
        have : Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le).trans_eq (by
            rw [← Real.exp_add]; simp [show u ^ 2 * t ^ 2 / 2 + -((u * t) ^ 2) / 2 = 0 by ring])
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hnn (sq_nonneg t)))]
      have he1 : Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s, sq_nonneg t])
      calc Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2)
          ≤ 1 * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) :=
            mul_le_mul_of_nonneg_right he1 (div_nonneg hnn (sq_nonneg t))
        _ ≤ u ^ 4 * (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) := by
            rw [one_mul, div_le_iff₀ (sq_pos_of_pos ht.1)]
            have hp : 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤
                (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 := by
              simpa [mul_pow] using hpoly
            linarith [show (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 =
              u ^ 4 * (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) * t ^ 2 by ring]
  exact setIntegral_mono_on (hint_fn s₂) (hint_fn s₁) measurableSet_Ioc hle

private lemma I_body_panel_real {u uLo uHi s : ℝ} (hu : 0 < u) (hlo : uLo ≤ u) (hhi : u ≤ uHi)
    (_hs : 0 ≤ s) :
    let α := 1 + s ^ 2
    let tHi := Real.pi / (2 * uHi)
    let eHi := Real.exp (-(α * tHi ^ 2) / 2)
    let pref := Real.sqrt (Real.pi / (2 * α))
    let m0 := pref * erfReal (Real.sqrt (α / 2) * tHi)
    let m1 := (m0 - tHi * eHi) / α
    let m2 := (3 * m1 - tHi ^ 3 * eHi) / α
    let m3 := (5 * m2 - tHi ^ 5 * eHi) / α
    let r1Hi := (pref * erfcReal (Real.sqrt (α / 2) * tHi) + tHi * eHi) / α
    let r1Lo := if 0 < uLo then
        let tLo := Real.pi / (2 * uLo)
        (pref * erfcReal (Real.sqrt (α / 2) * tLo) + tLo * Real.exp (-(α * tLo ^ 2) / 2)) / α
      else 0
    I_body u s / u ^ 4 ≤ (2 / Real.pi) *
      (1 / 12 * m1 + uHi ^ 2 * (1 / 45) * m2 + (43 / 10000 : ℝ) * uHi ^ 4 * m3 +
        cMaxBodyReal * max (r1Hi - r1Lo) 0) := by
  intro α tHi eHi pref m0 m1 m2 m3 r1Hi r1Lo
  have huHi : 0 < uHi := hu.trans_le hhi
  have hα : 0 < α := by positivity
  have htHi_pos : 0 < tHi := div_pos Real.pi_pos (by positivity)
  set Tu := Real.pi / (2 * u)
  have htHi_le_Tu : tHi ≤ Tu :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hm1_eq : m1 = ∫ t in Ioc 0 tHi, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) := by
    rw [integral_Ioc_sq_mul_exp_neg_sq hα htHi_pos.le]
    have h0 : M1_antideriv α 0 = 0 := by unfold M1_antideriv erfReal; simp [erfIntReal_zero]
    rw [h0, sub_zero, M1_eq_tail_zero]
  have hm2_eq : m2 = ∫ t in Ioc 0 tHi, t ^ 4 * Real.exp (-(α * t ^ 2) / 2) := by
    have hs := integral_Ioc_pow_step hα htHi_pos.le 2
    rw [← hm1_eq] at hs
    simpa [m2, show (2 : ℝ) + 1 = 3 by norm_num] using hs.symm
  have hm3_eq : m3 = ∫ t in Ioc 0 tHi, t ^ 6 * Real.exp (-(α * t ^ 2) / 2) := by
    have hs := integral_Ioc_pow_step hα htHi_pos.le 4
    rw [← hm2_eq] at hs
    simpa [m3, show (4 : ℝ) + 1 = 5 by norm_num] using hs.symm
  have hr1Hi_eq : r1Hi = ∫ t in Ioi tHi, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) :=
    (integral_Ioi_sq_mul_exp_from hα htHi_pos.le).symm
  have htail_le : ∫ t in Ioc tHi Tu, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) ≤ max (r1Hi - r1Lo) 0 := by
    have hint_t2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) (Ioi tHi) volume :=
      ((integrable_pow_mul_exp_neg_mul_sq 2 (b := α / 2) (by positivity)).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; congr 2; ring)).integrableOn
    by_cases hup : 0 < uLo
    · have htLo_ge : Tu ≤ Real.pi / (2 * uLo) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      set Tlo := Real.pi / (2 * uLo)
      have hr1Lo_eq : r1Lo = ∫ t in Ioi Tlo, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) := by
        dsimp only [r1Lo]; rw [if_pos hup]
        exact (integral_Ioi_sq_mul_exp_from hα (div_pos Real.pi_pos (by positivity)).le).symm
      have hdisj : Disjoint (Ioc tHi Tlo) (Ioi Tlo) := Set.Ioc_disjoint_Ioi_same
      have hunion : Ioc tHi Tlo ∪ Ioi Tlo = Ioi tHi := Set.Ioc_union_Ioi_eq_Ioi (htHi_le_Tu.trans htLo_ge)
      have hdiff : r1Hi - r1Lo = ∫ t in Ioc tHi Tlo, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) := by
        have h := setIntegral_union hdisj measurableSet_Ioi
          (hint_t2.mono_set (hunion ▸ Set.subset_union_left))
          (hint_t2.mono_set (hunion ▸ Set.subset_union_right))
        rw [hunion] at h; linarith [hr1Hi_eq, hr1Lo_eq, h]
      refine le_trans ?_ (le_max_left _ _)
      rw [hdiff]
      exact setIntegral_mono_set (hint_t2.mono_set (hunion ▸ Set.subset_union_left))
        (Filter.Eventually.of_forall fun t => by positivity)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_right htLo_ge))
    · have hr1Lo_eq : r1Lo = 0 := by dsimp only [r1Lo]; exact if_neg hup
      refine le_trans ?_ (le_max_left _ _)
      rw [hr1Lo_eq, sub_zero, hr1Hi_eq]
      exact setIntegral_mono_set hint_t2 (Filter.Eventually.of_forall fun t => by positivity)
        (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  -- Split `I_body u s / u^4` into `(0, tHi]` and `(tHi, Tu]`:
  let fn : ℝ → ℝ := fun t => Real.exp (-(α * t ^ 2) / 2) *
    ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) / u ^ 4
  have hfn_int : IntegrableOn fn (Ioc 0 Tu) volume := by
    have hdom : IntegrableOn (fun t : ℝ => cMaxBodyReal * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)))
        (Ioc 0 Tu) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    · exact (((Continuous.continuousOn (by fun_prop)).mul
        ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
          fun t ht => (sq_pos_of_pos ht.1).ne')).div_const _).aestronglyMeasurable measurableSet_Ioc
    · have hut : |u * t| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos hu, abs_of_pos ht.1]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * u)).mp ht.2]
      have hcos := (cos_le_exp_neg_sq_div_two hut).2
      have hnn : 0 ≤ 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) := by
        have : Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le).trans_eq (by
            rw [← Real.exp_add]; simp [show u ^ 2 * t ^ 2 / 2 + -((u * t) ^ 2) / 2 = 0 by ring])
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hnn (sq_nonneg t))) (by positivity))]
      have hpoly := body_poly_bound hut
      have hut2 : (u * t) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
        rw [← sq_abs (u * t)]; exact pow_le_pow_left₀ (abs_nonneg _) hut 2
      have hq : (1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) ≤
          cMaxBodyReal * (u * t) ^ 4 := by
        have hp : 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤
            (u * t) ^ 4 * (1 / 12 + (u * t) ^ 2 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 4) := by
          have hp0 := hpoly
          rw [show (u * t) ^ 2 / 2 = u ^ 2 * t ^ 2 / 2 by ring] at hp0
          linarith [hp0, show (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 =
            (u * t) ^ 4 * (1 / 12 + (u * t) ^ 2 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 4) by ring]
        have hf : 1 / 12 + (u * t) ^ 2 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 4 ≤ cMaxBodyReal := by
          unfold cMaxBodyReal
          have h4 : (u * t) ^ 4 ≤ (Real.pi / 2) ^ 4 := by
            rw [show (u * t) ^ 4 = ((u * t) ^ 2) ^ 2 by ring, show (Real.pi / 2) ^ 4 = ((Real.pi / 2) ^ 2) ^ 2 by ring]
            exact pow_le_pow_left₀ (sq_nonneg _) hut2 2
          linarith
        exact hp.trans (by nlinarith [show 0 ≤ (u * t) ^ 4 by positivity])
      have hmul : fn t ≤ cMaxBodyReal * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) := by
        dsimp only [fn]
        rw [div_le_iff₀ (by positivity : 0 < u ^ 4)]
        calc Real.exp (-(α * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2)
            ≤ Real.exp (-(α * t ^ 2) / 2) * ((cMaxBodyReal * (u * t) ^ 4) / t ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq (sq_nonneg t)) (Real.exp_pos _).le
          _ = cMaxBodyReal * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) * u ^ 4 := by
              field_simp [ht.1.ne']
      exact hmul
  have hpart : I_body u s / u ^ 4 = (2 / Real.pi) * ((∫ t in Ioc 0 tHi, fn t) + (∫ t in Ioc tHi Tu, fn t)) := by
    unfold I_body
    rw [abs_of_pos hu, mul_div_assoc, ← integral_div]
    congr 1
    have hdisj : Disjoint (Ioc 0 tHi) (Ioc tHi Tu) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
    have h := setIntegral_union hdisj measurableSet_Ioc
      (hfn_int.mono_set (Ioc_subset_Ioc_right htHi_le_Tu))
      (hfn_int.mono_set (Ioc_subset_Ioc_left htHi_pos.le))
    rw [Set.Ioc_union_Ioc_eq_Ioc htHi_pos.le htHi_le_Tu] at h
    exact h
  rw [hpart]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hhead : ∫ t in Ioc 0 tHi, fn t ≤
      1 / 12 * m1 + uHi ^ 2 * (1 / 45) * m2 + (43 / 10000 : ℝ) * uHi ^ 4 * m3 := by
    rw [hm1_eq, hm2_eq, hm3_eq]
    have hi1 : IntegrableOn (fun t : ℝ => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)))
        (Ioc 0 tHi) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun t : ℝ => (uHi ^ 2 * (1 / 45)) * (t ^ 4 * Real.exp (-(α * t ^ 2) / 2)))
        (Ioc 0 tHi) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi3 : IntegrableOn (fun t : ℝ => ((43 / 10000 : ℝ) * uHi ^ 4) * (t ^ 6 * Real.exp (-(α * t ^ 2) / 2)))
        (Ioc 0 tHi) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi12 : IntegrableOn (fun t : ℝ =>
        (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) +
        (uHi ^ 2 * (1 / 45)) * (t ^ 4 * Real.exp (-(α * t ^ 2) / 2))) (Ioc 0 tHi) volume :=
      (hi1.add hi2).congr_fun (fun _ _ => rfl) measurableSet_Ioc
    have hsum : 1 / 12 * (∫ t in Ioc 0 tHi, t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) +
        uHi ^ 2 * (1 / 45) * (∫ t in Ioc 0 tHi, t ^ 4 * Real.exp (-(α * t ^ 2) / 2)) +
        (43 / 10000 : ℝ) * uHi ^ 4 * (∫ t in Ioc 0 tHi, t ^ 6 * Real.exp (-(α * t ^ 2) / 2)) =
        ∫ t in Ioc 0 tHi,
          ((1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) +
           (uHi ^ 2 * (1 / 45)) * (t ^ 4 * Real.exp (-(α * t ^ 2) / 2)) +
           ((43 / 10000 : ℝ) * uHi ^ 4) * (t ^ 6 * Real.exp (-(α * t ^ 2) / 2))) := by
      rw [integral_add hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hsum]
    refine setIntegral_mono_on (hfn_int.mono_set (Ioc_subset_Ioc_right htHi_le_Tu))
      (hi12.add hi3) measurableSet_Ioc fun t ht => ?_
    have hut : |u * t| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hu, abs_of_pos ht.1]
      exact (mul_le_mul_of_nonneg_right hhi ht.1.le).trans
        (by linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * uHi)).mp ht.2])
    have hp := body_poly_bound hut
    have h1 : (1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / (t ^ 2 * u ^ 4) ≤
        t ^ 2 / 12 + uHi ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * uHi ^ 4 * t ^ 6 := by
      have htu4 : 0 < t ^ 2 * u ^ 4 := mul_pos (sq_pos_of_pos ht.1) (pow_pos hu 4)
      rw [div_le_iff₀ htu4]
      have hp' : 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤
          (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 := by
        simpa [mul_pow] using hp
      have hu2 : u ^ 2 ≤ uHi ^ 2 := pow_le_pow_left₀ hu.le hhi 2
      have hu4 : u ^ 4 ≤ uHi ^ 4 := pow_le_pow_left₀ hu.le hhi 4
      calc 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)
          ≤ (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 := hp'
        _ = (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) * (t ^ 2 * u ^ 4) := by ring
        _ ≤ (t ^ 2 / 12 + uHi ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * uHi ^ 4 * t ^ 6) * (t ^ 2 * u ^ 4) :=
            mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg ht.1.le 4, pow_nonneg ht.1.le 6]) (by positivity)
    calc fn t = Real.exp (-(α * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / (t ^ 2 * u ^ 4)) := by
          dsimp only [fn]; ring
      _ ≤ Real.exp (-(α * t ^ 2) / 2) * (t ^ 2 / 12 + uHi ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * uHi ^ 4 * t ^ 6) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := by ring
  have htail : ∫ t in Ioc tHi Tu, fn t ≤ cMaxBodyReal * max (r1Hi - r1Lo) 0 := by
    have h1 : ∫ t in Ioc tHi Tu, fn t ≤ ∫ t in Ioc tHi Tu, cMaxBodyReal * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) := by
      refine setIntegral_mono_on (hfn_int.mono_set (Ioc_subset_Ioc_left htHi_pos.le))
        ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 < t := htHi_pos.trans ht.1
      have hut : |u * t| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos hu, abs_of_pos ht0]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * u)).mp ht.2]
      have hpoly := body_poly_bound hut
      have hut2 : (u * t) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
        rw [← sq_abs (u * t)]; exact pow_le_pow_left₀ (abs_nonneg _) hut 2
      have hq : 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤ cMaxBodyReal * (u * t) ^ 4 := by
        have hp' : 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤
            (u * t) ^ 4 * (1 / 12 + (u * t) ^ 2 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 4) := by
          have hp0 := hpoly
          rw [show (u * t) ^ 2 / 2 = u ^ 2 * t ^ 2 / 2 by ring] at hp0
          linarith [hp0, show (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 =
            (u * t) ^ 4 * (1 / 12 + (u * t) ^ 2 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 4) by ring]
        have hf : 1 / 12 + (u * t) ^ 2 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 4 ≤ cMaxBodyReal := by
          unfold cMaxBodyReal
          have h4 : (u * t) ^ 4 ≤ (Real.pi / 2) ^ 4 := by
            rw [show (u * t) ^ 4 = ((u * t) ^ 2) ^ 2 by ring, show (Real.pi / 2) ^ 4 = ((Real.pi / 2) ^ 2) ^ 2 by ring]
            exact pow_le_pow_left₀ (sq_nonneg _) hut2 2
          linarith
        exact hp'.trans (by nlinarith [show 0 ≤ (u * t) ^ 4 by positivity])
      dsimp only [fn]
      rw [div_le_iff₀ (by positivity : 0 < u ^ 4)]
      calc Real.exp (-(α * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2)
          ≤ Real.exp (-(α * t ^ 2) / 2) * ((cMaxBodyReal * (u * t) ^ 4) / t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq (sq_nonneg t)) (Real.exp_pos _).le
        _ = cMaxBodyReal * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) * u ^ 4 := by
            field_simp [ht0.ne']
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left htail_le cMaxBodyReal_pos.le)
  linarith

lemma I_body_div_pow_four_le_nonneg {u s : ℝ} (hu : u ≠ 0) (hs : 0 ≤ s) :
    I_body u s / u ^ 4 ≤ M_body u s := by
  rcases lt_or_eq_of_le hs with hsp | rfl
  · exact I_body_div_pow_four_le hu hsp
  · -- At `s = 0`, exact same proof with `α = 1 > 0`!
    have hu4 : 0 < u ^ 4 := by positivity
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2) / 2) *
        (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6)) (Ioi 0) volume := by
      have h2 : Integrable (fun t : ℝ => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(t ^ 2) / 2))) volume :=
        ((integrable_pow_mul_exp_neg_mul_sq 2 (b := (1 : ℝ) / 2) (by positivity)).congr
          (Filter.Eventually.of_forall fun t => by dsimp only; congr 1; congr 1; ring)).const_mul (1 / 12 : ℝ)
      have h4 : Integrable (fun t : ℝ => (u ^ 2 / 45) * (t ^ 4 * Real.exp (-(t ^ 2) / 2))) volume :=
        ((integrable_pow_mul_exp_neg_mul_sq 4 (b := (1 : ℝ) / 2) (by positivity)).congr
          (Filter.Eventually.of_forall fun t => by dsimp only; congr 1; congr 1; ring)).const_mul (u ^ 2 / 45)
      have h6 : Integrable (fun t : ℝ => ((43 / 10000 : ℝ) * u ^ 4) * (t ^ 6 * Real.exp (-(t ^ 2) / 2))) volume :=
        ((integrable_pow_mul_exp_neg_mul_sq 6 (b := (1 : ℝ) / 2) (by positivity)).congr
          (Filter.Eventually.of_forall fun t => by dsimp only; congr 1; congr 1; ring)).const_mul ((43 / 10000 : ℝ) * u ^ 4)
      exact ((h2.add h4).add h6).integrableOn.congr_fun
        (fun t _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
    have hstep : I_body u 0 / u ^ 4 ≤ (2 / Real.pi) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2) / 2) *
          (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) := by
      unfold I_body
      rw [mul_div_assoc, ← integral_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : ∫ t in Ioc 0 (Real.pi / (2 * |u|)),
          Real.exp (-((1 + (0 : ℝ) ^ 2) * t ^ 2) / 2) *
            ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) / u ^ 4 ≤
          ∫ t in Ioc 0 (Real.pi / (2 * |u|)), Real.exp (-(t ^ 2) / 2) *
            (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) := by
        refine setIntegral_mono_on ?_ (hdom.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
        · exact (hdom.mono_set Ioc_subset_Ioi_self).mono'
            ((((Continuous.continuousOn (by fun_prop)).mul
              ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
                fun t ht => (sq_pos_of_pos ht.1).ne')).div_const _).aestronglyMeasurable measurableSet_Ioc)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
              have hut : |u * t| ≤ Real.pi / 2 := by
                rw [abs_mul, abs_of_pos ht.1]
                linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u|)).mp ht.2]
              have hcos := (cos_le_exp_neg_sq_div_two hut).2
              have hnn : 0 ≤ 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) := by
                have : Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤ 1 :=
                  (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le).trans_eq (by
                    rw [← Real.exp_add]; simp [show u ^ 2 * t ^ 2 / 2 + -((u * t) ^ 2) / 2 = 0 by ring])
                linarith
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have hp := body_poly_bound hut
              have hbd : (1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2 / u ^ 4 ≤
                  t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6 := by
                rw [div_le_iff₀ hu4, div_le_iff₀ (sq_pos_of_pos ht.1)]
                have hp0 := hp; rw [show (u * t) ^ 2 / 2 = u ^ 2 * t ^ 2 / 2 by ring] at hp0
                linarith [hp0, show (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 =
                  (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) * u ^ 4 * t ^ 2 by ring]
              have hexp : Real.exp (-((1 + (0 : ℝ) ^ 2) * t ^ 2) / 2) = Real.exp (-(t ^ 2) / 2) := by
                congr 1; ring
              rw [hexp]
              calc Real.exp (-(t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) / u ^ 4
                  = Real.exp (-(t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2 / u ^ 4) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le)
        · have hut : |u * t| ≤ Real.pi / 2 := by
            rw [abs_mul, abs_of_pos ht.1]
            linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u|)).mp ht.2]
          have hp := body_poly_bound hut
          have hbd : (1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2 / u ^ 4 ≤
              t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6 := by
            rw [div_le_iff₀ hu4, div_le_iff₀ (sq_pos_of_pos ht.1)]
            have hp0 := hp; rw [show (u * t) ^ 2 / 2 = u ^ 2 * t ^ 2 / 2 by ring] at hp0
            linarith [hp0, show (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 =
              (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) * u ^ 4 * t ^ 2 by ring]
          have hexp : Real.exp (-((1 + (0 : ℝ) ^ 2) * t ^ 2) / 2) = Real.exp (-(t ^ 2) / 2) := by
            congr 1; ring
          rw [hexp]
          calc Real.exp (-(t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) / u ^ 4
              = Real.exp (-(t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2 / u ^ 4) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      exact h1.trans (setIntegral_mono_set hdom
        (Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (by positivity))
        (Filter.Eventually.of_forall Ioc_subset_Ioi_self))
    refine hstep.trans_eq ?_
    have hi2 : IntegrableOn (fun t : ℝ => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(1 * t ^ 2) / 2))) (Ioi 0) volume :=
      (((integrable_pow_mul_exp_neg_mul_sq 2 (b := (1 : ℝ) / 2) (by positivity)).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; congr 2; ring)).const_mul _).integrableOn
    have hi4 : IntegrableOn (fun t : ℝ => (u ^ 2 / 45) * (t ^ 4 * Real.exp (-(1 * t ^ 2) / 2))) (Ioi 0) volume :=
      (((integrable_pow_mul_exp_neg_mul_sq 4 (b := (1 : ℝ) / 2) (by positivity)).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; congr 2; ring)).const_mul _).integrableOn
    have hi6 : IntegrableOn (fun t : ℝ => ((43 / 10000 : ℝ) * u ^ 4) * (t ^ 6 * Real.exp (-(1 * t ^ 2) / 2))) (Ioi 0) volume :=
      (((integrable_pow_mul_exp_neg_mul_sq 6 (b := (1 : ℝ) / 2) (by positivity)).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; congr 2; ring)).const_mul _).integrableOn
    have hrew : (fun t : ℝ => Real.exp (-(t ^ 2) / 2) *
        (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6)) =
        fun t => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(1 * t ^ 2) / 2)) +
          (u ^ 2 / 45) * (t ^ 4 * Real.exp (-(1 * t ^ 2) / 2)) +
          ((43 / 10000 : ℝ) * u ^ 4) * (t ^ 6 * Real.exp (-(1 * t ^ 2) / 2)) :=
      funext fun t => by ring_nf
    have h24 : IntegrableOn (fun t : ℝ => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(1 * t ^ 2) / 2)) +
        (u ^ 2 / 45) * (t ^ 4 * Real.exp (-(1 * t ^ 2) / 2))) (Ioi 0) volume :=
      (hi2.add hi4).congr_fun (fun _ _ => rfl) measurableSet_Ioi
    rw [hrew, integral_add h24 hi6, integral_add hi2 hi4,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_Ioi_sq_mul_exp_neg_sq zero_lt_one,
      integral_Ioi_pow4_mul_exp_neg_sq zero_lt_one,
      integral_Ioi_pow6_mul_exp_neg_sq zero_lt_one]
    unfold M_body a0
    have hsq : (2 / Real.pi) * Real.sqrt (Real.pi / 2) = Real.sqrt (2 / Real.pi) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hs2, hsp]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt Real.pi_pos.le]; ring
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
      one_pow, div_one, mul_one]
    rw [← hsq]; ring

theorem BUb_iBodyPanelUb {uLoB uHiB sB : B} {u s : ℝ}
    (hu0 : 0 < u) (hlo : BLb uLoB u) (hhi : BUb uHiB u) (hs : BLb sB s) :
    BUb (iBodyPanelUb uLoB uHiB sB) (I_body u s / u ^ 4) := by
  unfold iBodyPanelUb
  cases hcond : band (band (B.nonneg uLoB) (B.pos uHiB)) (band (B.le uLoB uHiB) (B.nonneg sB)) <;>
    simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hnnLo, hposHi⟩ := band_eq_true_iff.mp h1
    obtain ⟨_, hnnS⟩ := band_eq_true_iff.mp h2
    obtain ⟨hLok, _⟩ := B_nonneg_ok hnnLo
    obtain ⟨hHok, _⟩ := B_pos_ok hposHi
    obtain ⟨hSok, hSNN⟩ := B_nonneg_ok hnnS
    have huLo_le : uLoB.lbOf ≤ u := hlo hLok
    have huHi_ge : u ≤ uHiB.ubOf := hhi hHok
    have hs_ge : sB.lbOf ≤ s := hs hSok
    have hIb_s : I_body u s / u ^ 4 ≤ I_body u sB.lbOf / u ^ 4 :=
      div_le_div_of_nonneg_right (I_body_antitone_s hu0.ne' hSNN hs_ge) (by positivity)
    simp only [B.withStrict_eq]
    have hClosed : BUb (mBodyClosedB uHiB.upperBall sB.lowerBall) (I_body u s / u ^ 4) :=
      BUb_mono (hIb_s.trans ((I_body_div_pow_four_le_nonneg hu0.ne' hSNN).trans
        (M_body_mono_u hu0.le huHi_ge)))
        (BUb_of_Bmem (Bmem_mBodyClosedB (Bmem_upperBall_ubOf uHiB) (Bmem_lowerBall_lbOf sB)))
    -- Also prove `trunc` soundness via `I_body_panel_real`:
    have huHiB := Bmem_upperBall_ubOf uHiB
    have hsLoB := Bmem_lowerBall_lbOf sB
    set α : ℝ := 1 + sB.lbOf ^ 2
    set uHi : ℝ := uHiB.ubOf
    have hα_pos : 0 < α := by positivity
    have hαB : Bmem (B.add B.one (B.sq sB.lowerBall)) α := Bmem_add Bmem_one (Bmem_sq hsLoB)
    have hsHalfB : Bmem (B.sqrt (B.scalePow2 (B.add B.one (B.sq sB.lowerBall)) (-1))) (Real.sqrt (α / 2)) :=
      Bmem_sqrt (Bmem_half hαB)
    have hprefB : Bmem (B.sqrt (B.div B.piBall (B.scalePow2 (B.add B.one (B.sq sB.lowerBall)) 1)))
        (Real.sqrt (Real.pi / (2 * α))) :=
      Bmem_sqrt (Bmem_div Bmem_piBall (Bmem_double hαB))
    have htHiB : Bmem (B.div B.halfPiBall uHiB.upperBall) (Real.pi / (2 * uHi)) := by
      have h := Bmem_div Bmem_halfPiBall huHiB
      rwa [show Real.pi / 2 / uHi = Real.pi / (2 * uHi) by ring] at h
    set tHi := Real.pi / (2 * uHi)
    have hzHiB := Bmem_mul hsHalfB htHiB
    let heHiB := Bmem_exp (by
      have h := Bmem_neg (Bmem_sq hzHiB)
      rwa [show -((Real.sqrt (α / 2) * tHi) ^ 2) = -(α * tHi ^ 2) / 2 by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α / 2)]; ring] at h)
    have hm0B := Bmem_mul hprefB (Bmem_erf hzHiB)
    have hm1B := Bmem_div (Bmem_sub hm0B (Bmem_mul htHiB heHiB)) hαB
    have ht3B := Bmem_powNat htHiB 3
    have hm2B := Bmem_div (Bmem_sub (Bmem_mul Bmem_three hm1B) (Bmem_mul ht3B heHiB)) hαB
    let ht5B := show Bmem (B.mul (B.powNat (B.div B.halfPiBall uHiB.upperBall) 3)
        (B.sq (B.div B.halfPiBall uHiB.upperBall))) (tHi ^ 5) from by
      have h := Bmem_mul ht3B (Bmem_sq htHiB); rwa [show tHi ^ 3 * tHi ^ 2 = tHi ^ 5 by ring] at h
    have hm3B := Bmem_div (Bmem_sub (Bmem_mul Bmem_five hm2B) (Bmem_mul ht5B heHiB)) hαB
    have hr1HiB := Bmem_div (Bmem_add (Bmem_mul hprefB (Bmem_erfc hzHiB)) (Bmem_mul htHiB heHiB)) hαB
    let alphaB := B.add B.one (B.sq sB.lowerBall)
    let sHalfB := B.sqrt (B.scalePow2 alphaB (-1))
    let prefB := B.sqrt (B.div B.piBall (B.scalePow2 alphaB 1))
    have hr1Lo_bound : Bmem (bsel (B.pos uLoB)
        (B.div (B.add (B.mul prefB (B.erfc (B.mul sHalfB (B.div B.halfPiBall uLoB.lowerBall))))
          (B.mul (B.div B.halfPiBall uLoB.lowerBall)
            (B.exp (B.neg (B.sq (B.mul sHalfB (B.div B.halfPiBall uLoB.lowerBall))))))) alphaB)
        B.zero)
        (if B.pos uLoB = true then
          let tLo := Real.pi / (2 * uLoB.lbOf)
          (Real.sqrt (Real.pi / (2 * α)) * erfcReal (Real.sqrt (α / 2) * tLo) +
            tLo * Real.exp (-(α * tLo ^ 2) / 2)) / α else 0) := by
      cases hpos : B.pos uLoB
      · rw [bsel_false, if_neg (by decide)]; exact Bmem_zero
      · rw [bsel_true, if_pos rfl]
        have huLoB := Bmem_lowerBall_lbOf uLoB
        have htLoB : Bmem (B.div B.halfPiBall uLoB.lowerBall) (Real.pi / (2 * uLoB.lbOf)) := by
          have h := Bmem_div Bmem_halfPiBall huLoB
          rwa [show Real.pi / 2 / uLoB.lbOf = Real.pi / (2 * uLoB.lbOf) by ring] at h
        have hzLoB := Bmem_mul hsHalfB htLoB
        have heLoB := Bmem_exp (by
          have h := Bmem_neg (Bmem_sq hzLoB)
          rwa [show -((Real.sqrt (α / 2) * (Real.pi / (2 * uLoB.lbOf))) ^ 2) =
            -(α * (Real.pi / (2 * uLoB.lbOf)) ^ 2) / 2 by
            rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α / 2)]; ring] at h)
        exact Bmem_div (Bmem_add (Bmem_mul hprefB (Bmem_erfc hzLoB)) (Bmem_mul htLoB heLoB)) hαB
    refine BUb_bestUb ?_ hClosed
    refine BUb_mono (hIb_s.trans ?_) (BUb_of_Bmem (Bmem_mul Bmem_twoOverPiB
      (Bmem_add (Bmem_mul Bmem_inv12B hm1B)
        (Bmem_add (Bmem_mul (Bmem_mul (Bmem_sq huHiB) Bmem_inv45B) hm2B)
          (Bmem_add (Bmem_mul (Bmem_mul Bmem_c4BodyB (Bmem_sq (Bmem_sq huHiB))) hm3B)
            (Bmem_mul Bmem_cMaxBodyB (Bmem_posPartB (Bmem_sub hr1HiB hr1Lo_bound))))))))
    cases hpos : B.pos uLoB
    · have hbase := I_body_panel_real (uLo := 0) hu0 hu0.le huHi_ge hSNN
      dsimp only at hbase
      simp only [lt_self_iff_false, ↓reduceIte] at hbase
      refine hbase.trans_eq ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hu4 : uHi ^ 4 = (uHi ^ 2) ^ 2 := by ring
      rw [hu4]; ring
    · have hposLo : 0 < uLoB.lbOf := (B_pos_ok hpos).2
      have hbase := I_body_panel_real (uLo := uLoB.lbOf) hu0 huLo_le huHi_ge hSNN
      dsimp only at hbase
      simp only [hposLo, ↓reduceIte] at hbase
      refine hbase.trans_eq ?_
      simp only [↓reduceIte]
      have hu4 : uHi ^ 4 = (uHi ^ 2) ^ 2 := by ring
      rw [hu4]; ring

theorem BUb_iBodyUb5 {uHiB sB : B} {u s : ℝ}
    (hu0 : 0 < u) (hhi : BUb uHiB u) (hs : BLb sB s) :
    BUb (iBodyUb5 uHiB sB) (I_body u s / u ^ 4) := by
  unfold iBodyUb5
  cases hcond : band (B.pos uHiB) (B.nonneg sB) <;> simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨hpU, hnnS⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hHok, _⟩ := B_pos_ok hpU
    obtain ⟨hSok, hSNN⟩ := B_nonneg_ok hnnS
    simp only [B.withStrict_eq]
    have hClosed : BUb (mBodyClosedB uHiB.upperBall sB.lowerBall) (I_body u s / u ^ 4) := by
      have hIb_s : I_body u s / u ^ 4 ≤ I_body u sB.lbOf / u ^ 4 :=
        div_le_div_of_nonneg_right (I_body_antitone_s hu0.ne' hSNN (hs hSok)) (by positivity)
      exact BUb_mono (hIb_s.trans ((I_body_div_pow_four_le_nonneg hu0.ne' hSNN).trans
        (M_body_mono_u hu0.le (hhi hHok))))
        (BUb_of_Bmem (Bmem_mBodyClosedB (Bmem_upperBall_ubOf uHiB) (Bmem_lowerBall_lbOf sB)))
    set uHi := uHiB.upperBall
    set sLo := sB.lowerBall
    set c1 := (B.mul uHi (B.ofRat 7 20)).upperBall
    set c2 := (B.mul uHi (B.ofRat 11 20)).upperBall
    set c3 := (B.mul uHi (B.ofRat 18 25)).upperBall
    set c4 := (B.mul uHi (B.ofRat 43 50)).upperBall
    have h5 : BUb (maxUb (maxUb (maxUb (iBodyPanelUb B.zero c1 sLo) (iBodyPanelUb c1 c2 sLo))
        (maxUb (iBodyPanelUb c2 c3 sLo) (iBodyPanelUb c3 c4 sLo))) (iBodyPanelUb c4 uHi sLo))
        (I_body u s / u ^ 4) := by
      have hs' : BLb sLo s := BLb_lowerBall hs
      rcases le_or_gt u c1.ubOf with h0 | h0
      · exact BUb_mono (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
          (BUb_maxUb (BUb_maxUb (BUb_maxUb (BUb_iBodyPanelUb hu0 (fun _ => by rw [B.zero_exact.2.1]; exact hu0.le) (fun _ => h0) hs')
            (fun _ => le_rfl)) (fun _ => le_rfl)) (fun _ => le_rfl))
      · rcases le_or_gt u c2.ubOf with h1 | h1
        · have hc1 : c1.lbOf = c1.ubOf := by rw [(B.upperBall_spec _).2.1, (B.upperBall_spec _).2.2]
          exact BUb_mono (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
            (BUb_maxUb (BUb_maxUb (BUb_maxUb (fun _ => le_rfl)
              (BUb_iBodyPanelUb hu0 (fun _ => by rw [hc1]; exact h0.le) (fun _ => h1) hs'))
              (fun _ => le_rfl)) (fun _ => le_rfl))
        · rcases le_or_gt u c3.ubOf with h2 | h2
          · have hc2 : c2.lbOf = c2.ubOf := by rw [(B.upperBall_spec _).2.1, (B.upperBall_spec _).2.2]
            exact BUb_mono (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
              (BUb_maxUb (BUb_maxUb (fun _ => le_rfl) (BUb_maxUb
                (BUb_iBodyPanelUb hu0 (fun _ => by rw [hc2]; exact h1.le) (fun _ => h2) hs')
                (fun _ => le_rfl))) (fun _ => le_rfl))
          · rcases le_or_gt u c4.ubOf with h3 | h3
            · have hc3 : c3.lbOf = c3.ubOf := by rw [(B.upperBall_spec _).2.1, (B.upperBall_spec _).2.2]
              exact BUb_mono (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
                (BUb_maxUb (BUb_maxUb (fun _ => le_rfl) (BUb_maxUb (fun _ => le_rfl)
                  (BUb_iBodyPanelUb hu0 (fun _ => by rw [hc3]; exact h2.le) (fun _ => h3) hs')))
                  (fun _ => le_rfl))
            · have hc4 : c4.lbOf = c4.ubOf := by rw [(B.upperBall_spec _).2.1, (B.upperBall_spec _).2.2]
              exact BUb_mono (le_max_right _ _)
                (BUb_maxUb (fun _ => le_rfl)
                  (BUb_iBodyPanelUb hu0 (fun _ => by rw [hc4]; exact h3.le) (BUb_upperBall hhi) hs'))
    exact BUb_bestUb h5 hClosed

end YuQ9.Cert.FourierSound


