-- Prove2me | Definitions.hex_c8.hex_ab.Def_YuQ9_Cert_FourierEval
-- name    : YuQ9_Cert_FourierEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:29:13.942202+00:00
-- url     : https://prove2.me/theorems/c8ab7548-5e0e-5687-a6b7-e227ab5cc160
-- title:
--   YuQ9.Cert.FourierEval: verbatim lift of upstream YuQ9/Cert/FourierEval.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/FourierEval.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 80 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 563-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_e8.hex_b2.Def_YuQ9_Cert_FourierEvalCore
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


