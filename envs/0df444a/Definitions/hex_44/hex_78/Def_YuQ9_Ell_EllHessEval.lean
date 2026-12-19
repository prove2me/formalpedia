-- Prove2me | Definitions.hex_44.hex_78.Def_YuQ9_Ell_EllHessEval
-- name    : YuQ9_Ell_EllHessEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T18:14:22.435974+00:00
-- url     : https://prove2.me/theorems/4478a67d-c397-5a5d-b60e-ed53345b6e91
-- title:
--   Upstream lift: YuQ9.Ell.EllHessEval
-- statement:
--   Verbatim lift of the upstream file YuQ9.Ell.EllHessEval from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Pre-evaluated `ln(2) / 16 = B.scalePow2 B.ln2Ball (-4)` (verified equal by `decide +kernel`). -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Mathlib
import Definitions.hex_82.hex_26.Def_QStab_Cert_Pair_JetSound
import Definitions.hex_26.hex_ff.Def_QStab_Stage2_Cont_Cert_Checker
import Definitions.hex_37.hex_4e.Def_QStab_Stage2_Cont_Defs
import Definitions.hex_9d.hex_f6.Def_YuQ9_Base97_Equalities
import Definitions.hex_8e.hex_66.Def_YuQ9_Cert_Ball96Ext


/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Ell.EllHessEval`: Pure-Kernel 2D Global Hessian Checker for Elliptic-Cone Anchors

Pure Lean 4 core (`Init` + `YuHalf.Cert.Ball96` + `YuQ9.Cert.Ball96Ext` only — **ZERO Mathlib
imports**) for checking Lemma 6.2 (`EllGlobalHessPos`) of `refs/yu_q9_end_to_end_proof.tex`
under `decide +kernel`.

Includes `exp16`, a fast 16-entry `2^(j/16)` table + degree-8 Taylor exponential (~62-bit
precision, ~14× faster than `B.exp` in Lean 4.33.1's kernel by avoiding `withStrict`/`Nat.succ`
de-optimization and halving Horner length from 24 to 8).

Soundness against `YuQ9.Ell.EllGlobalHessPos` is proved in `YuQ9/Ell/EllHessSound.lean`.
-/

namespace YuQ9.Ell

open YuHalf.Cert

/-! ## 0. Fast 16-Entry Table Exponential `exp16` (~62-bit precision, pure `Init`) -/

/-- Pre-evaluated `ln(2) / 16 = B.scalePow2 B.ln2Ball (-4)` (verified equal by `decide +kernel`). -/
def ln2Div16Lit : B :=
  ⟨6277101735386680763835789423211098714694087161548480854841, 2, true⟩

theorem ln2Div16Lit_eq : ln2Div16Lit = B.scalePow2 B.ln2Ball (-4) := by
  decide +kernel

/-- Pre-evaluated `2^(j / 16) = B.exp (j * (ln 2 / 16))` for `j = 0..15`. -/
def pow2Frac16 : Nat → B
  | 0  => ⟨6277101735386680763835789423286894578616619782057578463232, 1, true⟩
  | 1  => ⟨6277101735386680763835789423290402309045900106432444020506, 8, true⟩
  | 2  => ⟨6277101735386680763835789423294065339969020406839164585232, 10, true⟩
  | 3  => ⟨6277101735386680763835789423297890547126255824299935773122, 13, true⟩
  | 4  => ⟨6277101735386680763835789423301885110672910468837145200176, 15, true⟩
  | 5  => ⟨6277101735386680763835789423306056528656922179681768324627, 18, true⟩
  | 6  => ⟨6277101735386680763835789423310412631093171826277907889859, 22, true⟩
  | 7  => ⟨6277101735386680763835789423314961594660915517096135315855, 25, true⟩
  | 8  => ⟨6277101735386680763835789423319711958051927724301498389349, 30, true⟩
  | 9  => ⟨6277101735386680763835789423324672637998164757787887943526, 58, true⟩
  | 10 => ⟨6277101735386680763835789423329852946009033524681609945483, 63, true⟩
  | 11 => ⟨6277101735386680763835789423335262605849682484332369479445, 67, true⟩
  | 12 => ⟨6277101735386680763835789423340911771793122654248560826216, 70, true⟩
  | 13 => ⟨6277101735386680763835789423346811047680439050288166414845, 75, true⟩
  | 14 => ⟨6277101735386680763835789423352971506824869781173171841881, 81, true⟩
  | 15 => ⟨6277101735386680763835789423359404712797114010252548380903, 87, true⟩
  | _  => ⟨0, 0, false⟩

theorem pow2Frac16_eq_fin : ∀ jf : Fin 16,
    pow2Frac16 jf.val = B.exp (B.mul (B.ofInt (Int.ofNat jf.val)) ln2Div16Lit) := by
  decide +kernel

/-- Exact `1 / 32`. -/
def inv32B : B := ⟨Nat.add B.cO (Nat.shiftRight B.cS 5), 0, true⟩

/-- Exact `-1 / 32`. -/
def negInv32B : B := ⟨Nat.sub B.cO (Nat.shiftRight B.cS 5), 0, true⟩

/-- Untrusted integer hint `m ≈ round(16 * a.mid / ln 2)` clamped to `[-1600, 1600]`. -/
def expHint16 (a : B) : Int :=
  let mPos := Nat.sub a.M B.cO
  let mNeg := Nat.sub B.cO a.M
  let invLn2_32x16 : Nat := 99141248305
  let half64 : Nat := Nat.shiftLeft 1 63
  if Nat.beq mNeg 0 then
    Int.ofNat (B.natMin
      (Nat.shiftRight (Nat.add (Nat.mul (Nat.shiftRight mPos 64) invLn2_32x16) half64) 64) 1600)
  else
    Int.negOfNat (B.natMin
      (Nat.shiftRight (Nat.add (Nat.mul (Nat.shiftRight mNeg 64) invLn2_32x16) half64) 64) 1600)

/-- Plain Horner loop for `∑_{j=0}^{k} r^j / j!` (keeps GMP `nat_lit` fast path). -/
def expHornerPlain (r : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc => expHornerPlain r k (B.add B.one (B.mul (B.mul r (B.invNatB k)) acc))

/-- Certified point/narrow-ball exponential `Real.exp x` via `x = q * ln 2 + rem * (ln 2 / 16) + r`,
`|r| ≤ 1/32`, degree-8 Taylor (`|err| ≤ 2^34 / 2^96 ≈ 2.2 × 10⁻¹⁹`). -/
def expPt16 (p : B) : B :=
  if B.le p B.neg67 then
    B.fromNonnegBounds 0 1 p.ok
  else
    let m := expHint16 p
    let q := Int.ediv m 16
    let rem := Int.toNat (Int.emod m 16)
    let r := B.sub p (B.mul (B.ofInt m) ln2Div16Lit)
    let okDom := band (B.le negInv32B r) (B.le r inv32B)
    let poly := expHornerPlain r 8 B.one
    let polyPad : B := ⟨poly.M, Nat.add poly.R (Nat.shiftLeft 1 34), band okDom poly.ok⟩
    B.scalePow2 (B.mul (pow2Frac16 rem) polyPad) q

/-- Fast monotone endpoint enclosure of `Real.exp x` for arbitrary balls `a ⊆ (-∞, 69]`. -/
def exp16 (a : B) : B :=
  if Nat.beq a.R 0 then expPt16 a
  else B.hull (expPt16 a.lowerBall) (expPt16 a.upperBall)

/-! ## 1. Exact Rational Pairs and Elliptic-Cone Anchor Specifications -/

/-- Exact rational `num / den` (`den > 0`). -/
abbrev QPair := Int × Nat

/-- Convert an exact rational pair `(n, d)` to a 96-bit enclosing ball. -/
def qToB (q : QPair) : B :=
  B.ofRat q.1 q.2

/-- Strict positivity of an exact rational pair (`d > 0 ∧ n > 0`). -/
def qPos (q : QPair) : Bool :=
  match q with
  | (n, d) => decide (0 < d) && decide (0 < n)

/-- Strict inequality `a < b` of exact rational pairs with positive denominators. -/
def qLt (a b : QPair) : Bool :=
  match a, b with
  | (n1, d1), (n2, d2) =>
    decide (0 < d1) && decide (0 < d2) &&
    decide (n1 * Int.ofNat d2 < n2 * Int.ofNat d1)

/-- Non-strict inequality `a ≤ b` of exact rational pairs with positive denominators. -/
def qLe (a b : QPair) : Bool :=
  match a, b with
  | (n1, d1), (n2, d2) =>
    decide (0 < d1) && decide (0 < d2) &&
    decide (n1 * Int.ofNat d2 ≤ n2 * Int.ofNat d1)

/-- Exact rational product `a * b`. -/
def qMul (a b : QPair) : QPair :=
  (a.1 * b.1, a.2 * b.2)

/-- Exact rational square `a * a`. -/
def qSq (a : QPair) : QPair :=
  (a.1 * a.1, a.2 * a.2)

/-- Exact rational elliptic-cone anchor specification (`anchors/phi_ell_cert_*.json`). -/
structure EllSpecQ where
  r : QPair
  r_ell0 : QPair
  r_ell1 : QPair
  r_sb : QPair
  c_ell : QPair
  a_u : QPair
  a_v : QPair
  d_ell : QPair
  eps : QPair
deriving DecidableEq

/-- Exact rational validity check matching `YuQ9.Ell.EllSpecValid`. -/
def checkEllSpecValidQ (sp : EllSpecQ) : Bool :=
  qLt (0, 1) sp.r &&
  qLt sp.r sp.r_ell0 &&
  qLt sp.r_ell0 sp.r_ell1 &&
  qLt sp.r_ell1 sp.r_sb &&
  qLt sp.r_sb (1, 1) &&
  qLt (0, 1) sp.c_ell &&
  qLt sp.c_ell (1, 1) &&
  qPos sp.a_u &&
  qPos sp.a_v &&
  qPos sp.d_ell &&
  qPos sp.eps

/-! ## 2. Pre-Evaluated Ball Spec -/

/-- Pre-evaluated 96-bit ball constants for an elliptic-cone anchor. -/
structure EllSpecB where
  r : B
  r2 : B
  r0 : B
  r1 : B
  rsb : B
  c : B
  c0 : B
  au : B
  av : B
  d : B
  d2 : B
  eps : B
  delta : B
  ap : B
  am : B
  auav : B
  apd2 : B
  amd2 : B
  amin : B

/-- Construct the pre-evaluated `EllSpecB` from `EllSpecQ`. -/
def mkEllSpecB (sp : EllSpecQ) : EllSpecB :=
  let r := qToB sp.r
  let r0 := qToB sp.r_ell0
  let r1 := qToB sp.r_ell1
  let rsb := qToB sp.r_sb
  let c := qToB sp.c_ell
  let au := qToB sp.a_u
  let av := qToB sp.a_v
  let d := qToB sp.d_ell
  let d2 := B.sq d
  let eps := qToB sp.eps
  let ap := B.add au av
  let am := B.sub au av
  { r := r
    r2 := B.sq r
    r0 := r0
    r1 := r1
    rsb := rsb
    c := c
    c0 := B.sub B.one c
    au := au
    av := av
    d := d
    d2 := d2
    eps := eps
    delta := B.sub r1 r0
    ap := ap
    am := am
    auav := B.mul au av
    apd2 := B.mul ap d2
    amd2 := B.mul am d2
    amin := B.min au av }

/-! ## 3. Sheppard–Borell Threshold, Analytic Tail, and Quarter-Domain Box Bounds -/

/-- Certifies `sin(π * r / 2) ≤ r_sb`. -/
def checkSinPiHalfLe (sb : EllSpecB) : Bool :=
  B.le (B.sin (B.mul B.halfPiBall sb.r)) sb.rsb

/-- Certifies the Lemma 6.2 analytic tail criteria on `R ≥ R₀ ≥ 1`:
`1 ≤ R₀`, `ellAtildeTail sp R₀ > 0`, `ellCtildeLo sp R₀ > 0`, and
`r² * ellCtildeHi sp R₀ ^ 2 < ellAtildeTail sp R₀ ^ 2`. -/
def checkEllTail (sb : EllSpecB) (R0 : B) : Bool :=
  if !B.le B.one R0 then false
  else
    let e0 := B.exp (B.neg (B.sub R0 sb.d))
    let e02 := B.sq e0
    let sqrtAp := B.sqrt sb.ap
    let sqrt2Amin := B.sqrt (B.scalePow2 sb.amin 1)
    let smin2 := B.sub B.one (B.sq sb.r1)
    let absAm := B.max sb.am (B.neg sb.am)
    let s2Tail := B.div (B.add absAm sb.ap) R0
    let t1 :=
      B.mul
        (B.mul
          (B.div
            (B.mul (B.mul (B.mul B.two (B.add B.one sb.r1)) sb.delta) sqrtAp)
            (B.mul sqrt2Amin smin2))
          R0)
        e0
    let t2 :=
      B.mul
        (B.mul
          (B.div (B.mul (B.sq sb.delta) sb.ap) (B.sq smin2))
          (B.add sb.r1
            (B.mul
              (B.div
                (B.add (B.add (B.scalePow2 sb.r1 1) B.one) (B.sq sb.r1))
                (B.scalePow2 sb.amin 2))
              (B.sq R0))))
        e02
    let t3 := B.mul (B.mul (B.mul sb.delta sb.ap) (B.add B.one (B.div B.one R0))) e0
    let t3c := B.mul (B.mul sb.delta (B.add sb.ap s2Tail)) e0
    let t4 := B.mul (B.mul (B.div (B.mul sb.delta sqrtAp) sqrt2Amin) R0) e0
    let atTail := B.sub sb.r0 (B.add (B.add (B.add t1 t2) t3) t4)
    let cErr := B.add (B.add t1 t2) t3c
    let ctLo := B.sub B.one cErr
    let ctHi := B.add B.one cErr
    B.pos atTail &&
    B.pos ctLo &&
    B.lt (B.mul sb.r2 (B.sq ctHi)) (B.sq atTail)

/-- Exact rational check that `U₀ > 0`, `V₀ > 0`, `R₀² ≤ a_u · U₀²`, and `R₀² ≤ a_v · V₀²`,
so that any `(x, y)` with `x + y ≤ -U₀` or `x - y ≤ -V₀` satisfies `ellR sp x y ≥ R₀`. -/
def checkUVBoundsQ (sp : EllSpecQ) (R0 U0 V0 : QPair) : Bool :=
  qPos U0 &&
  qPos V0 &&
  qLe (qSq R0) (qMul sp.a_u (qSq U0)) &&
  qLe (qSq R0) (qMul sp.a_v (qSq V0))

/-! ## 4. Cancellation-Free `(u, v)` Leaf Evaluator & Adaptive 2D Quadtree -/

/-- Exact cancellation-free 96-bit ball check that `Ã > 0`, `B̃ > 0`, `C̃ > 0`, and
`r² C̃² < Ã B̃` on every `(x, y)` with `x + y ∈ ui` and `x - y ∈ vi`. -/
def checkHess2DLeaf (sb : EllSpecB) (ui vi : B) : Bool :=
  let u2 := B.sq ui
  let v2 := B.sq vi
  let R2 := B.add (B.add (B.mul sb.au u2) (B.mul sb.av v2)) sb.d2
  let R := B.sqrt R2
  let invR := B.inv R
  let invR3 := B.mul (B.sq invR) invR
  let ex := exp16 (B.neg (B.sub R sb.d))
  let dex := B.mul sb.delta ex
  let rho := B.add sb.r0 dex
  let rho2 := B.sq rho
  let s2 := B.sub B.one rho2
  let invS2 := B.inv s2
  let auu := B.mul sb.au ui
  let avv := B.mul sb.av vi
  let sx := B.mul (B.add auu avv) invR
  let sy := B.mul (B.sub auu avv) invR
  let upv := B.add ui vi
  let umv := B.sub ui vi
  let x := B.scalePow2 upv (-1)
  let y := B.scalePow2 umv (-1)
  let sxx := B.mul (B.add (B.mul sb.auav (B.sq umv)) sb.apd2) invR3
  let syy := B.mul (B.add (B.mul sb.auav (B.sq upv)) sb.apd2) invR3
  let sxy := B.mul (B.add (B.mul sb.auav (B.sub v2 u2)) sb.amd2) invR3
  let x2py2 := B.scalePow2 (B.add u2 v2) (-1)
  let xy := B.scalePow2 (B.sub u2 v2) (-2)
  let K :=
    B.mul
      (B.sub (B.sub (B.mul rho s2) (B.mul rho x2py2)) (B.mul (B.add B.one rho2) xy))
      (B.sq invS2)
  let xp := B.mul (B.add x (B.mul rho y)) invS2
  let yp := B.mul (B.add y (B.mul rho x)) invS2
  let sx2 := B.sq sx
  let sy2 := B.sq sy
  let sxsy := B.mul sx sy
  let Kdex := B.mul K dex
  let At :=
    B.add sb.r0
      (B.mul dex
        (B.sub (B.sub (B.sub B.one (B.mul (B.sub (B.scalePow2 xp 1) x) sx)) (B.sub sx2 sxx))
          (B.mul Kdex sx2)))
  if !B.pos At then false
  else
  let Bt :=
    B.add sb.r0
      (B.mul dex
        (B.sub (B.sub (B.sub B.one (B.mul (B.sub (B.scalePow2 yp 1) y) sy)) (B.sub sy2 syy))
          (B.mul Kdex sy2)))
  if !B.pos Bt then false
  else
  let Ct :=
    B.add B.one
      (B.mul dex
        (B.sub (B.sub (B.sub (B.neg (B.mul xp sy)) (B.mul yp sx)) (B.sub sxsy sxy))
          (B.mul Kdex sxsy)))
  B.pos Ct && B.lt (B.mul sb.r2 (B.sq Ct)) (B.mul At Bt)

/-- Fast tail check on a `(u, v)` box: `R₀² ≤ a_u u² + a_v v² + d²` (avoids `B.sqrt`). -/
def checkHess2DTail (sb : EllSpecB) (R0Sq ui vi : B) : Bool :=
  B.le R0Sq (B.add (B.add (B.mul sb.au (B.sq ui)) (B.mul sb.av (B.sq vi))) sb.d2)

/-- Compact adaptive 2D binary split tree over a rectangle `[uLo, uHi] × [vLo, vHi]`. -/
inductive Hess2DTree where
  | tail : Hess2DTree
  | leaf : Hess2DTree
  | splitU (lo hi : Hess2DTree) : Hess2DTree
  | splitV (lo hi : Hess2DTree) : Hess2DTree
deriving DecidableEq

/-- Recursive kernel checker for `Hess2DTree` over `[uLo.lbOf, uHi.ubOf] × [vLo.lbOf, vHi.ubOf]`. -/
def checkHess2DTreeAux (sb : EllSpecB) (R0Sq : B)
    (uLo uHi vLo vHi : B) : Hess2DTree → Bool
  | .tail =>
    checkHess2DTail sb R0Sq (B.hull uLo uHi) (B.hull vLo vHi)
  | .leaf =>
    checkHess2DLeaf sb (B.hull uLo uHi) (B.hull vLo vHi)
  | .splitU lo hi =>
    let uMid := B.midPt uLo uHi
    if checkHess2DTreeAux sb R0Sq uLo uMid vLo vHi lo then
      checkHess2DTreeAux sb R0Sq uMid uHi vLo vHi hi
    else
      false
  | .splitV lo hi =>
    let vMid := B.midPt vLo vHi
    if checkHess2DTreeAux sb R0Sq uLo uHi vLo vMid lo then
      checkHess2DTreeAux sb R0Sq uLo uHi vMid vHi hi
    else
      false

/-- Standalone pure-kernel checker for a single 2D sub-rectangle shard `[uLo, uHi] × [vLo, vHi]`. -/
def checkHess2DRect (sp : EllSpecQ) (R0 uLo uHi vLo vHi : QPair) (tree : Hess2DTree) : Bool :=
  checkHess2DTreeAux (mkEllSpecB sp) (B.sq (qToB R0))
    (qToB uLo) (qToB uHi) (qToB vLo) (qToB vHi) tree

/-- Header check (spec validity, `sin(π r / 2) ≤ r_sb`, analytic tail on `R ≥ R₀`, and
`[-U₀, 0] × [-V₀, 0]` quarter-domain coverage) independent of any shard tree. -/
def checkEllHessHeader (sp : EllSpecQ) (R0 U0 V0 : QPair) : Bool :=
  if !checkEllSpecValidQ sp then false
  else if !checkUVBoundsQ sp R0 U0 V0 then false
  else
    let sb := mkEllSpecB sp
    let R0B := qToB R0
    checkSinPiHalfLe sb &&
    checkEllTail sb R0B

/-- Complete single-tree certificate for `EllGlobalHessPos`. -/
structure EllGlobalHessCert where
  sp : EllSpecQ
  R0 : QPair
  U0 : QPair
  V0 : QPair
  tree : Hess2DTree

/-- Complete single-tree pure-kernel checker for `EllGlobalHessPos`. -/
def checkEllGlobalHess (cert : EllGlobalHessCert) : Bool :=
  if !checkEllHessHeader cert.sp cert.R0 cert.U0 cert.V0 then false
  else
    checkHess2DTreeAux (mkEllSpecB cert.sp) (B.sq (qToB cert.R0))
      (B.neg (qToB cert.U0)) B.zero (B.neg (qToB cert.V0)) B.zero cert.tree

end YuQ9.Ell


