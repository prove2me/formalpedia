-- Prove2me | Definitions.hex_be.hex_0d.Def_YuQ9_Ell_EllTwoPtEval
-- name    : YuQ9_Ell_EllTwoPtEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T02:31:43.382522+00:00
-- url     : https://prove2.me/theorems/be0dd16f-ddbf-524e-b9c3-399c320edb44
-- title:
--   YuQ9.Ell.EllTwoPtEval: verbatim lift of upstream YuQ9/Ell/EllTwoPtEval.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Ell/EllTwoPtEval.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 87 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_44.hex_78.Def_YuQ9_Ell_EllHessEval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Ell.EllTwoPtEval`: Pure-Kernel 4D Two-Point Subsolution Verifier for Elliptic-Cone Anchors

Pure Lean 4 core (`Init` + `YuHalf.Cert.Ball96` + `YuQ9.Cert.Ball96Ext` + `YuQ9.Ell.EllHessEval`
only — **ZERO Mathlib imports**) for certifying `TwoPointValid sp.r (ellPhiTilde sp)`
(Section 6.2 of `refs/yu_q9_end_to_end_proof.tex`, matching `certify_phi_ell_global.py`) under
`decide +kernel`.

Architecture:
1. Fast `if`-branched `sinFast`, `cosFast`, `PhiFast` (keeping Lean 4.33.1's GMP `nat_lit` fast
   path with zero `B.withStrict` / `bsel` overhead).
2. Verified quantile lookup table `checkPpfTable` (O(1) array lookup per leaf, zero Newton inside
   the kernel!) and verified `arcsin` bracket `checkArcsinBracket`.
3. Precomputed Plackett quadrature panel tables (`mkPlackettTable`) + dynamic extra-interval
   Plackett integration (`evalPlackettRange`) for `gaussLambda (-r_sb)` and `ellF`.
4. Exact gradient (`evalEllGrad`, `evalLsbGrad`) and centered-quadratic Hessian (`evalEllHess`)
   enclosures.
5. All 5 4D leaf rules (`pruned`, `sbFast`/`sbMono`/`sbMVT`, `coneCS`, `t2` with exact 4×4
   Cholesky `cholesky4`, and `lip` with Baumann-vertex MVT + pure-SB corner substitution), plus
   2D SB-prune & 2D collar trees (`Ell2DTree`) and sharded 4D trees (`Ell4DTree`).

Soundness is proved in `YuQ9/Ell/EllTwoPtPlackett.lean` and `YuQ9/Ell/EllTwoPtSound.lean`.
-/

namespace YuQ9.Ell

open YuHalf.Cert

/-! ## 1. Normalized Exact Rational Helpers -/

/-- Normalize `(n, d)` by `Nat.gcd n.natAbs d` (keeps denominators small along deep splits). -/
def qNorm (n : Int) (d : Nat) : QPair :=
  if d == 0 then (0, 1)
  else
    let g := Nat.gcd n.natAbs d
    if g ≤ 1 then (n, d) else (n / Int.ofNat g, d / g)

def qAdd (a b : QPair) : QPair :=
  qNorm (a.1 * Int.ofNat b.2 + b.1 * Int.ofNat a.2) (a.2 * b.2)

def qSub (a b : QPair) : QPair :=
  qNorm (a.1 * Int.ofNat b.2 - b.1 * Int.ofNat a.2) (a.2 * b.2)

def qMid (a b : QPair) : QPair :=
  qNorm (a.1 * Int.ofNat b.2 + b.1 * Int.ofNat a.2) (2 * a.2 * b.2)

def qHalf (a : QPair) : QPair :=
  qNorm a.1 (2 * a.2)

def qDouble (a : QPair) : QPair :=
  qNorm (2 * a.1) a.2

def qMax (a b : QPair) : QPair :=
  if qLe a b then b else a

def qMin (a b : QPair) : QPair :=
  if qLe a b then a else b

def qEq (a b : QPair) : Bool :=
  decide (0 < a.2) && decide (0 < b.2) && decide (a.1 * Int.ofNat b.2 = b.1 * Int.ofNat a.2)

def qM0 (a b : QPair) : QPair :=
  let s := qSub (qAdd a b) (1, 1)
  if qLe (0, 1) s then s else (0, 1)

/-! ## 2. Fast `sinFast`, `cosFast`, `PhiFast`, `gaussPdfB`, and Verified Hints -/

/-- Plain Horner loop for `cos`, propositionally equal to `B.cosHorner`. -/
def cosHornerPlain (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc => cosHornerPlain w k (B.sub B.one (B.mul (B.mul w (B.cosRatioB k)) acc))

/-- Plain Horner loop for `sin`, propositionally equal to `B.sinHorner`. -/
def sinHornerPlain (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc => sinHornerPlain w k (B.sub B.one (B.mul (B.mul w (B.sinRatioB k)) acc))

def cosSmallFast (r : B) : B :=
  let okDom := band (B.le B.negTwo r) (B.le r B.two)
  let w := B.sq r
  let poly := cosHornerPlain w 17 B.one
  B.inter ⟨poly.M, Nat.add poly.R 1, band okDom poly.ok⟩ B.unitSym

def sinSmallFast (r : B) : B :=
  let okDom := band (B.le B.negTwo r) (B.le r B.two)
  let w := B.sq r
  let poly := B.mul r (sinHornerPlain w 17 B.one)
  B.inter ⟨poly.M, Nat.add poly.R 1, band okDom poly.ok⟩ B.unitSym

/-- Fast `sin` using `if` instead of `bsel` and plain Horner (propositionally equal to `B.sin`). -/
def sinFast (a : B) : B :=
  let k := B.quadHintK a
  let r := B.sub a (B.mul (B.ofInt k) B.halfPiBall)
  let okR := band (B.le B.negTwo r) (B.le r B.two)
  if okR then
    match Int.toNat (Int.emod k 4) with
    | 0 => sinSmallFast r
    | 1 => cosSmallFast r
    | 2 => B.neg (sinSmallFast r)
    | _ => B.neg (cosSmallFast r)
  else
    ⟨B.cO, B.cS, a.ok⟩

/-- Fast `cos` using `if` instead of `bsel` and plain Horner (propositionally equal to `B.cos`). -/
def cosFast (a : B) : B :=
  let k := B.quadHintK a
  let r := B.sub a (B.mul (B.ofInt k) B.halfPiBall)
  let okR := band (B.le B.negTwo r) (B.le r B.two)
  if okR then
    match Int.toNat (Int.emod k 4) with
    | 0 => cosSmallFast r
    | 1 => B.neg (sinSmallFast r)
    | 2 => B.neg (cosSmallFast r)
    | _ => sinSmallFast r
  else
    ⟨B.cO, B.cS, a.ok⟩

/-- Plain Horner loop for `erfInt`, propositionally equal to `B.erfIntExtHorner`. -/
def erfIntHornerPlain (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc => erfIntHornerPlain w k (B.sub B.one (B.mul (B.mul w (B.erfRatioExtB k)) acc))

def erfIntSeriesFast (p : B) (n : Nat) (pad : Nat) : B :=
  let w := B.sq p
  let q := erfIntHornerPlain w n B.one
  let poly := B.mul p q
  ⟨poly.M, Nat.add poly.R pad, poly.ok⟩

/-- Plain Horner loop for `erfcAsymp`, propositionally equal to `B.erfcAsympHorner`. -/
def erfcAsympHornerPlain (z : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    erfcAsympHornerPlain z k
      (B.sub B.one (B.mul (B.mul (B.ofInt (Int.ofNat (Nat.add (Nat.mul 2 k) 1))) z) acc))

/-- Fast `erfcNonnegPt` using `if` branching + plain Horner + `exp16`. -/
def erfcNonnegPtFast (p : B) : B :=
  if !B.nonneg p then ⟨0, 0, false⟩
  else if B.exactEq p B.zero then ⟨Nat.add B.cO B.cS, 0, p.ok⟩
  else
    let twoDivSqrtPi := B.scalePow2 B.invSqrtPiBall 1
    if B.le p B.two then
      B.inter (B.sub B.one (B.mul twoDivSqrtPi (erfIntSeriesFast p 47 1))) B.unitPos
    else if B.le p B.three then
      B.inter (B.sub B.one (B.mul twoDivSqrtPi (erfIntSeriesFast p 63 32))) B.unitPos
    else if B.le p B.nineHalves then
      B.inter (B.sub B.one (B.mul twoDivSqrtPi (erfIntSeriesFast p 95 (Nat.shiftLeft 1 34)))) B.unitPos
    else if B.le B.nine p then
      B.fromNonnegBounds 0 1 p.ok
    else if B.pos p then
      let p2 := B.sq p
      let z := B.inv (B.scalePow2 p2 1)
      let aLo := erfcAsympHornerPlain z 15 B.one
      let aHi := erfcAsympHornerPlain z 16 B.one
      let pref := B.mul (B.exp (B.neg p2)) (B.div B.invSqrtPiBall p)
      B.inter (B.mul pref (B.hull aLo aHi)) B.unitPos
    else
      ⟨B.unitPos.M, B.unitPos.R, p.ok⟩

def erfcPtFast (p : B) : B :=
  if B.nonneg p then erfcNonnegPtFast p
  else if B.nonpos p then B.sub B.two (erfcNonnegPtFast (B.neg p))
  else B.hull (erfcNonnegPtFast p.upperBall) (B.sub B.two (erfcNonnegPtFast (B.neg p.lowerBall)))

def erfcFast (a : B) : B :=
  if Nat.beq a.R 0 then erfcPtFast a
  else B.hull (erfcPtFast a.upperBall) (erfcPtFast a.lowerBall)

/-- Fast certified standard Gaussian CDF `Φ(x) = (1/2) erfc(-x / √2)`. -/
def PhiFast (a : B) : B :=
  B.scalePow2 (erfcFast (B.div (B.neg a) B.sqrt2Ball)) (-1)

/-- Pre-evaluated `1 / √(2π) = B.div B.invSqrtPiBall B.sqrt2Ball`. -/
def invSqrt2PiLit : B :=
  ⟨6277101735386680763835789423239273879927811365272655032640, 9, true⟩

theorem invSqrt2PiLit_eq : invSqrt2PiLit = B.div B.invSqrtPiBall B.sqrt2Ball := by
  decide +kernel

/-- Certified standard Gaussian PDF `φ(x) = (1 / √(2π)) exp(-x² / 2)`. -/
def gaussPdfB (x : B) : B :=
  B.mul invSqrt2PiLit (exp16 (B.neg (B.scalePow2 (B.sq x) (-1))))

/-- Certified upper bound on `tanh(z) = (e^{2z} - 1) / (e^{2z} + 1)` for `z ≥ 0` (`zB.ok = true`). -/
def tanhNonnegB (z : B) : B :=
  let e2z := exp16 (B.scalePow2 z 1)
  B.div (B.sub e2z B.one) (B.add e2z B.one)

/-- Verified quantile enclosure: certifies `xB` encloses `gaussInv u` for every `u ∈ uB ∩ (0, 1)`. -/
def checkPpfBracket (uB xB : B) : Bool :=
  xB.ok && B.le (PhiFast xB.lowerBall) uB && B.le uB (PhiFast xB.upperBall)

/-- Verified `arcsin` enclosure: certifies `thB ⊆ [0, π/2)` encloses `Real.arcsin ρ` for all `ρ ∈ rhoB`. -/
def checkArcsinBracket (rhoB thB : B) : Bool :=
  thB.ok && B.nonneg thB && B.lt thB B.halfPiBall &&
  B.le (sinFast thB.lowerBall) rhoB && B.le rhoB (sinFast thB.upperBall)

/-- Per-shard verified quantile table: every entry `(q, xB)` satisfies `0 < q < 1` and
`checkPpfBracket (qToB q) xB = true`. -/
def checkPpfTableAux (tbl : Array (QPair × B)) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : k < tbl.size then
      let e := tbl[k]
      if qLt (0, 1) e.1 && qLt e.1 (1, 1) && checkPpfBracket (qToB e.1) e.2 then
        checkPpfTableAux tbl k
      else
        false
    else
      false

def checkPpfTable (tbl : Array (QPair × B)) : Bool :=
  checkPpfTableAux tbl tbl.size

/-- O(1) verified lookup of `Φ⁻¹(q)` from a checked `ppfTbl`: returns `some xB` iff `idx < tbl.size`
and `qEq tbl[idx].1 q = true`. -/
def lookupPpf (tbl : Array (QPair × B)) (idx : Nat) (q : QPair) : Option B :=
  if h : idx < tbl.size then
    let e := tbl[idx]
    if qEq e.1 q then some e.2 else none
  else
    none

/-! ## 3. Plackett Quadrature Engine (`evalGaussLambdaNeg`, `evalEllF`) -/

/-- One precomputed midpoint-rule panel on `[t0, t1]` for `∫ exp(-(A + B sin t)/(2 cos² t)) dt`. -/
structure PlackettPanel where
  sm : B
  cm2 : B
  si : B
  ci2 : B
  ci3 : B
  ci4 : B

/-- Precomputed uniform `n`-panel Plackett table on `[0, thMax]`. -/
structure PlackettTable where
  thMax : B
  n : Nat
  h : B
  h3_24 : B
  panels : Array PlackettPanel

def mkPlackettPanel (t0 t1 : B) : PlackettPanel :=
  let tm := B.scalePow2 (B.add t0 t1) (-1)
  let ti := B.hull t0 t1
  let sm := sinFast tm
  let cm := cosFast tm
  let si := sinFast ti
  let ci := cosFast ti
  let ci2 := B.sq ci
  { sm := sm
    cm2 := B.sq cm
    si := si
    ci2 := ci2
    ci3 := B.mul ci2 ci
    ci4 := B.sq ci2 }

def mkPlackettPanelsAux (th0 h : B) (k n : Nat) (acc : Array PlackettPanel) : Array PlackettPanel :=
  match n with
  | 0 => acc
  | m + 1 =>
    let t0 := B.add th0 (B.mul (B.ofInt (Int.ofNat k)) h)
    let t1 := B.add th0 (B.mul (B.ofInt (Int.ofNat (k + 1))) h)
    mkPlackettPanelsAux th0 h (k + 1) m (acc.push (mkPlackettPanel t0 t1))

/-- Exact `1 / 24` constant. -/
def inv24B : B := B.ofRat 1 24

/-- Build a uniform `n`-panel Plackett table on `[0, thMax]`. -/
def mkPlackettTable (thMax : B) (n : Nat) : PlackettTable :=
  let h := B.div thMax (B.ofInt (Int.ofNat n))
  let h3_24 := B.mul (B.mul (B.sq h) h) inv24B
  { thMax := thMax
    n := n
    h := h
    h3_24 := h3_24
    panels := mkPlackettPanelsAux B.zero h 0 n #[] }

/-- Evaluate one Plackett midpoint panel + `(h³/24) (Q'² - Q'') exp(-Q)` remainder. -/
def evalPlackettPanel (h h3_24 A B2 : B) (p : PlackettPanel) : B :=
  let gm := exp16 (B.neg (B.div (B.add A (B.mul B2 p.sm)) (B.scalePow2 p.cm2 1)))
  let si2 := B.sq p.si
  let Qi := B.div (B.add A (B.mul B2 p.si)) (B.scalePow2 p.ci2 1)
  let Qpi := B.div (B.add (B.mul B2 (B.add B.one si2)) (B.scalePow2 (B.mul A p.si) 1))
    (B.scalePow2 p.ci3 1)
  let Qppi := B.div
    (B.add (B.scalePow2 (B.mul A (B.add B.one (B.scalePow2 si2 1))) 1)
      (B.mul (B.mul B2 p.si) (B.add B.five si2)))
    (B.scalePow2 p.ci4 1)
  B.add (B.mul h gm) (B.mul (B.mul h3_24 (B.sub (B.sq Qpi) Qppi)) (exp16 (B.neg Qi)))

def sumPlackettPanelsAux (h h3_24 A B2 : B) (panels : Array PlackettPanel) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    if hk : k < panels.size then
      sumPlackettPanelsAux h h3_24 A B2 panels k
        (B.add acc (evalPlackettPanel h h3_24 A B2 panels[k]))
    else
      ⟨0, 0, false⟩

/-- Sum all precomputed panels in `tbl` for `A = x² + y²`, `B2 = 2 x y`. -/
def evalPlackettTable (tbl : PlackettTable) (A B2 : B) : B :=
  if tbl.panels.size == 0 then ⟨0, 0, false⟩
  else sumPlackettPanelsAux tbl.h tbl.h3_24 A B2 tbl.panels tbl.panels.size B.zero

/-- Dynamic `n`-panel midpoint Plackett integral on `[thLo, thHi]` (`0 ≤ thLo ≤ thHi < π/2`). -/
def evalPlackettRange (thLo thHi A B2 : B) (n : Nat) : B :=
  if n == 0 then
    if B.exactEq thLo thHi then B.zero else ⟨0, 0, false⟩
  else if !(B.nonneg thLo && B.le thLo thHi && B.lt thHi B.halfPiBall) then
    ⟨0, 0, false⟩
  else
    let dth := B.sub thHi thLo
    let h := B.div dth (B.ofInt (Int.ofNat n))
    let h3_24 := B.mul (B.mul (B.sq h) h) inv24B
    let panels := mkPlackettPanelsAux thLo h 0 n #[]
    sumPlackettPanelsAux h h3_24 A B2 panels n B.zero

/-- Enclose `gaussLambda (-γ) u v` on `(0, 1)²` given a verified table for `θ = arcsin γ` and
verified quantiles `xB = Φ⁻¹(u)`, `yB = Φ⁻¹(v)`. -/
def evalGaussLambdaNegInt (tbl : PlackettTable) (uB vB xB yB : B) : B :=
  let A := B.add (B.sq xB) (B.sq yB)
  let B2 := B.scalePow2 (B.mul xB yB) 1
  B.sub (B.mul uB vB) (B.div (evalPlackettTable tbl A B2) B.twoPiBall)

/-- Enclose `ellRho sp x y` for `(xB, yB)`. -/
def evalEllRho (sb : EllSpecB) (xB yB : B) : B :=
  let u := B.add xB yB
  let v := B.sub xB yB
  let R := B.sqrt (B.add (B.add (B.mul sb.au (B.sq u)) (B.mul sb.av (B.sq v))) sb.d2)
  B.add sb.r0 (B.mul sb.delta (exp16 (B.neg (B.sub R sb.d))))

/-- Enclose `ellF sp u v` on `(0, 1)²` given precomputed `r_0` Plackett table, quantiles `(xB, yB)`,
and verified `th1B ≈ arcsin(ellRho sp x y)` with `nEx` extra panels on `[θ_0, θ_1]`. -/
def evalEllFInt (sb : EllSpecB) (tblR0 : PlackettTable) (uB vB xB yB th1B : B) (nEx : Nat) : B :=
  let rhoB := evalEllRho sb xB yB
  if !checkArcsinBracket rhoB th1B then ⟨0, 0, false⟩
  else
    let A := B.add (B.sq xB) (B.sq yB)
    let B2 := B.scalePow2 (B.mul xB yB) 1
    let baseVal := B.sub (B.mul uB vB) (B.div (evalPlackettTable tblR0 A B2) B.twoPiBall)
    let extraVal := B.div (evalPlackettRange tblR0.thMax th1B A B2 nEx) B.twoPiBall
    B.sub baseVal extraVal

/-- Boundary-aware evaluation of `gaussLambda (-r_sb) u v` at exact rationals `(u, v) ∈ [0, 1]²`. -/
def evalLsbQ (tblSb : PlackettTable) (ppfTbl : Array (QPair × B))
    (u v : QPair) (iu iv : Nat) : B :=
  if qLe u (0, 1) || qLe v (0, 1) then B.zero
  else if qLe (1, 1) u then qToB v
  else if qLe (1, 1) v then qToB u
  else
    match lookupPpf ppfTbl iu u, lookupPpf ppfTbl iv v with
    | some xB, some yB => evalGaussLambdaNegInt tblSb (qToB u) (qToB v) xB yB
    | _, _ => ⟨0, 0, false⟩

/-- Boundary-aware evaluation of `ellF sp u v` at exact rationals `(u, v) ∈ [0, 1]²`. -/
def evalEllFQ (sb : EllSpecB) (tblR0 : PlackettTable) (ppfTbl : Array (QPair × B))
    (u v : QPair) (iu iv : Nat) (th1B : B) (nEx : Nat) : B :=
  if qLe u (0, 1) || qLe v (0, 1) then B.zero
  else if qLe (1, 1) u then qToB v
  else if qLe (1, 1) v then qToB u
  else
    match lookupPpf ppfTbl iu u, lookupPpf ppfTbl iv v with
    | some xB, some yB => evalEllFInt sb tblR0 (qToB u) (qToB v) xB yB th1B nEx
    | _, _ => ⟨0, 0, false⟩

/-! ## 4. Gradient & Hessian Enclosures (`evalEllGrad`, `evalLsbGrad`, `evalEllHess`) -/

/-- Exact enclosure of `(ellFa sp a b, ellFb sp a b)` on `(0, 1)²` from quantiles `(xB, yB)`. -/
def evalEllGradInt (sb : EllSpecB) (xB yB : B) : B × B :=
  let u := B.add xB yB
  let v := B.sub xB yB
  let R := B.sqrt (B.add (B.add (B.mul sb.au (B.sq u)) (B.mul sb.av (B.sq v))) sb.d2)
  let dex := B.mul sb.delta (exp16 (B.neg (B.sub R sb.d)))
  let rho := B.add sb.r0 dex
  let sr := B.sqrt (B.sub B.one (B.sq rho))
  let invR := B.inv R
  let sx := B.mul (B.add (B.mul sb.au u) (B.mul sb.av v)) invR
  let sy := B.mul (B.sub (B.mul sb.au u) (B.mul sb.av v)) invR
  let za := B.div (B.add yB (B.mul rho xB)) sr
  let zb := B.div (B.add xB (B.mul rho yB)) sr
  let fa := B.add (PhiFast za) (B.mul (B.div (B.mul dex sx) sr) (gaussPdfB za))
  let fb := B.add (PhiFast zb) (B.mul (B.div (B.mul dex sy) sr) (gaussPdfB zb))
  (fa, fb)

/-- Boundary-aware monotone gradient box of `c * (ellFa, ellFb)` on `[ul, uh] × [vl, vh] ⊆ [0, 1]²`.
Uses proved global `F_aa > 0, F_ab > 0, F_bb > 0` (from `EllGlobalHessPos`)! -/
def evalCGradPtQ (sb : EllSpecB) (ppfTbl : Array (QPair × B))
    (u v : QPair) (iu iv : Nat) : B × B :=
  if (qLe u (0, 1) && qLe (1, 1) v) || (qLe (1, 1) u && qLe v (0, 1)) then
    (B.mul sb.c B.unitPos, B.mul sb.c B.unitPos)
  else if qLe u (0, 1) || qLe v (0, 1) then
    (B.zero, B.zero)
  else if qLe (1, 1) u || qLe (1, 1) v then
    (sb.c, sb.c)
  else
    match lookupPpf ppfTbl iu u, lookupPpf ppfTbl iv v with
    | some xB, some yB =>
      let (fa, fb) := evalEllGradInt sb xB yB
      (B.mul sb.c fa, B.mul sb.c fb)
    | _, _ => (⟨0, 0, false⟩, ⟨0, 0, false⟩)

def evalCGradBoxQ (sb : EllSpecB) (ppfTbl : Array (QPair × B))
    (ul uh vl vh : QPair) (iul iuh ivl ivh : Nat) : B × B :=
  if (qLe ul (0, 1) && qLe (1, 1) vh) || (qLe (1, 1) uh && qLe vl (0, 1)) then
    (B.mul sb.c B.unitPos, B.mul sb.c B.unitPos)
  else
    let (da0, db0) := evalCGradPtQ sb ppfTbl ul vl iul ivl
    let (da1, db1) := evalCGradPtQ sb ppfTbl uh vh iuh ivh
    (B.hull da0 da1, B.hull db0 db1)

/-- Boundary-aware monotone gradient box of `gaussLambda (-r_sb)` on `[ul, uh] × [vl, vh]`. -/
def evalLsbGradPtQ (rsb ssb : B) (ppfTbl : Array (QPair × B))
    (u v : QPair) (iu iv : Nat) : B × B :=
  if (qLe u (0, 1) && qLe (1, 1) v) || (qLe (1, 1) u && qLe v (0, 1)) then
    (B.unitPos, B.unitPos)
  else if qLe u (0, 1) || qLe v (0, 1) then
    (B.zero, B.zero)
  else if qLe (1, 1) u || qLe (1, 1) v then
    (B.one, B.one)
  else
    match lookupPpf ppfTbl iu u, lookupPpf ppfTbl iv v with
    | some xB, some yB =>
      (PhiFast (B.div (B.add yB (B.mul rsb xB)) ssb),
       PhiFast (B.div (B.add xB (B.mul rsb yB)) ssb))
    | _, _ => (⟨0, 0, false⟩, ⟨0, 0, false⟩)

def evalLsbGradBoxQ (rsb ssb : B) (ppfTbl : Array (QPair × B))
    (ul uh vl vh : QPair) (iul iuh ivl ivh : Nat) : B × B :=
  if (qLe ul (0, 1) && qLe (1, 1) vh) || (qLe (1, 1) uh && qLe vl (0, 1)) then
    (B.unitPos, B.unitPos)
  else
    let (da0, db0) := evalLsbGradPtQ rsb ssb ppfTbl ul vl iul ivl
    let (da1, db1) := evalLsbGradPtQ rsb ssb ppfTbl uh vh iuh ivh
    (B.hull da0 da1, B.hull db0 db1)

/-- Centered-form enclosure of `a_c x² + b_c y² + g_c x y` on `(xInt, yInt)`. -/
def quadCenteredB (xInt yInt ac bc gc : B) : B :=
  let x0 : B := ⟨xInt.M, 0, xInt.ok⟩
  let y0 : B := ⟨yInt.M, 0, yInt.ok⟩
  let dx := B.sub xInt x0
  let dy := B.sub yInt y0
  let q0 := B.add (B.add (B.mul ac (B.sq x0)) (B.mul bc (B.sq y0))) (B.mul gc (B.mul x0 y0))
  let gx := B.add (B.scalePow2 (B.mul ac x0) 1) (B.mul gc y0)
  let gy := B.add (B.scalePow2 (B.mul bc y0) 1) (B.mul gc x0)
  B.add (B.add (B.add q0 (B.mul gx dx)) (B.mul gy dy))
    (B.add (B.add (B.mul ac (B.sq dx)) (B.mul bc (B.sq dy))) (B.mul gc (B.mul dx dy)))

/-- Exact enclosure of `(rho, rx, ry, At, Bt, Ct, K)` on `(xB, yB)` in `(x, y)` coordinates. -/
structure EllJetXY where
  rho : B
  rx : B
  ry : B
  At : B
  Bt : B
  Ct : B
  K : B

def evalEllJetXY (sb : EllSpecB) (xB yB : B) : EllJetXY :=
  let u := B.add xB yB
  let v := B.sub xB yB
  let R2 := B.add (B.add (B.mul sb.au (B.sq u)) (B.mul sb.av (B.sq v))) sb.d2
  let R := B.sqrt R2
  let invR := B.inv R
  let invR3 := B.mul (B.sq invR) invR
  let dex := B.mul sb.delta (exp16 (B.neg (B.sub R sb.d)))
  let rho := B.add sb.r0 dex
  let r2 := B.sq rho
  let s2 := B.sub B.one r2
  let invS2 := B.inv s2
  let auu := B.mul sb.au u
  let avv := B.mul sb.av v
  let sx := B.mul (B.add auu avv) invR
  let sy := B.mul (B.sub auu avv) invR
  let auav4 := B.scalePow2 sb.auav 2
  let x2 := B.sq xB
  let y2 := B.sq yB
  let xy := B.mul xB yB
  let sxx := B.mul (B.add (B.mul auav4 y2) sb.apd2) invR3
  let syy := B.mul (B.add (B.mul auav4 x2) sb.apd2) invR3
  let sxy := B.mul (B.add (B.neg (B.mul auav4 xy)) sb.amd2) invR3
  let K :=
    B.mul
      (B.sub (B.sub (B.mul rho s2) (B.mul rho (B.add x2 y2))) (B.mul (B.add B.one r2) xy))
      (B.sq invS2)
  let Kdex := B.mul K dex
  let xp := B.mul (B.add xB (B.mul rho yB)) invS2
  let yp := B.mul (B.add yB (B.mul rho xB)) invS2
  let sx2 := B.sq sx
  let sy2 := B.sq sy
  let sxsy := B.mul sx sy
  let At :=
    B.add sb.r0
      (B.mul dex
        (B.sub (B.sub (B.sub B.one (B.mul (B.sub (B.scalePow2 xp 1) xB) sx)) (B.sub sx2 sxx))
          (B.mul Kdex sx2)))
  let Bt :=
    B.add sb.r0
      (B.mul dex
        (B.sub (B.sub (B.sub B.one (B.mul (B.sub (B.scalePow2 yp 1) yB) sy)) (B.sub sy2 syy))
          (B.mul Kdex sy2)))
  let Ct :=
    B.add B.one
      (B.mul dex
        (B.sub (B.sub (B.sub (B.neg (B.mul xp sy)) (B.mul yp sx)) (B.sub sxsy sxy))
          (B.mul Kdex sxsy)))
  { rho := rho
    rx := B.neg (B.mul dex sx)
    ry := B.neg (B.mul dex sy)
    At := At
    Bt := Bt
    Ct := Ct
    K := K }

/-- Exact enclosure of `c * (F_aa, F_ab, F_bb)` on quantile box `(xB, yB)`. -/
def evalEllHess (sb : EllSpecB) (xB yB : B) : B × B × B :=
  let j := evalEllJetXY sb xB yB
  let r2 := B.sq j.rho
  let s2 := B.sub B.one r2
  let sr := B.sqrt s2
  let invS2 := B.inv s2
  let i2s := B.scalePow2 invS2 (-1)
  let k1 := B.sub B.one (B.scalePow2 r2 1)
  let negI2s := B.neg i2s
  let neg2RhoI2s := B.neg (B.mul j.rho invS2)
  let negR2I2s := B.neg (B.mul r2 i2s)
  let e_aa := quadCenteredB xB yB (B.mul k1 i2s) negI2s neg2RhoI2s
  let e_bb := quadCenteredB xB yB negI2s (B.mul k1 i2s) neg2RhoI2s
  let e_ab := quadCenteredB xB yB negR2I2s negR2I2s neg2RhoI2s
  let sc := B.div sb.c sr
  (B.mul (B.mul sc (exp16 e_aa)) j.At,
   B.mul (B.mul sc (exp16 e_ab)) j.Ct,
   B.mul (B.mul sc (exp16 e_bb)) j.Bt)

/-! ## 5. Exact 4×4 Cholesky & Completing-the-Square Taylor-2 Lower Bound -/

/-- 4-vector of 96-bit balls. -/
structure Vec4 where
  v0 : B
  v1 : B
  v2 : B
  v3 : B

/-- Symmetric 4×4 matrix of 96-bit balls (lower triangle stored). -/
structure Sym4 where
  m00 : B
  m10 : B
  m11 : B
  m20 : B
  m21 : B
  m22 : B
  m30 : B
  m31 : B
  m32 : B
  m33 : B

def Sym4.zero : Sym4 :=
  { m00 := B.zero, m10 := B.zero, m11 := B.zero, m20 := B.zero, m21 := B.zero, m22 := B.zero,
    m30 := B.zero, m31 := B.zero, m32 := B.zero, m33 := B.zero }

/-- Accumulate `w * (aa, ab, bb)` for corner `(u_i, v_j)` into `H : Sym4`:
* `pm`: `(u_+, v_-)` = indices `(0, 3)`
* `mp`: `(u_-, v_+)` = indices `(1, 2)`
* `pp`: `(u_+, v_+)` = indices `(0, 2)`
* `mm`: `(u_-, v_-)` = indices `(1, 3)`
* `z0`: `((u_+ + u_-)/2, (v_+ + v_-)/2)` with weight `-1`. -/
def buildHess4 (wOpp wSam : B) (pm mp pp mm z0 : B × B × B) : Sym4 :=
  let (aaPm, abPm, bbPm) := pm
  let (aaMp, abMp, bbMp) := mp
  let (aaPp, abPp, bbPp) := pp
  let (aaMm, abMm, bbMm) := mm
  let (aa0, ab0, bb0) := z0
  let qAa0 := B.scalePow2 aa0 (-2)
  let qAb0 := B.scalePow2 ab0 (-2)
  let qBb0 := B.scalePow2 bb0 (-2)
  { m00 := B.sub (B.add (B.mul wOpp aaPm) (B.mul wSam aaPp)) qAa0
    m10 := B.neg qAa0
    m11 := B.sub (B.add (B.mul wOpp aaMp) (B.mul wSam aaMm)) qAa0
    m20 := B.sub (B.mul wSam abPp) qAb0
    m21 := B.sub (B.mul wOpp abMp) qAb0
    m22 := B.sub (B.add (B.mul wOpp bbMp) (B.mul wSam bbPp)) qBb0
    m30 := B.sub (B.mul wOpp abPm) qAb0
    m31 := B.sub (B.mul wSam abMm) qAb0
    m32 := B.neg qBb0
    m33 := B.sub (B.add (B.mul wOpp bbPm) (B.mul wSam bbMm)) qBb0 }

/-- Lower-triangular 4×4 Cholesky factor `L` (`L L^T = S + μ I`). -/
structure Chol4 where
  l00 : B
  l10 : B
  l11 : B
  l20 : B
  l21 : B
  l22 : B
  l30 : B
  l31 : B
  l32 : B
  l33 : B

/-- Exact 4×4 ball Cholesky of `S` (returns `some L` iff all 4 pivots are strictly positive). -/
def cholesky4 (S : Sym4) : Option Chol4 :=
  if !B.pos S.m00 then none
  else
    let l00 := B.sqrt S.m00
    let l10 := B.div S.m10 l00
    let d11 := B.sub S.m11 (B.sq l10)
    if !B.pos d11 then none
    else
      let l11 := B.sqrt d11
      let l20 := B.div S.m20 l00
      let l21 := B.div (B.sub S.m21 (B.mul l20 l10)) l11
      let d22 := B.sub (B.sub S.m22 (B.sq l20)) (B.sq l21)
      if !B.pos d22 then none
      else
        let l22 := B.sqrt d22
        let l30 := B.div S.m30 l00
        let l31 := B.div (B.sub S.m31 (B.mul l30 l10)) l11
        let l32 := B.div (B.sub (B.sub S.m32 (B.mul l30 l20)) (B.mul l31 l21)) l22
        let d33 := B.sub (B.sub (B.sub S.m33 (B.sq l30)) (B.sq l31)) (B.sq l32)
        if !B.pos d33 then none
        else
          let l33 := B.sqrt d33
          some { l00, l10, l11, l20, l21, l22, l30, l31, l32, l33 }

/-- Exact ball enclosure of `‖L⁻¹ g‖²` via forward substitution. -/
def solveLNorm2 (L : Chol4) (g : Vec4) : B :=
  let z0 := B.div g.v0 L.l00
  let z1 := B.div (B.sub g.v1 (B.mul L.l10 z0)) L.l11
  let z2 := B.div (B.sub (B.sub g.v2 (B.mul L.l20 z0)) (B.mul L.l21 z1)) L.l22
  let z3 := B.div (B.sub (B.sub (B.sub g.v3 (B.mul L.l30 z0)) (B.mul L.l31 z1)) (B.mul L.l32 z2)) L.l33
  B.add (B.add (B.sq z0) (B.sq z1)) (B.add (B.sq z2) (B.sq z3))

/-- Exact ball lower bound on `min_{|d_i| ≤ r_i} (g^T d + (1/2) d^T H d)` given shift `mu ≥ 0`
(`muB.ok && B.nonneg muB`) using exact Cholesky of `S + μ I` (`S_ij = r_i mid(H_ij) r_j`). -/
def taylor2Lower4 (g : Vec4) (H : Sym4) (r : Vec4) (mu : B) : B :=
  if !B.nonneg mu then ⟨0, 0, false⟩
  else
    let midB := fun a : B => (⟨a.M, 0, a.ok⟩ : B)
    let radB := fun a : B => (⟨Nat.add B.cO a.R, 0, a.ok⟩ : B)
    let s00 := B.mul (B.sq r.v0) (midB H.m00)
    let s10 := B.mul (B.mul r.v1 r.v0) (midB H.m10)
    let s11 := B.mul (B.sq r.v1) (midB H.m11)
    let s20 := B.mul (B.mul r.v2 r.v0) (midB H.m20)
    let s21 := B.mul (B.mul r.v2 r.v1) (midB H.m21)
    let s22 := B.mul (B.sq r.v2) (midB H.m22)
    let s30 := B.mul (B.mul r.v3 r.v0) (midB H.m30)
    let s31 := B.mul (B.mul r.v3 r.v1) (midB H.m31)
    let s32 := B.mul (B.mul r.v3 r.v2) (midB H.m32)
    let s33 := B.mul (B.sq r.v3) (midB H.m33)
    -- Symmetric radius penalty: ∑_{i,j} rad(H_ij) r_i r_j
    let rDiag := B.add (B.add (B.mul (B.sq r.v0) (radB H.m00)) (B.mul (B.sq r.v1) (radB H.m11)))
      (B.add (B.mul (B.sq r.v2) (radB H.m22)) (B.mul (B.sq r.v3) (radB H.m33)))
    let rOff := B.add
      (B.add (B.mul (B.mul r.v1 r.v0) (radB H.m10)) (B.mul (B.mul r.v2 r.v0) (radB H.m20)))
      (B.add
        (B.add (B.mul (B.mul r.v2 r.v1) (radB H.m21)) (B.mul (B.mul r.v3 r.v0) (radB H.m30)))
        (B.add (B.mul (B.mul r.v3 r.v1) (radB H.m31)) (B.mul (B.mul r.v3 r.v2) (radB H.m32))))
    let radSum := B.add rDiag (B.scalePow2 rOff 1)
    let gt : Vec4 :=
      { v0 := B.mul g.v0 r.v0, v1 := B.mul g.v1 r.v1,
        v2 := B.mul g.v2 r.v2, v3 := B.mul g.v3 r.v3 }
    let Smu : Sym4 :=
      { m00 := B.add s00 mu, m10 := s10, m11 := B.add s11 mu,
        m20 := s20, m21 := s21, m22 := B.add s22 mu,
        m30 := s30, m31 := s31, m32 := s32, m33 := B.add s33 mu }
    match cholesky4 Smu with
    | none => ⟨0, 0, false⟩
    | some L =>
      let n2 := solveLNorm2 L gt
      -- -‖L⁻¹ gt‖² / 2 - 2 μ - radSum / 2
      B.sub (B.sub (B.neg (B.scalePow2 n2 (-1))) (B.scalePow2 mu 1)) (B.scalePow2 radSum (-1))

/-! ## 6. 4D Box Propagation & All 5 Leaf Rules -/

/-- Rational 4D box `[upl, uph] × [uml, umh] × [vpl, vph] × [vml, vmh]`. -/
structure Box4Q where
  upl : QPair
  uph : QPair
  uml : QPair
  umh : QPair
  vpl : QPair
  vph : QPair
  vml : QPair
  vmh : QPair
deriving DecidableEq

/-- Slab & step constraints defining a slice of the canonical fundamental domain `Ω`. -/
structure SlabBoundsQ where
  aLo : QPair
  aHi : QPair
  bLo : QPair
  bHi : QPair
  twoHMin : QPair
  twoHMax : QPair
  twoLMin : QPair
  twoLMax : QPair
deriving DecidableEq

/-- One pass of exact rational linear constraint propagation on `b` under `sb`. -/
def propBox4DStep (sb : SlabBoundsQ) (b : Box4Q) : Box4Q :=
  let twoALo := qDouble sb.aLo
  let twoAHi := qDouble sb.aHi
  let twoBLo := qDouble sb.bLo
  let twoBHi := qDouble sb.bHi
  let q2 : QPair := (2, 1)
  let upl := qMax b.upl (qAdd b.uml sb.twoHMin)
  let umh := qMin b.umh (qSub b.uph sb.twoHMin)
  let uph := qMin b.uph (qAdd umh sb.twoHMax)
  let uml := qMax b.uml (qSub upl sb.twoHMax)
  let vpl := qMax b.vpl (qAdd b.vml sb.twoLMin)
  let vmh := qMin b.vmh (qSub b.vph sb.twoLMin)
  let vph := qMin b.vph (qAdd vmh sb.twoLMax)
  let vml := qMax b.vml (qSub vpl sb.twoLMax)
  let upl := qMax upl (qSub twoALo umh)
  let uml := qMax uml (qSub twoALo uph)
  let uph := qMin uph (qSub twoAHi uml)
  let umh := qMin umh (qSub twoAHi upl)
  let vpl := qMax vpl (qSub twoBLo vmh)
  let vml := qMax vml (qSub twoBLo vph)
  let vph := qMin vph (qSub twoBHi vml)
  let vmh := qMin vmh (qSub twoBHi vpl)
  let vsumHi := qAdd vph vmh
  let uph := qMin uph (qSub vsumHi uml)
  let umh := qMin umh (qSub vsumHi upl)
  let usumLo := qAdd upl uml
  let vpl := qMax vpl (qSub usumLo vmh)
  let vml := qMax vml (qSub usumLo vph)
  let uph := qMin uph (qSub (qSub (qSub q2 uml) vpl) vml)
  let umh := qMin umh (qSub (qSub (qSub q2 upl) vpl) vml)
  let vph := qMin vph (qSub (qSub q2 usumLo) vml)
  let vmh := qMin vmh (qSub (qSub q2 usumLo) vpl)
  { upl, uph, uml, umh, vpl, vph, vml, vmh }

/-- Three passes of exact rational linear constraint propagation. -/
def propBox4D (sb : SlabBoundsQ) (b : Box4Q) : Box4Q :=
  propBox4DStep sb (propBox4DStep sb (propBox4DStep sb b))

def Box4Q.isEmpty (b : Box4Q) : Bool :=
  qLt b.uph b.upl || qLt b.umh b.uml || qLt b.vph b.vpl || qLt b.vmh b.vml

/-- Precomputed runtime context for verifying an anchor's 2D/4D certificates. -/
structure EllCtx where
  sb : EllSpecB
  ssb : B             -- √(1 - r_sb²)
  wOpp : B            -- (1 + r)/4 if signK = -1 else (1 - r)/4
  wSam : B            -- (1 - r)/4 if signK = -1 else (1 + r)/4
  tblR0 : PlackettTable
  tblSb : PlackettTable
  ppfTbl : Array (QPair × B)

/-- Build `EllCtx` and verify its Plackett `arcsin` brackets and `ppfTbl`. -/
def checkEllCtxHeader (sp : EllSpecQ) (th0B thSbB : B) (ppfTbl : Array (QPair × B)) : Bool :=
  let sb := mkEllSpecB sp
  checkArcsinBracket sb.r0 th0B &&
  checkArcsinBracket sb.rsb thSbB &&
  checkPpfTable ppfTbl

def mkEllCtx (sp : EllSpecQ) (signKNeg : Bool) (th0B thSbB : B) (nR0 nSb : Nat)
    (ppfTbl : Array (QPair × B)) : EllCtx :=
  let sb := mkEllSpecB sp
  let ssb := B.sqrt (B.sub B.one (B.sq sb.rsb))
  let p1 := B.scalePow2 (B.add B.one sb.r) (-2)
  let p0 := B.scalePow2 (B.sub B.one sb.r) (-2)
  let wOpp := if signKNeg then p1 else p0
  let wSam := if signKNeg then p0 else p1
  { sb := sb
    ssb := ssb
    wOpp := wOpp
    wSam := wSam
    tblR0 := mkPlackettTable th0B nR0
    tblSb := mkPlackettTable thSbB nSb
    ppfTbl := ppfTbl }

/-- Rule 2a (`sbFast`): `c * ah + (1 - c) * M_0(ah, bh) - eps ≤ 0`. -/
def checkSBFast (sb : EllSpecB) (ah bh : QPair) : Bool :=
  let m0Hi := qToB (qM0 ah bh)
  B.nonpos (B.sub (B.add (B.mul sb.c (qToB ah)) (B.mul sb.c0 m0Hi)) sb.eps)

/-- Rule 2b (`sbMono`): `c * F(ah, bh) + (1 - c) * M_0(ah, bh) - eps ≤ max(0, Lsb(al, bl))`. -/
def checkSBMono (ctx : EllCtx) (al ah bl bh : QPair)
    (iah ibh ial ibl : Nat) (thAhBh : B) (nEx : Nat) : Bool :=
  let fHi := evalEllFQ ctx.sb ctx.tblR0 ctx.ppfTbl ah bh iah ibh thAhBh nEx
  let m0Hi := qToB (qM0 ah bh)
  let phiHi := B.sub (B.add (B.mul ctx.sb.c fHi) (B.mul ctx.sb.c0 m0Hi)) ctx.sb.eps
  if B.nonpos phiHi then true
  else
    let lsbLo := evalLsbQ ctx.tblSb ctx.ppfTbl al bl ial ibl
    B.le phiHi (B.max B.zero lsbLo)

/-- Rule 2c (`sbMVT`): 1st-order MVT around midpoint `(am, bm)` on `[al, ah] × [bl, bh]`. -/
def checkSBMVT (ctx : EllCtx) (al ah bl bh : QPair)
    (ial iah ibl ibh iam ibm : Nat) (thAmBm : B) (nEx : Nat) : Bool :=
  let am := qMid al ah
  let bm := qMid bl bh
  let ra := qToB (qHalf (qSub ah al))
  let rb := qToB (qHalf (qSub bh bl))
  let (daSm, dbSm) := evalCGradBoxQ ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh
  let (daSb, dbSb) := evalLsbGradBoxQ ctx.sb.rsb ctx.ssb ctx.ppfTbl al ah bl bh ial iah ibl ibh
  let dm0 :=
    if qLe (qAdd ah bh) (1, 1) then B.zero
    else if qLe (1, 1) (qAdd al bl) then B.one
    else B.unitPos
  let daDiff := B.sub (B.add daSm (B.mul ctx.sb.c0 dm0)) daSb
  let dbDiff := B.sub (B.add dbSm (B.mul ctx.sb.c0 dm0)) dbSb
  let err := B.add (B.mul (B.absMax daDiff) ra) (B.mul (B.absMax dbDiff) rb)
  let fM := evalEllFQ ctx.sb ctx.tblR0 ctx.ppfTbl am bm iam ibm thAmBm nEx
  let m0M := qToB (qM0 am bm)
  let lsbM := B.max B.zero (evalLsbQ ctx.tblSb ctx.ppfTbl am bm iam ibm)
  let val := B.sub (B.add (B.sub (B.add (B.mul ctx.sb.c fM) (B.mul ctx.sb.c0 m0M)) lsbM) err) ctx.sb.eps
  B.nonpos val

/-- Rule 3 (`coneCS`): Cauchy-Schwarz factored-center-exponential 2×2 ray-cone check on
`(xCone, yCone, dxHi, dyHi, Xbox, Ybox)`. -/
def checkConeCSCore (ctx : EllCtx) (xCone yCone dxHi dyHi xBox yBox : B) : Bool :=
  if !(B.nonneg dxHi && B.nonneg dyHi) then false
  else
    let rm := evalEllRho ctx.sb xCone yCone
    let rm2 := B.sq rm
    let sm2 := B.sub B.one rm2
    let invSm2 := B.inv sm2
    let jb := evalEllJetXY ctx.sb xBox yBox
    if !(B.pos jb.At && B.pos jb.Bt && B.nonneg jb.Ct) then false
    else
      let drho1 := B.add (B.mul (B.absMax jb.rx) dxHi) (B.mul (B.absMax jb.ry) dyHi)
      let drho2 := B.sub jb.rho.upperBall jb.rho.lowerBall
      let drho := B.min drho1 drho2
      let logMHi := (B.mul (B.absMax jb.K) drho).upperBall
      let pc := B.neg (B.mul (B.mul rm (B.add (B.mul rm xCone) yCone)) invSm2)
      let qc := B.neg (B.mul (B.mul rm (B.add (B.mul rm yCone) xCone)) invSm2)
      let coshRatioLo :=
        if B.nonneg (B.mul pc qc) then B.one
        else
          let pMax := B.mul (tanhNonnegB (B.mul (B.absMax pc) dxHi))
            (tanhNonnegB (B.mul (B.absMax qc) dyHi))
          B.div (B.sub B.one pMax) (B.add B.one pMax)
      if !B.pos coshRatioLo then false
      else
        let expo := B.sub (B.neg (B.mul (B.scalePow2 (B.mul rm (B.mul dxHi dyHi)) 1) invSm2))
          (B.scalePow2 logMHi 1)
        let tLo := B.mul (B.div ctx.wSam ctx.wOpp) (B.mul (exp16 expo) coshRatioLo)
        if !B.pos tLo then false
        else
          let tLoPt := tLo.lowerBall
          let rhs := B.sub jb.Ct.upperBall (B.mul jb.Ct.lowerBall tLoPt)
          if B.nonpos rhs then true
          else
            B.lt (B.sq rhs.upperBall)
              (B.mul (B.mul jb.At.lowerBall jb.Bt.lowerBall) (B.sq (B.add B.one tLoPt)))

/-- Rule 3 wrapper on an interior 4D box `b ⊂ (0, 1)⁴`. -/
def checkLeafConeCS (ctx : EllCtx) (b : Box4Q)
    (iuml iuph ivml ivph : Nat) : Bool :=
  if !(qLt (0, 1) b.uml && qLt b.uph (1, 1) && qLt (0, 1) b.vml && qLt b.vph (1, 1)) then false
  else
    match lookupPpf ctx.ppfTbl iuml b.uml, lookupPpf ctx.ppfTbl iuph b.uph,
          lookupPpf ctx.ppfTbl ivml b.vml, lookupPpf ctx.ppfTbl ivph b.vph with
    | some xLo, some xHi, some yLo, some yHi =>
      let xBox := B.hull xLo xHi
      let yBox := B.hull yLo yHi
      let dxHi := (B.scalePow2 (B.sub xHi.upperBall xLo.lowerBall) (-1)).upperBall
      let dyHi := (B.scalePow2 (B.sub yHi.upperBall yLo.lowerBall) (-1)).upperBall
      checkConeCSCore ctx xBox yBox dxHi dyHi xBox yBox
    | _, _, _, _ => false

/-- Rule 4 (`t2`): 4×4 Cholesky completing-the-square Taylor-2 lower bound on interior `b ⊂ (0, 1)⁴`. -/
def checkLeafT2 (ctx : EllCtx) (b : Box4Q)
    (iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat)
    (iupm iumm ivpm ivmm iam ibm : Nat)
    (thPm thMp thPp thMm th0 : B) (nEx : Nat)
    (muB : B) (aPp aPm aMp : QPair) : Bool :=
  if !(qLt (0, 1) b.uml && qLt b.uph (1, 1) && qLt (0, 1) b.vml && qLt b.vph (1, 1)) then false
  else if !(qLe (0, 1) aPp && qLe aPp (1, 1) &&
            qLe (0, 1) aPm && qLe aPm (1, 1) &&
            qLe (0, 1) aMp && qLe aMp (1, 1)) then false
  else
    let al := qMid b.upl b.uml
    let ah := qMid b.uph b.umh
    let bl := qMid b.vpl b.vml
    let bh := qMid b.vph b.vmh
    let upm := qMid b.upl b.uph
    let umm := qMid b.uml b.umh
    let vpm := qMid b.vpl b.vph
    let vmm := qMid b.vml b.vmh
    let am := qMid upm umm
    let bm := qMid vpm vmm
    match lookupPpf ctx.ppfTbl iupl b.upl, lookupPpf ctx.ppfTbl iuph b.uph,
          lookupPpf ctx.ppfTbl iuml b.uml, lookupPpf ctx.ppfTbl iumh b.umh,
          lookupPpf ctx.ppfTbl ivpl b.vpl, lookupPpf ctx.ppfTbl ivph b.vph,
          lookupPpf ctx.ppfTbl ivml b.vml, lookupPpf ctx.ppfTbl ivmh b.vmh,
          lookupPpf ctx.ppfTbl ial al, lookupPpf ctx.ppfTbl iah ah,
          lookupPpf ctx.ppfTbl ibl bl, lookupPpf ctx.ppfTbl ibh bh,
          lookupPpf ctx.ppfTbl iupm upm, lookupPpf ctx.ppfTbl iumm umm,
          lookupPpf ctx.ppfTbl ivpm vpm, lookupPpf ctx.ppfTbl ivmm vmm,
          lookupPpf ctx.ppfTbl iam am, lookupPpf ctx.ppfTbl ibm bm with
    | some xpl, some xph, some xml, some xmh,
      some ypl, some yph, some yml, some ymh,
      some xal, some xah, some ybl, some ybh,
      some xpm, some xmm, some ypm, some ymm, some xam, some ybm =>
      let xp := B.hull xpl xph
      let xm := B.hull xml xmh
      let yp := B.hull ypl yph
      let ym := B.hull yml ymh
      let x0 := B.hull xal xah
      let y0 := B.hull ybl ybh
      let H := buildHess4 ctx.wOpp ctx.wSam
        (evalEllHess ctx.sb xp ym)
        (evalEllHess ctx.sb xm yp)
        (evalEllHess ctx.sb xp yp)
        (evalEllHess ctx.sb xm ym)
        (evalEllHess ctx.sb x0 y0)
      let (daPm, dbPm) := evalEllGradInt ctx.sb xpm ymm
      let (daMp, dbMp) := evalEllGradInt ctx.sb xmm ypm
      let (daPp, dbPp) := evalEllGradInt ctx.sb xpm ypm
      let (daMm, dbMm) := evalEllGradInt ctx.sb xmm ymm
      let (da0, db0) := evalEllGradInt ctx.sb xam ybm
      let gSm0 := B.mul ctx.sb.c (B.sub (B.add (B.mul ctx.wOpp daPm) (B.mul ctx.wSam daPp)) (B.scalePow2 da0 (-1)))
      let gSm1 := B.mul ctx.sb.c (B.sub (B.add (B.mul ctx.wOpp daMp) (B.mul ctx.wSam daMm)) (B.scalePow2 da0 (-1)))
      let gSm2 := B.mul ctx.sb.c (B.sub (B.add (B.mul ctx.wOpp dbMp) (B.mul ctx.wSam dbPp)) (B.scalePow2 db0 (-1)))
      let gSm3 := B.mul ctx.sb.c (B.sub (B.add (B.mul ctx.wOpp dbPm) (B.mul ctx.wSam dbMm)) (B.scalePow2 db0 (-1)))
      let wPp := B.mul (B.mul ctx.sb.c0 ctx.wSam) (qToB aPp)
      let wPm := B.mul (B.mul ctx.sb.c0 ctx.wOpp) (qToB aPm)
      let wMp := B.mul (B.mul ctx.sb.c0 ctx.wOpp) (qToB aMp)
      let m0Val :=
        B.add (B.add (B.mul wPp (qToB (qSub (qAdd upm vpm) (1, 1))))
                     (B.mul wPm (qToB (qSub (qAdd upm vmm) (1, 1)))))
              (B.mul wMp (qToB (qSub (qAdd umm vpm) (1, 1))))
      let gv : Vec4 :=
        { v0 := B.add (B.add gSm0 wPp) wPm
          v1 := B.add gSm1 wMp
          v2 := B.add (B.add gSm2 wPp) wMp
          v3 := B.add gSm3 wPm }
      let rv : Vec4 :=
        { v0 := qToB (qHalf (qSub b.uph b.upl))
          v1 := qToB (qHalf (qSub b.umh b.uml))
          v2 := qToB (qHalf (qSub b.vph b.vpl))
          v3 := qToB (qHalf (qSub b.vmh b.vml)) }
      let t2Lb := taylor2Lower4 gv H rv muB
      let fPm := evalEllFInt ctx.sb ctx.tblR0 (qToB upm) (qToB vmm) xpm ymm thPm nEx
      let fMp := evalEllFInt ctx.sb ctx.tblR0 (qToB umm) (qToB vpm) xmm ypm thMp nEx
      let fPp := evalEllFInt ctx.sb ctx.tblR0 (qToB upm) (qToB vpm) xpm ypm thPp nEx
      let fMm := evalEllFInt ctx.sb ctx.tblR0 (qToB umm) (qToB vmm) xmm ymm thMm nEx
      let f0  := evalEllFInt ctx.sb ctx.tblR0 (qToB am)  (qToB bm)  xam ybm th0  nEx
      let L0 := B.mul ctx.sb.c
        (B.sub (B.add (B.mul ctx.wOpp (B.add fPm fMp)) (B.mul ctx.wSam (B.add fPp fMm))) f0)
      B.pos (B.add (B.add L0 m0Val) t2Lb)
    | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false

/-- Pick Baumann vertex coordinate and 1D MVT error term along `[lo, hi]` with gradient enclosure `g`. -/
def baumannCoord (lo hi : QPair) (g : B) : QPair × B :=
  let w := qToB (qSub hi lo)
  let glo := g.lowerBall
  let ghi := g.upperBall
  if B.nonneg glo then (lo, B.zero)
  else if B.nonpos ghi then (hi, B.zero)
  else if B.le (B.scalePow2 (B.neg glo) 1) ghi then (lo, B.mul (B.neg glo) w)
  else if B.le (B.scalePow2 ghi 1) (B.neg glo) then (hi, B.mul ghi w)
  else
    let mg := B.max (B.neg glo) ghi
    (qMid lo hi, B.mul mg (B.scalePow2 w (-1)))

/-- Rule 5 (`lip`): Baumann-vertex 1st-order MVT + pure-SB corner substitution on any box `b ⊆ [0, 1]⁴`. -/
def checkLeafLip (ctx : EllCtx) (b : Box4Q)
    (sPm sMp sPp sMm : Bool)
    (iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat)
    (iupv iumv ivpv ivmv iav ibv : Nat)
    (thPm thMp thPp thMm th0 : B) (nEx : Nat) : Bool :=
  let al := qMid b.upl b.uml
  let ah := qMid b.uph b.umh
  let bl := qMid b.vpl b.vml
  let bh := qMid b.vph b.vmh
  let skipPm := (qLe b.upl (0, 1) && qLe (1, 1) b.vmh) || (qLe (1, 1) b.uph && qLe b.vml (0, 1))
  let skipMp := (qLe b.uml (0, 1) && qLe (1, 1) b.vph) || (qLe (1, 1) b.umh && qLe b.vpl (0, 1))
  let skipPp := (qLe b.upl (0, 1) && qLe (1, 1) b.vph) || (qLe (1, 1) b.uph && qLe b.vpl (0, 1))
  let skipMm := (qLe b.uml (0, 1) && qLe (1, 1) b.vmh) || (qLe (1, 1) b.umh && qLe b.vml (0, 1))
  let (lPmA, lPmB) := if skipPm || sPm then (B.zero, B.zero) else evalCGradBoxQ ctx.sb ctx.ppfTbl b.upl b.uph b.vml b.vmh iupl iuph ivml ivmh
  let (lMpA, lMpB) := if skipMp || sMp then (B.zero, B.zero) else evalCGradBoxQ ctx.sb ctx.ppfTbl b.uml b.umh b.vpl b.vph iuml iumh ivpl ivph
  let (lPpA, lPpB) := if skipPp || sPp then (B.zero, B.zero) else evalCGradBoxQ ctx.sb ctx.ppfTbl b.upl b.uph b.vpl b.vph iupl iuph ivpl ivph
  let (lMmA, lMmB) := if skipMm || sMm then (B.zero, B.zero) else evalCGradBoxQ ctx.sb ctx.ppfTbl b.uml b.umh b.vml b.vmh iuml iumh ivml ivmh
  let (l0A, l0B) := evalCGradBoxQ ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh
  let usePpM0 := !sPp && qLe (1, 1) (qAdd b.upl b.vpl)
  let usePmM0 := !sPm && qLe (1, 1) (qAdd b.upl b.vml)
  let useMpM0 := !sMp && qLe (1, 1) (qAdd b.uml b.vpl)
  let c0Sam := B.mul ctx.sb.c0 ctx.wSam
  let c0Opp := B.mul ctx.sb.c0 ctx.wOpp
  let g0 := B.add
    (B.sub (B.add (B.mul ctx.wOpp lPmA) (B.mul ctx.wSam lPpA)) (B.scalePow2 l0A (-1)))
    (B.add (if usePpM0 then c0Sam else B.zero) (if usePmM0 then c0Opp else B.zero))
  let g1 := B.add
    (B.sub (B.add (B.mul ctx.wOpp lMpA) (B.mul ctx.wSam lMmA)) (B.scalePow2 l0A (-1)))
    (if useMpM0 then c0Opp else B.zero)
  let g2 := B.add
    (B.sub (B.add (B.mul ctx.wOpp lMpB) (B.mul ctx.wSam lPpB)) (B.scalePow2 l0B (-1)))
    (B.add (if usePpM0 then c0Sam else B.zero) (if useMpM0 then c0Opp else B.zero))
  let g3 := B.add
    (B.sub (B.add (B.mul ctx.wOpp lPmB) (B.mul ctx.wSam lMmB)) (B.scalePow2 l0B (-1)))
    (if usePmM0 then c0Opp else B.zero)
  let (upv, e0) := baumannCoord b.upl b.uph g0
  let (umv, e1) := baumannCoord b.uml b.umh g1
  let (vpv, e2) := baumannCoord b.vpl b.vph g2
  let (vmv, e3) := baumannCoord b.vml b.vmh g3
  let errSum := B.add (B.add e0 e1) (B.add e2 e3)
  let av := qMid upv umv
  let bv := qMid vpv vmv
  let m0V := B.add
    (B.add
      (if sPp then B.zero else B.mul c0Sam (qToB (if usePpM0 then qSub (qAdd upv vpv) (1, 1) else qM0 b.upl b.vpl)))
      (if sPm then B.zero else B.mul c0Opp (qToB (if usePmM0 then qSub (qAdd upv vmv) (1, 1) else qM0 b.upl b.vml))))
    (if sMp then B.zero else B.mul c0Opp (qToB (if useMpM0 then qSub (qAdd umv vpv) (1, 1) else qM0 b.uml b.vpl)))
  let cornerVal := fun (skip useSb : Bool) (ul vl uv vv : QPair) (iul ivl iuv ivv : Nat) (th : B) =>
    if useSb then B.add (evalLsbQ ctx.tblSb ctx.ppfTbl ul vl iul ivl) ctx.sb.eps
    else if !skip then B.mul ctx.sb.c (evalEllFQ ctx.sb ctx.tblR0 ctx.ppfTbl uv vv iuv ivv th nEx)
    else B.mul ctx.sb.c (evalEllFQ ctx.sb ctx.tblR0 ctx.ppfTbl ul vl iul ivl th nEx)
  let tPm := cornerVal skipPm sPm b.upl b.vml upv vmv iupl ivml iupv ivmv thPm
  let tMp := cornerVal skipMp sMp b.uml b.vpl umv vpv iuml ivpl iumv ivpv thMp
  let tPp := cornerVal skipPp sPp b.upl b.vpl upv vpv iupl ivpl iupv ivpv thPp
  let tMm := cornerVal skipMm sMm b.uml b.vml umv vmv iuml ivml iumv ivmv thMm
  let t0  := B.mul ctx.sb.c (evalEllFQ ctx.sb ctx.tblR0 ctx.ppfTbl av bv iav ibv th0 nEx)
  let Lv := B.sub (B.add (B.mul ctx.wOpp (B.add tPm tMp)) (B.mul ctx.wSam (B.add tPp tMm))) t0
  B.pos (B.sub (B.add Lv m0V) errSum)

/-! ## 7. Compact 2D & 4D Adaptive Split Trees for Sharded Distributed Verification -/

/-- Adaptive 2D split tree over `[aLo, aHi] × [bLo, bHi]` certifying either:
* Sheppard–Borell dominance `Φ̂ - ε ≤ Λ_{-r_sb}` everywhere outside `active` (`sbFast/sbMono/sbMVT`), OR
* 2D ray-cone collar positivity for `h ∈ [0, hMax], l ∈ [0, lMax]` (`collarCone`). -/
inductive Ell2DTree where
  | pruned : Ell2DTree
  | sbFast : Ell2DTree
  | sbMono (iah ibh ial ibl : Nat) (thAhBh : B) (nEx : Nat) : Ell2DTree
  | sbMVT (ial iah ibl ibh iam ibm : Nat) (thAmBm : B) (nEx : Nat) : Ell2DTree
  | collarCone (hMax lMax : QPair) (ialM iahP iblM ibhP : Nat) : Ell2DTree
  | splitA (lo hi : Ell2DTree) : Ell2DTree
  | splitB (lo hi : Ell2DTree) : Ell2DTree

/-- Propagate canonical `Ω` 2D constraints `a ≤ b ∧ a + b ≤ 1` on `[al, ah] × [bl, bh]`. -/
def propBox2D (al ah bl bh : QPair) : QPair × QPair × QPair × QPair :=
  let bl1 := qMax bl al
  let ah1 := qMin ah bh
  let ah2 := qMin ah1 (qSub (1, 1) bl1)
  let bh2 := qMin bh (qSub (1, 1) al)
  (al, ah2, bl1, bh2)

/-- Recursive 2D checker for `Ell2DTree` certifying `0 ≤ twoPtOp` on every `(a, b, h, l)` in the
box (when `collarHMax, collarLMax` bound `h, l`; for pure SB trees any `h, l` is valid!). -/
def checkEll2DTree (ctx : EllCtx) (hCap lCap : QPair)
    (al0 ah0 bl0 bh0 : QPair) : Ell2DTree → Bool
  | .pruned =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    qLt ah al || qLt bh bl
  | .sbFast =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    if qLt ah al || qLt bh bl then true else checkSBFast ctx.sb ah bh
  | .sbMono iah ibh ial ibl thAhBh nEx =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    if qLt ah al || qLt bh bl then true
    else checkSBMono ctx al ah bl bh iah ibh ial ibl thAhBh nEx
  | .sbMVT ial iah ibl ibh iam ibm thAmBm nEx =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    if qLt ah al || qLt bh bl then true
    else checkSBMVT ctx al ah bl bh ial iah ibl ibh iam ibm thAmBm nEx
  | .collarCone hMax lMax ialM iahP iblM ibhP =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    if qLt ah al || qLt bh bl then true
    else if !(qLe hCap hMax && qLe lCap lMax) then false
    else
      let uLo := qSub al hMax
      let uHi := qAdd ah hMax
      let vLo := qSub bl lMax
      let vHi := qAdd bh lMax
      if !(qLt (0, 1) uLo && qLt uHi (1, 1) && qLt (0, 1) vLo && qLt vHi (1, 1)) then false
      else
        match lookupPpf ctx.ppfTbl ialM uLo, lookupPpf ctx.ppfTbl iahP uHi,
              lookupPpf ctx.ppfTbl iblM vLo, lookupPpf ctx.ppfTbl ibhP vHi with
        | some xLo, some xHi, some yLo, some yHi =>
          let xBox := B.hull xLo xHi
          let yBox := B.hull yLo yHi
          let dxHi := (B.div (qToB hMax) (gaussPdfB xBox)).upperBall
          let dyHi := (B.div (qToB lMax) (gaussPdfB yBox)).upperBall
          checkConeCSCore ctx xBox yBox dxHi dyHi xBox yBox
        | _, _, _, _ => false
  | .splitA lo hi =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    if qLt ah al || qLt bh bl then true
    else
      let am := qMid al ah
      if checkEll2DTree ctx hCap lCap al am bl bh lo then
        checkEll2DTree ctx hCap lCap am ah bl bh hi
      else false
  | .splitB lo hi =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    if qLt ah al || qLt bh bl then true
    else
      let bm := qMid bl bh
      if checkEll2DTree ctx hCap lCap al ah bl bm lo then
        checkEll2DTree ctx hCap lCap al ah bm bh hi
      else false

/-- Adaptive 4D binary split tree over any rational 4D box `b : Box4Q`. -/
inductive Ell4DTree where
  | pruned : Ell4DTree
  | sbFast : Ell4DTree
  | sbMono (iah ibh ial ibl : Nat) (thAhBh : B) (nEx : Nat) : Ell4DTree
  | sbMVT (ial iah ibl ibh iam ibm : Nat) (thAmBm : B) (nEx : Nat) : Ell4DTree
  | coneCS (iuml iuph ivml ivph : Nat) : Ell4DTree
  | t2 (iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat)
       (iupm iumm ivpm ivmm iam ibm : Nat)
       (thPm thMp thPp thMm th0 : B) (nEx : Nat)
       (muB : B) (aPp aPm aMp : QPair) : Ell4DTree
  | lip (sPm sMp sPp sMm : Bool)
        (iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat)
        (iupv iumv ivpv ivmv iav ibv : Nat)
        (thPm thMp thPp thMm th0 : B) (nEx : Nat) : Ell4DTree
  | split0 (lo hi : Ell4DTree) : Ell4DTree
  | split1 (lo hi : Ell4DTree) : Ell4DTree
  | split2 (lo hi : Ell4DTree) : Ell4DTree
  | split3 (lo hi : Ell4DTree) : Ell4DTree

/-- Recursive 4D kernel checker for `Ell4DTree` on `b` under `sb`. -/
def checkEll4DTree (ctx : EllCtx) (sb : SlabBoundsQ) (b0 : Box4Q) : Ell4DTree → Bool
  | .pruned => (propBox4D sb b0).isEmpty
  | .sbFast =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else checkSBFast ctx.sb (qMid b.uph b.umh) (qMid b.vph b.vmh)
  | .sbMono iah ibh ial ibl thAhBh nEx =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      checkSBMono ctx (qMid b.upl b.uml) (qMid b.uph b.umh)
        (qMid b.vpl b.vml) (qMid b.vph b.vmh) iah ibh ial ibl thAhBh nEx
  | .sbMVT ial iah ibl ibh iam ibm thAmBm nEx =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      checkSBMVT ctx (qMid b.upl b.uml) (qMid b.uph b.umh)
        (qMid b.vpl b.vml) (qMid b.vph b.vmh) ial iah ibl ibh iam ibm thAmBm nEx
  | .coneCS iuml iuph ivml ivph =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else checkLeafConeCS ctx b iuml iuph ivml ivph
  | .t2 iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
        iupm iumm ivpm ivmm iam ibm thPm thMp thPp thMm th0 nEx muB aPp aPm aMp =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      checkLeafT2 ctx b iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
        iupm iumm ivpm ivmm iam ibm thPm thMp thPp thMm th0 nEx muB aPp aPm aMp
  | .lip sPm sMp sPp sMm iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
         iupv iumv ivpv ivmv iav ibv thPm thMp thPp thMm th0 nEx =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      checkLeafLip ctx b sPm sMp sPp sMm iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
        iupv iumv ivpv ivmv iav ibv thPm thMp thPp thMm th0 nEx
  | .split0 lo hi =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      let m := qMid b.upl b.uph
      if checkEll4DTree ctx sb { b with uph := m } lo then
        checkEll4DTree ctx sb { b with upl := m } hi
      else false
  | .split1 lo hi =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      let m := qMid b.uml b.umh
      if checkEll4DTree ctx sb { b with umh := m } lo then
        checkEll4DTree ctx sb { b with uml := m } hi
      else false
  | .split2 lo hi =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      let m := qMid b.vpl b.vph
      if checkEll4DTree ctx sb { b with vph := m } lo then
        checkEll4DTree ctx sb { b with vpl := m } hi
      else false
  | .split3 lo hi =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      let m := qMid b.vml b.vmh
      if checkEll4DTree ctx sb { b with vmh := m } lo then
        checkEll4DTree ctx sb { b with vml := m } hi
      else false

/-- Standalone pure-kernel checker for a 2D shard (`SB`-only or 2D collar). -/
def checkEll2DShard (sp : EllSpecQ) (signKNeg : Bool) (th0B thSbB : B) (nR0 nSb : Nat)
    (ppfTbl : Array (QPair × B)) (hCap lCap al ah bl bh : QPair) (tree : Ell2DTree) : Bool :=
  if !checkEllCtxHeader sp th0B thSbB ppfTbl then false
  else
    let ctx := mkEllCtx sp signKNeg th0B thSbB nR0 nSb ppfTbl
    checkEll2DTree ctx hCap lCap al ah bl bh tree

/-- Standalone pure-kernel checker for an independent 4D shard box `b0 : Box4Q`. -/
def checkEll4DShard (sp : EllSpecQ) (signKNeg : Bool) (th0B thSbB : B) (nR0 nSb : Nat)
    (ppfTbl : Array (QPair × B)) (sb : SlabBoundsQ) (b0 : Box4Q) (tree : Ell4DTree) : Bool :=
  if !checkEllCtxHeader sp th0B thSbB ppfTbl then false
  else
    let ctx := mkEllCtx sp signKNeg th0B thSbB nR0 nSb ppfTbl
    checkEll4DTree ctx sb b0 tree

end YuQ9.Ell


